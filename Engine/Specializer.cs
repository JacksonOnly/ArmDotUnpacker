using System.Text;
using System.Security.Cryptography;
using System.Collections.Immutable;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed class Specializer(ModuleDefMD module, MethodDef method, PointerTables tables, FragmentConfiguration? fragment = null)
{
    private readonly CilBody output = new() { InitLocals = true };
    private readonly Dictionary<string, Local> slots = [];
    private readonly record struct Fingerprint(ulong A, ulong B, ulong C, ulong D);
    private readonly Dictionary<Fingerprint, Instruction> nodes = [];
    private readonly Queue<(MachineState State, Instruction Label)> pending = [];
    private readonly Dictionary<FieldDef, Buffer> dataBuffers = [];
    private readonly Dictionary<FieldDef, Buffer> tableBuffers = [];
    private readonly Dictionary<string, Buffer> allocations = [];
    private readonly Dictionary<string, int> boxes = [];
    private readonly Dictionary<MethodDef, Dictionary<FieldDef, int>?> carrierLayouts = [];
    private readonly Dictionary<int, (int Buffer, int Pointer)> stringScratch = StringScratchLayout.Read(method);
    private readonly Dictionary<Instruction, int> positions = method.Body.Instructions
        .Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
    private int nextBuffer;
    private int steps;
    private int currentPosition;
    private string context = "";
    private int dispatch = -1;
    private MachineState activeState = null!;
    private ITypeDefOrRef? constrained;
    private NativeExceptionRecovery? native;
    private NativeLiveness? liveness;
    private readonly HashSet<string> valueTypes = module.GetTypes().SelectMany(t => t.Fields.Select(f => f.FieldType).Concat(t.Methods.SelectMany(m => m.MethodSig.Params.Append(m.ReturnType))).Concat(t.Methods.Where(m => m.HasBody).SelectMany(m => m.Body.Variables.Select(v => v.Type)))).Where(t => t.ElementType == dnlib.DotNet.ElementType.ValueType).Select(t => t.FullName).ToHashSet();

    internal CilBody Restore()
    {
        liveness = fragment?.Liveness;
        if (method.Body.HasExceptionHandlers)
        {
            liveness = new NativeLiveness(method);
            native = new NativeExceptionRecovery(module, method, output, Schedule);
        }
        var state = new MachineState { Locals = method.Body.Variables.Select(Default).ToArray() };
        if (fragment is not null)
        {
            foreach (var local in fragment.Shared) output.Variables.Add(local);
            foreach (var pair in fragment.Physical) state.Locals[pair.Key] = new Runtime(pair.Value, pair.Value.Type.ElementType == ElementType.Boolean);
            foreach (var pair in fragment.Initial) state.Locals[pair.Key] = pair.Value;
            state.Started = true;
        }
        Schedule(state);
        while (pending.TryDequeue(out var item))
        {
            var start = output.Instructions.Count;
            var region = item.State.NativeRegion;
            output.Instructions.Add(item.Label);

            Execute(item.State);
            native?.EndNode(start, region);
        }
        native?.Finish();
        output.MaxStack = 64;
        output.KeepOldMaxStack = false;
        return output;
    }

    private static Value Default(Local local) => local.Type.ElementType is ElementType.Class or
        ElementType.Object or ElementType.SZArray or ElementType.String or ElementType.Array ? new Null() : new Number(0);

    private Instruction Schedule(MachineState state)
    {
        native?.TrimStack(state);
        var digest = SHA256.HashData(Encoding.UTF8.GetBytes(StateKey(state)));
        var key = new Fingerprint(BitConverter.ToUInt64(digest, 0), BitConverter.ToUInt64(digest, 8), BitConverter.ToUInt64(digest, 16), BitConverter.ToUInt64(digest, 24));
        if (nodes.TryGetValue(key, out var label)) return label;
        if (nodes.Count > (native is null ? 50000 : 1500000)) throw new InvalidDataException($"控制流规模超限：步数 {steps}，数组 {nextBuffer}，装箱 {boxes.Count}");
        label = Instruction.Create(OpCodes.Nop);
        nodes[key] = label;
        pending.Enqueue((state.Clone(), label));
        return label;
    }

    private static string ValueKey(Value value) => value switch
    {
        Number n => "n" + n.Data,
        Real r => "f" + r.Single + ":" + BitConverter.DoubleToInt64Bits(r.Data),
        Boxed b => "o" + b.Id + ":" + b.Type.FullName + ":" + ValueKey(b.Content),
        TypeHandle handle => "h" + handle.Type.DefinitionAssembly?.FullName + ":" + handle.Type.FullName,
        KnownType type => "y" + type.Type.DefinitionAssembly?.FullName + ":" + type.Type.FullName,
        Carrier carrier => "v" + carrier.Type.MDToken.Raw + "(" + string.Join(";", carrier.Fields.OrderBy(p => p.Key.MDToken.Raw).Select(p => p.Key.MDToken.Raw + "=" + ValueKey(p.Value))) + ")",
        Text t => "t" + t.Data.Length + ":" + t.Data,
        Null => "z",
        Runtime r => "r" + r.Slot.Index,
        Argument a => "a" + a.Parameter.Index,
        Buffer b => "b" + b.Id,
        Pointer p => "p(" + ValueKey(p.Base) + "," + ValueKey(p.Offset) + ")",
        LocalPointer p => "l" + p.Index,
        LocalAddress p => "a" + p.Slot.Index,
        Function f => "f" + f.Method.FullName,
        Choice c => "c(" + ValueKey(c.Condition) + "," + ValueKey(c.Yes) + "," + ValueKey(c.No) + ")",
        Deferred d => "d" + d.Code.Name + "(" + ValueKey(d.Left) + "," + ValueKey(d.Right) + ")",
        _ => throw new InvalidDataException("未知符号值")
    };

    private IEnumerable<Value> RelevantLocals(MachineState state) => state.Locals.Where((_, index) => fragment?.Controls.Contains(index) == true || liveness is null || liveness.Contains(state.Position, index));

    private static string StateValueKey(Value value, MachineState state) => value switch
    {
        Buffer buffer when state.Materialized.TryGetValue(buffer.Id, out var array) => ValueKey(array),
        Boxed box when state.Boxes.TryGetValue(box.Id, out var runtime) => ValueKey(runtime),
        Boxed box => "o" + box.Id + ":" + box.Type.FullName + ":" + StateValueKey(box.Content, state),
        Pointer pointer => "p(" + StateValueKey(pointer.Base, state) + "," + StateValueKey(pointer.Offset, state) + ")",
        Choice choice => "c(" + StateValueKey(choice.Condition, state) + "," + StateValueKey(choice.Yes, state) + "," + StateValueKey(choice.No, state) + ")",
        Deferred deferred => "d" + deferred.Code.Name + "(" + StateValueKey(deferred.Left, state) + "," + StateValueKey(deferred.Right, state) + ")",
        Carrier carrier => "v" + carrier.Type.MDToken.Raw + "(" + string.Join(";", carrier.Fields.OrderBy(p => p.Key.MDToken.Raw).Select(p => p.Key.MDToken.Raw + "=" + StateValueKey(p.Value, state))) + ")",
        _ => ValueKey(value)
    };

    private string StateKey(MachineState state)
    {
        var indices = new SortedSet<int>(Enumerable.Range(0, state.Locals.Length).Where(index => fragment?.Controls.Contains(index) == true || liveness is null || liveness.Contains(state.Position, index)));
        HashSet<int>? buffers = null;
        HashSet<int>? boxed = null;
        if (liveness is not null)
        {
            buffers = []; boxed = [];
            var values = new Queue<Value>(indices.Select(index => state.Locals[index]).Concat(state.Stack));
            while (values.TryDequeue(out var value))
                switch (value)
                {
                    case Buffer buffer when buffers.Add(buffer.Id):
                        if (!state.Materialized.ContainsKey(buffer.Id))
                            foreach (var item in state.Memory.Where(p => p.Key.Item1 == buffer.Id)) values.Enqueue(item.Value);
                        break;
                    case Pointer pointer: values.Enqueue(pointer.Base); values.Enqueue(pointer.Offset); break;
                    case Boxed box when boxed.Add(box.Id): values.Enqueue(box.Content); break;
                    case Carrier carrier: foreach (var item in carrier.Fields.Values) values.Enqueue(item); break;
                    case Choice choice: values.Enqueue(choice.Condition); values.Enqueue(choice.Yes); values.Enqueue(choice.No); break;
                    case Deferred deferred: values.Enqueue(deferred.Left); values.Enqueue(deferred.Right); break;
                    case LocalPointer pointer when indices.Add(pointer.Index): values.Enqueue(state.Locals[pointer.Index]); break;
                }
        }
        return state.Position + "|" + state.Started + "|" + state.Entered + "|" + state.NativeRegion + "|" +
        string.Join(";", indices.Select(index => index + ":" + StateValueKey(state.Locals[index], state))) + "|" + string.Join(";", state.Stack.Select(value => StateValueKey(value, state))) + "|" +
        string.Join(";", state.Memory.Where(p => !state.Materialized.ContainsKey(p.Key.Item1) && (buffers is null || buffers.Contains(p.Key.Item1))).OrderBy(p => p.Key.Item1).ThenBy(p => p.Key.Item2)
            .Select(p => p.Key + "=" + StateValueKey(p.Value, state)));
    }

    private void Execute(MachineState state)
    {
        activeState = state;
        var instructions = method.Body.Instructions;
        while (state.Position < instructions.Count)
        {
            if (fragment?.Entry == instructions[state.Position])
            {
                if (state.Entered) { fragment.Complete(output, state, null); return; }
                foreach (var pair in fragment.Initial) state.Locals[pair.Key] = pair.Value;
                state.Entered = true;
            }
            if (fragment is not null)
                foreach (var index in fragment.Controls)
                    if (state.Locals[index] is Choice choice)
                    {
                        SplitStore(state, index, choice);
                        return;
                    }
            if (++steps > (native is null ? 4000000 : 120000000)) throw new InvalidDataException($"虚拟机求值超限：节点 {nodes.Count}，数组 {nextBuffer}，装箱 {boxes.Count}");
            currentPosition = state.Position;
            var instruction = instructions[state.Position++];
            var emissionStart = output.Instructions.Count;
            var capture = native?.Capture(currentPosition, state);
            try
            {
                if (instruction.IsLdcI4()) { state.Stack.Add(new Number(instruction.GetLdcI4Value())); continue; }
                if (instruction.IsLdloc()) { state.Stack.Add(state.Locals[instruction.GetLocal(method.Body.Variables).Index]); continue; }
                if (instruction.IsStloc())
                {
                    var index = instruction.GetLocal(method.Body.Variables).Index;
                    var value = state.Pop();
                    if (value is Number) value = ConvertRead(value, method.Body.Variables[index].Type.RemovePinned());
                    if (fragment is not null && fragment.Physical.TryGetValue(index, out var physical))
                    {
                        LoadAs(value, physical.Type); Emit(OpCodes.Stloc, physical);
                        continue;
                    }
                    if (value is Choice choice && (HasPointer(choice) || fragment?.Controls.Contains(index) == true))
                    {
                        SplitStore(state, index, choice);
                        return;
                    }
                    if (value is Runtime runtime)
                    {
                        var local = Slot("il" + index, method.Body.Variables[index].Type.RemovePinned());
                        LoadAs(runtime, local.Type);
                        Emit(OpCodes.Stloc, local);
                        value = new Runtime(local, runtime.Boolean);
                    }
                    state.Locals[index] = value;
                    continue;
                }
                if (instruction.IsLdarg()) { state.Stack.Add(new Argument(instruction.GetParameter(method.Parameters))); continue; }
                switch (instruction.OpCode.Code)
                {
                    case Code.Nop: case Code.Readonly: case Code.Volatile: case Code.Unaligned: break;
                    case Code.Constrained: constrained = (ITypeDefOrRef)instruction.Operand; break;
                    case Code.Ldarga:
                    case Code.Ldarga_S:
                        state.Stack.Add(Residual(OpCodes.Ldarga, instruction.Operand, new ByRefSig(((Parameter)instruction.Operand).Type))); break;
                    case Code.Ldc_I8: state.Stack.Add(new Number((long)instruction.Operand)); break;
                    case Code.Ldc_R4: state.Stack.Add(new Real((float)instruction.Operand, true)); break;
                    case Code.Ldc_R8: state.Stack.Add(new Real((double)instruction.Operand, false)); break;
                    case Code.Ldnull: state.Stack.Add(new Null()); break;
                    case Code.Ldstr: state.Stack.Add(new Text((string)instruction.Operand)); break;
                    case Code.Dup: state.Stack.Add(state.Stack[^1]); break;
                    case Code.Pop: state.Pop(); break;
                    case Code.Ldloca:
                    case Code.Ldloca_S:
                        {
                            var index = ((Local)instruction.Operand).Index;
                            state.Stack.Add(fragment is not null && fragment.Physical.TryGetValue(index, out var physical) ? new LocalAddress(physical) : new LocalPointer(index));
                            break;
                        }
                    case Code.Initobj:
                        {
                            var pointer = state.Pop();
                            if (pointer is LocalPointer p)
                            {
                                var slot = Slot("il" + p.Index, method.Body.Variables[p.Index].Type.RemovePinned());
                                Emit(OpCodes.Ldloca, slot); Emit(OpCodes.Initobj, instruction.Operand);
                                state.Locals[p.Index] = new Runtime(slot);
                            }
                            else { Load(pointer); Emit(OpCodes.Initobj, instruction.Operand); }
                            break;
                        }
                    case Code.Ldftn: state.Stack.Add(new Function((IMethod)instruction.Operand)); break;
                    case Code.Ldvirtftn:
                        Load(state.Pop()); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, module.CorLibTypes.IntPtr)); break;
                    case Code.Ldtoken:
                        {
                            if (instruction.Operand is ITypeDefOrRef type) { state.Stack.Add(new TypeHandle(type)); break; }
                            var name = instruction.Operand is ITypeDefOrRef ? "RuntimeTypeHandle" : instruction.Operand is IField { FieldSig: not null } ? "RuntimeFieldHandle" : "RuntimeMethodHandle";
                            state.Stack.Add(Residual(OpCodes.Ldtoken, instruction.Operand, new ValueTypeSig(module.CorLibTypes.GetTypeRef("System", name))));
                            break;
                        }
                    case Code.Ldsflda:
                        {
                            var field = ((IField)instruction.Operand).ResolveFieldDef() ?? throw new InvalidDataException("字段未解析");
                            if (field.HasFieldRVA && field.InitialValue is { Length: > 0 } bytes)
                            {
                                if (!dataBuffers.TryGetValue(field, out var buffer))
                                    dataBuffers[field] = buffer = new Buffer(nextBuffer++, module.CorLibTypes.Byte, bytes.Length, bytes);
                                state.Stack.Add(new Pointer(buffer, new Number(0)));
                                if (!state.Started)
                                {
                                    state.Started = true;
                                    dispatch = FindDispatch(state.Position);
                                }
                            }
                            else state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, new ByRefSig(field.FieldType)));
                            break;
                        }
                    case Code.Ldsfld:
                        {
                            var field = ((IField)instruction.Operand).ResolveFieldDef();
                            if (field is not null && tables.Tables.ContainsKey(field))
                            {
                                if (!tableBuffers.TryGetValue(field, out var buffer))
                                    tableBuffers[field] = buffer = new Buffer(nextBuffer++, module.CorLibTypes.IntPtr, tables.Tables[field].Keys.Max() + 1);
                                state.Stack.Add(buffer);
                                foreach (var pair in tables.Tables[field]) state.Memory = state.Memory.SetItem((buffer.Id, pair.Key * 8L), new Function(pair.Value));
                            }
                            else state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, ((IField)instruction.Operand).FieldSig.Type));
                            break;
                        }
                    case Code.Stsfld:
                        LoadAs(state.Pop(), ((IField)instruction.Operand).FieldSig.Type);
                        Emit(instruction.OpCode, instruction.Operand);
                        break;
                    case Code.Ldfld:
                    case Code.Ldflda:
                        {
                            var field = (IField)instruction.Operand;
                            state.Stack.Add(ReadField(state.Pop(), field, instruction.OpCode));
                            break;
                        }
                    case Code.Stfld:
                        {
                            var value = state.Pop(); var instance = state.Pop();
                            Load(instance); LoadAs(value, ((IField)instruction.Operand).FieldSig.Type);
                            Emit(instruction.OpCode, instruction.Operand); break;
                        }
                    case Code.Newarr:
                        {
                            var length = state.Pop();
                            var element = Sig((ITypeDefOrRef)instruction.Operand);
                            if (length is Number n && n.Data is >= 0 and <= 1048576)
                            {
                                var allocationKey = currentPosition + ":" + n.Data + ":" + string.Join(",", RelevantLocals(state).OfType<Pointer>().Where(p => p.Base is Buffer { Data: not null }).Select(ValueKey));
                                if (!allocations.TryGetValue(allocationKey, out var buffer))
                                    allocations[allocationKey] = buffer = new Buffer(nextBuffer++, element, (int)n.Data, Mutable: !state.Started && (element.ElementType == dnlib.DotNet.ElementType.Object || method.Body.Instructions[state.Position].OpCode.Code == Code.Dup && (element.ElementType != dnlib.DotNet.ElementType.I8 || native is not null && !native.StackAllocation(state.Position))), Virtual: !state.Started && fragment is null);
                                state.Materialized = state.Materialized.Remove(buffer.Id);
                                foreach (var key in state.Memory.Keys.Where(k => k.Item1 == buffer.Id).ToArray()) state.Memory = state.Memory.Remove(key);
                                state.Stack.Add(buffer);
                            }
                            else { Load(length); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, new SZArraySig(element))); }
                            break;
                        }
                    case Code.Ldlen:
                        {
                            var array = state.Pop();
                            if (array is Buffer buffer) state.Stack.Add(new Number(buffer.Length));
                            else { Load(array); state.Stack.Add(Residual(OpCodes.Ldlen, null, module.CorLibTypes.UIntPtr)); }
                            break;
                        }
                    case Code.Ldelema:
                        {
                            var index = state.Pop(); var array = state.Pop();
                            if (array is Buffer { Virtual: false, Data: null } dynamicBuffer && index is not Number)
                            { Load(Materialize(dynamicBuffer)); LoadAs(index, module.CorLibTypes.Int32); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, new ByRefSig(Sig((ITypeDefOrRef)instruction.Operand)))); }
                            else if (array is Buffer buffer) state.Stack.Add(new Pointer(buffer, Binary(OpCodes.Mul, index, new Number(Size(buffer.Element)))));
                            else { Load(array); Load(index); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, new ByRefSig(Sig((ITypeDefOrRef)instruction.Operand)))); }
                            break;
                        }
                    case Code.Ldelem_Ref:
                    case Code.Ldelem_I:
                    case Code.Ldelem_I1:
                    case Code.Ldelem_U1:
                    case Code.Ldelem_I2:
                    case Code.Ldelem_U2:
                    case Code.Ldelem_I4:
                    case Code.Ldelem_U4:
                    case Code.Ldelem_I8:
                    case Code.Ldelem:
                    case Code.Ldelem_R4:
                    case Code.Ldelem_R8:
                        {
                            var index = state.Pop(); var array = state.Pop();
                            if (array is Buffer { Virtual: false, Data: null } dynamicBuffer && index is not Number)
                            { Load(Materialize(dynamicBuffer)); LoadAs(index, module.CorLibTypes.Int32); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, ArrayElementType(instruction, array))); }
                            else if (array is Buffer buffer) state.Stack.Add(Read(state, new Pointer(buffer, Binary(OpCodes.Mul, index, new Number(Size(buffer.Element)))), buffer.Element));
                            else { Load(array); Load(index); state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, ArrayElementType(instruction, array))); }
                            break;
                        }
                    case Code.Stelem_Ref:
                    case Code.Stelem_I:
                    case Code.Stelem_I1:
                    case Code.Stelem_I2:
                    case Code.Stelem_I4:
                    case Code.Stelem_I8:
                    case Code.Stelem:
                    case Code.Stelem_R4:
                    case Code.Stelem_R8:
                        {
                            var value = state.Pop(); var index = state.Pop(); var array = state.Pop();
                            if (array is Buffer { Virtual: false, Data: null } dynamicBuffer && index is not Number)
                            { Load(Materialize(dynamicBuffer)); LoadAs(index, module.CorLibTypes.Int32); LoadAs(value, ArrayElementType(instruction, array)); Emit(instruction.OpCode, instruction.Operand); }
                            else if (array is Buffer buffer) Write(state, new Pointer(buffer, Binary(OpCodes.Mul, index, new Number(Size(buffer.Element)))), value, buffer.Element);
                            else { LoadArray(array, instruction); Load(index); LoadAs(value, ArrayElementType(instruction, array)); Emit(instruction.OpCode, instruction.Operand); }
                            break;
                        }
                    case Code.Ldind_I:
                    case Code.Ldind_I1:
                    case Code.Ldind_U1:
                    case Code.Ldind_I2:
                    case Code.Ldind_U2:
                    case Code.Ldind_I4:
                    case Code.Ldind_U4:
                    case Code.Ldind_I8:
                    case Code.Ldind_Ref:
                    case Code.Ldind_R4:
                    case Code.Ldind_R8:
                    case Code.Ldobj:
                        state.Stack.Add(Read(state, state.Pop(), IndirectType(instruction))); break;
                    case Code.Stind_I:
                    case Code.Stind_I1:
                    case Code.Stind_I2:
                    case Code.Stind_I4:
                    case Code.Stind_I8:
                    case Code.Stind_Ref:
                    case Code.Stind_R4:
                    case Code.Stind_R8:
                    case Code.Stobj:
                        {
                            var value = state.Pop(); var pointer = state.Pop();
                            Write(state, pointer, value, IndirectType(instruction)); break;
                        }
                    case Code.Conv_I:
                    case Code.Conv_U:
                    case Code.Conv_I4:
                    case Code.Conv_U4:
                    case Code.Conv_I8:
                    case Code.Conv_U8:
                    case Code.Conv_I1:
                    case Code.Conv_U1:
                    case Code.Conv_I2:
                    case Code.Conv_U2:
                        {
                            var value = state.Pop();
                            state.Stack.Add(ConvertValue(value, instruction.OpCode)); break;
                        }
                    case Code.Conv_Ovf_I:
                        Load(state.Pop()); state.Stack.Add(Residual(instruction.OpCode, null, module.CorLibTypes.IntPtr)); break;
                    case Code.Conv_R_Un:
                    case Code.Conv_R8:
                    case Code.Conv_R4:
                        Load(state.Pop()); state.Stack.Add(Residual(instruction.OpCode, null, instruction.OpCode.Code == Code.Conv_R4 ? module.CorLibTypes.Single : module.CorLibTypes.Double)); break;
                    case Code.Add:
                    case Code.Sub:
                    case Code.Mul:
                    case Code.Xor:
                    case Code.And:
                    case Code.Or:
                    case Code.Shl:
                    case Code.Shr:
                    case Code.Shr_Un:
                    case Code.Div:
                    case Code.Div_Un:
                    case Code.Rem:
                    case Code.Rem_Un:
                    case Code.Ceq:
                    case Code.Clt:
                    case Code.Clt_Un:
                    case Code.Cgt:
                    case Code.Cgt_Un:
                        {
                            var right = state.Pop(); var left = state.Pop();
                            state.Stack.Add(Binary(instruction.OpCode, left, right)); break;
                        }
                    case Code.Neg:
                    case Code.Not:
                        {
                            var value = state.Pop();
                            if (value is Number n) state.Stack.Add(new Number(instruction.OpCode.Code == Code.Neg ? -n.Data : ~n.Data));
                            else { Load(value); state.Stack.Add(Residual(instruction.OpCode, null, TypeOf(value))); }
                            break;
                        }
                    case Code.Br:
                    case Code.Br_S:
                        {
                            var target = positions[(Instruction)instruction.Operand];
                            if (target == dispatch || fragment is not null && target <= currentPosition)
                            {
                                state.Position = target;
                                Emit(OpCodes.Br, Schedule(state));
                                return;
                            }
                            state.Position = target;
                            break;
                        }
                    case Code.Leave:
                    case Code.Leave_S:
                        state.Stack.Clear(); state.Position = positions[(Instruction)instruction.Operand]; state.NativeRegion = 0;
                        Emit(OpCodes.Leave, Schedule(state)); return;
                    case Code.Switch:
                        {
                            var value = state.Pop();
                            var targets = (IList<Instruction>)instruction.Operand;
                            if (value is Number number)
                            {
                                if ((ulong)number.Data < (ulong)targets.Count) state.Position = positions[targets[(int)number.Data]];
                                break;
                            }
                            var labels = targets.Select(target => { var branch = state.Clone(); branch.Position = positions[target]; return Schedule(branch); }).ToArray();
                            Load(value); Emit(OpCodes.Switch, labels); Emit(OpCodes.Br, Schedule(state)); return;
                        }
                    case Code.Brtrue:
                    case Code.Brtrue_S:
                    case Code.Brfalse:
                    case Code.Brfalse_S:
                        {
                            var value = state.Pop();
                            if (Truth(value) is bool result)
                            {
                                if (result == (instruction.OpCode.Code is Code.Brtrue or Code.Brtrue_S))
                                    state.Position = positions[(Instruction)instruction.Operand];
                            }
                            else { Branch(state, instruction.OpCode.Code is Code.Brtrue or Code.Brtrue_S ? OpCodes.Brtrue : OpCodes.Brfalse, value, (Instruction)instruction.Operand); return; }
                            break;
                        }
                    case Code.Beq:
                    case Code.Beq_S:
                    case Code.Bne_Un:
                    case Code.Bne_Un_S:
                    case Code.Blt:
                    case Code.Blt_S:
                    case Code.Blt_Un:
                    case Code.Blt_Un_S:
                    case Code.Bgt:
                    case Code.Bgt_S:
                    case Code.Bgt_Un:
                    case Code.Bgt_Un_S:
                    case Code.Ble:
                    case Code.Ble_S:
                    case Code.Ble_Un:
                    case Code.Ble_Un_S:
                    case Code.Bge:
                    case Code.Bge_S:
                    case Code.Bge_Un:
                    case Code.Bge_Un_S:
                        {
                            var right = state.Pop(); var left = state.Pop();
                            var condition = CompareBranch(instruction.OpCode.Code, left, right);
                            if (Truth(condition) is bool result)
                            {
                                if (result) state.Position = positions[(Instruction)instruction.Operand];
                            }
                            else { Branch(state, OpCodes.Brtrue, condition, (Instruction)instruction.Operand); return; }
                            break;
                        }
                    case Code.Castclass:
                    case Code.Isinst:
                    case Code.Box:
                    case Code.Unbox:
                    case Code.Unbox_Any:
                        {
                            var value = state.Pop();
                            var type = Sig((ITypeDefOrRef)instruction.Operand, instruction.OpCode.Code is Code.Box or Code.Unbox or Code.Unbox_Any);
                            if (value is Carrier carrier && instruction.OpCode.Code is Code.Castclass or Code.Isinst &&
                                (type.FullName == carrier.Type.FullName || type.ElementType == ElementType.Object))
                            { state.Stack.Add(value); break; }
                            if (value is Null && instruction.OpCode.Code is Code.Castclass or Code.Isinst) { state.Stack.Add(value); break; }
                            if (instruction.OpCode.Code == Code.Box && value is Number)
                            {
                                var key = currentPosition + ":" + type.FullName + ":" + ValueKey(value);
                                if (!boxes.TryGetValue(key, out var id)) boxes[key] = id = boxes.Count;
                                state.Boxes = state.Boxes.Remove(id); state.Stack.Add(new Boxed(id, value, type)); break;
                            }
                            if (instruction.OpCode.Code == Code.Unbox_Any && value is Boxed box && box.Type.FullName == type.FullName && !state.Boxes.ContainsKey(box.Id))
                            { state.Stack.Add(box.Content); break; }
                            if (value is Buffer b && instruction.OpCode.Code == Code.Castclass && type.FullName == b.Element.FullName + "[]") { state.Stack.Add(value); break; }
                            Load(value);
                            state.Stack.Add(Residual(instruction.OpCode, instruction.Operand, instruction.OpCode.Code switch
                            {
                                Code.Box => module.CorLibTypes.Object,
                                Code.Unbox => new ByRefSig(type),
                                _ => type
                            }));
                            break;
                        }
                    case Code.Call:
                    case Code.Callvirt:
                    case Code.Newobj:
                        {
                            var target = (IMethod)instruction.Operand;
                            var arguments = PopArguments(state, target.MethodSig, instruction.OpCode.Code != Code.Newobj);
                            var result = Call(state, target, arguments, instruction.OpCode);
                            if (result is not null) state.Stack.Add(result);
                            break;
                        }
                    case Code.Calli:
                        {
                            var pointer = state.Pop();
                            if (pointer is not Function function) throw new NotSupportedException("函数指针未解析");
                            var signature = (MethodSig)instruction.Operand;
                            var arguments = PopArguments(state, signature, true);
                            if (!new SigComparer().Equals(signature, function.Method.MethodSig))
                                throw new InvalidDataException("间接调用签名不一致");
                            var result = Call(state, function.Method, arguments, OpCodes.Call);
                            if (result is not null) state.Stack.Add(result);
                            break;
                        }
                    case Code.Ret:
                        if (fragment is not null)
                        {
                            var value = method.ReturnType.ElementType == ElementType.Void ? null : state.Pop();
                            if (value is not null) LoadAs(value, method.ReturnType);
                            fragment.Complete(output, state, value);
                            return;
                        }
                        if (method.ReturnType.ElementType != dnlib.DotNet.ElementType.Void) LoadAs(state.Pop(), method.ReturnType);
                        Emit(OpCodes.Ret); return;
                    case Code.Throw: Load(state.Pop()); Emit(OpCodes.Throw); return;
                    default: throw new NotSupportedException("未支持指令 " + instruction.OpCode.Name);
                }
            }
            catch (Exception exception) when (exception is not OutOfMemoryException)
            {
                throw new InvalidDataException($"方法 {method.MDToken}，IL_{instruction.Offset:X4}：{exception.Message}", exception);
            }
            finally { native?.Protect(emissionStart, capture); }
        }
        throw new InvalidDataException("方法缺少结束指令");
    }

    private int FindDispatch(int start)
    {
        var code = method.Body.Instructions;
        for (var i = start; i < code.Count; i++)
            if (code[i].OpCode.Code is Code.Br or Code.Br_S && code[i].Operand is Instruction target && positions[target] > start && positions[target] < i)
                return positions[target];
        throw new NotSupportedException("未识别虚拟机循环");
    }

    private static Value MakePointer(Value basis, Value offset) => offset is Choice c ? new Choice(c.Condition, MakePointer(basis, c.Yes), MakePointer(basis, c.No)) : new Pointer(basis, offset);

    private static bool HasPointer(Value value) => value is Pointer || value is Choice c && (HasPointer(c.Yes) || HasPointer(c.No));

    private void SplitStore(MachineState state, int index, Choice choice)
    {
        var yes = state.Clone(); yes.Locals[index] = choice.Yes;
        var no = state.Clone(); no.Locals[index] = choice.No;
        Load(choice.Condition);
        Emit(OpCodes.Brtrue, Schedule(yes));
        Emit(OpCodes.Br, Schedule(no));
    }

    private void Branch(MachineState state, OpCode code, Value value, Instruction target)
    {
        var taken = state.Clone(); taken.Position = positions[target];
        Load(value); Emit(code, Schedule(taken)); Emit(OpCodes.Br, Schedule(state));
    }

    private Value CompareBranch(Code code, Value left, Value right) => code switch
    {
        Code.Beq or Code.Beq_S => Binary(OpCodes.Ceq, left, right),
        Code.Bne_Un or Code.Bne_Un_S => Binary(OpCodes.Ceq, Binary(OpCodes.Ceq, left, right), new Number(0)),
        Code.Blt or Code.Blt_S => Binary(OpCodes.Clt, left, right),
        Code.Blt_Un or Code.Blt_Un_S => Binary(OpCodes.Clt_Un, left, right),
        Code.Bgt or Code.Bgt_S => Binary(OpCodes.Cgt, left, right),
        Code.Bgt_Un or Code.Bgt_Un_S => Binary(OpCodes.Cgt_Un, left, right),
        Code.Bge or Code.Bge_S => Binary(OpCodes.Ceq, Binary(OpCodes.Clt, left, right), new Number(0)),
        Code.Bge_Un or Code.Bge_Un_S => Binary(OpCodes.Ceq, Binary(OpCodes.Clt_Un, left, right), new Number(0)),
        Code.Ble or Code.Ble_S => Binary(OpCodes.Ceq, Binary(OpCodes.Cgt, left, right), new Number(0)),
        _ => Binary(OpCodes.Ceq, Binary(OpCodes.Cgt_Un, left, right), new Number(0))
    };

    private Value Binary(OpCode code, Value left, Value right)
    {
        if (code.Code is Code.Add or Code.Sub or Code.Mul && left is Runtime { Boolean: true }) return new Choice(left, Binary(code, new Number(1), right), Binary(code, new Number(0), right));
        if (code.Code is Code.Add or Code.Sub or Code.Mul && right is Runtime { Boolean: true }) return new Choice(right, Binary(code, left, new Number(1)), Binary(code, left, new Number(0)));
        if (left is Choice a) return new Choice(a.Condition, Binary(code, a.Yes, right), Binary(code, a.No, right));
        if (right is Choice b) return new Choice(b.Condition, Binary(code, left, b.Yes), Binary(code, left, b.No));
        if (left is Pointer firstPointer && right is Pointer secondPointer && firstPointer.Base == secondPointer.Base && code.Code is Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un or Code.Sub)
            return Binary(code, firstPointer.Offset, secondPointer.Offset);
        if (left is Pointer p && code.Code is Code.Add or Code.Sub)
            return MakePointer(p.Base, Binary(code, p.Offset, right));
        if (right is Pointer q && code.Code == Code.Add) return MakePointer(q.Base, Binary(code, left, q.Offset));
        if (left is Pointer lp && right is Pointer rp && lp.Base == rp.Base && code.Code is Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un or Code.Sub)
            return Binary(code, lp.Offset, rp.Offset);
        if (left is Number x && right is Number y)
        {
            var value = code.Code switch
            {
                Code.Add => unchecked(x.Data + y.Data),
                Code.Sub => unchecked(x.Data - y.Data),
                Code.Mul => unchecked(x.Data * y.Data),
                Code.Xor => x.Data ^ y.Data,
                Code.And => x.Data & y.Data,
                Code.Or => x.Data | y.Data,
                Code.Shl => x.Data << (int)y.Data,
                Code.Shr => x.Data >> (int)y.Data,
                Code.Shr_Un => (long)((ulong)x.Data >> (int)y.Data),
                Code.Div => x.Data / y.Data,
                Code.Div_Un => (long)((ulong)x.Data / (ulong)y.Data),
                Code.Rem => x.Data % y.Data,
                Code.Rem_Un => (long)((ulong)x.Data % (ulong)y.Data),
                Code.Ceq => x.Data == y.Data ? 1 : 0,
                Code.Clt => x.Data < y.Data ? 1 : 0,
                Code.Clt_Un => (ulong)x.Data < (ulong)y.Data ? 1 : 0,
                Code.Cgt => x.Data > y.Data ? 1 : 0,
                Code.Cgt_Un => (ulong)x.Data > (ulong)y.Data ? 1 : 0,
                _ => throw new NotSupportedException(code.Name)
            };
            return new Number(value);
        }
        if (code.Code == Code.Ceq && left is Null && right is Null) return new Number(1);
        if (code.Code == Code.Ceq && (left is Buffer && right is Null || left is Null && right is Buffer)) return new Number(0);
        if (code.Code == Code.Ceq && (left is KnownType or TypeHandle or Boxed && right is Null || left is Null && right is KnownType or TypeHandle or Boxed)) return new Number(0);
        if (code.Code == Code.Mul && left is Runtime { Boolean: true } && right is Number)
            return new Choice(left, right, new Number(0));
        if (code.Code == Code.Mul && right is Runtime { Boolean: true } && left is Number)
            return new Choice(right, left, new Number(0));
        if (left is Pointer || right is Pointer || left is Deferred || right is Deferred)
            return new Deferred(code, left, right);
        var comparison = code.Code is Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un;
        var numericType = NumericType(left, right);
        if (code.Code is Code.Shl or Code.Shr or Code.Shr_Un)
        { Load(left); LoadAs(right, module.CorLibTypes.Int32); }
        else if (TypeOf(left).IsValueType && TypeOf(right).IsValueType)
        { LoadAs(left, numericType); LoadAs(right, numericType); }
        else { Load(left); Load(right); }
        return Residual(code, null, comparison ? module.CorLibTypes.Int32 : numericType, comparison);
    }

    private TypeSig NumericType(Value left, Value right)
    {
        var types = new[] { TypeOf(left).ElementType, TypeOf(right).ElementType };
        if (types.Contains(dnlib.DotNet.ElementType.R8)) return module.CorLibTypes.Double;
        if (types.Contains(dnlib.DotNet.ElementType.R4)) return module.CorLibTypes.Single;
        if (types.Contains(dnlib.DotNet.ElementType.I8) || types.Contains(dnlib.DotNet.ElementType.U8)) return module.CorLibTypes.Int64;
        if (types.Contains(dnlib.DotNet.ElementType.I) || types.Contains(dnlib.DotNet.ElementType.U)) return module.CorLibTypes.IntPtr;
        return module.CorLibTypes.Int32;
    }

    private Value ConvertValue(Value value, OpCode code)
    {
        if (value is Pointer or LocalPointer) return value;
        if (value is Number n) return new Number(code.Code switch
        {
            Code.Conv_I1 => (sbyte)n.Data,
            Code.Conv_U1 => (byte)n.Data,
            Code.Conv_I2 => (short)n.Data,
            Code.Conv_U2 => (ushort)n.Data,
            Code.Conv_I4 => (int)n.Data,
            Code.Conv_U4 => (uint)n.Data,
            _ => n.Data
        });
        Load(value);
        return Residual(code, null, code.Code switch
        {
            Code.Conv_I8 => module.CorLibTypes.Int64,
            Code.Conv_U8 => module.CorLibTypes.UInt64,
            Code.Conv_I => module.CorLibTypes.IntPtr,
            Code.Conv_U => module.CorLibTypes.UIntPtr,
            _ => module.CorLibTypes.Int32
        });
    }

    private static bool? Truth(Value value) => value switch
    {
        Number n => n.Data != 0,
        Null => false,
        Buffer or Pointer or LocalPointer or Text or Function or KnownType or TypeHandle or Boxed or Carrier => true,
        _ => null
    };

    private Value Read(MachineState state, Value pointer, TypeSig type)
    {
        if (pointer is LocalAddress address) return ConvertRead(new Runtime(address.Slot, address.Slot.Type.ElementType == ElementType.Boolean), type);
        if (pointer is LocalPointer local) return ConvertRead(state.Locals[local.Index], type);
        if (pointer is Pointer { Base: Buffer buffer, Offset: Number offset })
        {
            Bounds(buffer, offset.Data, Size(type));
            if (state.Materialized.TryGetValue(buffer.Id, out var array))
            {
                LoadElementAddress(array, buffer, offset.Data);
                return type.ElementType == dnlib.DotNet.ElementType.ValueType ?
                    Residual(OpCodes.Ldobj, type.ToTypeDefOrRef(), type) : Residual(LoadIndirect(type), null, type);
            }
            if (buffer.Data is { } data)
            {
                var span = data.AsSpan((int)offset.Data, Size(type));
                return new Number(span.Length switch
                {
                    1 => type.ElementType == dnlib.DotNet.ElementType.I1 ? (sbyte)span[0] : span[0],
                    2 => type.ElementType == dnlib.DotNet.ElementType.I2 ? BitConverter.ToInt16(span) : BitConverter.ToUInt16(span),
                    4 => BitConverter.ToInt32(span),
                    8 => BitConverter.ToInt64(span),
                    _ => throw new NotSupportedException("数据宽度未支持")
                });
            }
            if (state.Memory.TryGetValue((buffer.Id, offset.Data), out var value)) return ConvertRead(value, type);
            if (buffer.Element.ElementType is ElementType.Object or ElementType.Class or ElementType.String or ElementType.SZArray or ElementType.Array) return new Null();
            if (buffer.Element.ElementType is ElementType.I1 or ElementType.U1 or ElementType.I2 or ElementType.U2 or ElementType.I4 or ElementType.U4 or ElementType.I8 or ElementType.U8 or ElementType.I or ElementType.U or ElementType.Boolean or ElementType.Char) return new Number(0);
            if (buffer.Element.ElementType is ElementType.R4 or ElementType.R8) return new Real(0, buffer.Element.ElementType == ElementType.R4);
            return new Runtime(Slot("mem" + buffer.Id + ":" + offset.Data + ":" + type.FullName, type));
        }
        if (pointer is Pointer { Base: Buffer }) throw new NotSupportedException("虚拟寄存器索引未确定 " + ValueKey(pointer));
        Load(pointer);
        return Residual(LoadIndirect(type), null, type);
    }

    private Value ConvertRead(Value value, TypeSig type)
    {
        if (value is Function or Pointer or LocalPointer or Buffer) return value;
        if (value is Number n) return type.ElementType switch
        {
            dnlib.DotNet.ElementType.I1 => new Number((sbyte)n.Data),
            dnlib.DotNet.ElementType.U1 => new Number((byte)n.Data),
            dnlib.DotNet.ElementType.I2 => new Number((short)n.Data),
            dnlib.DotNet.ElementType.U2 => new Number((ushort)n.Data),
            dnlib.DotNet.ElementType.I4 => new Number((int)n.Data),
            dnlib.DotNet.ElementType.U4 => new Number((uint)n.Data),
            _ => value
        };
        if (TypeOf(value).FullName == type.FullName || type.ElementType == dnlib.DotNet.ElementType.Object) return value;
        var source = TypeOf(value);
        if (source.ElementType == dnlib.DotNet.ElementType.Object) return value;
        return ConvertValue(value, type.ElementType switch
        {
            dnlib.DotNet.ElementType.I8 => OpCodes.Conv_I8,
            dnlib.DotNet.ElementType.U8 => OpCodes.Conv_U8,
            dnlib.DotNet.ElementType.I => OpCodes.Conv_I,
            dnlib.DotNet.ElementType.U => OpCodes.Conv_U,
            dnlib.DotNet.ElementType.I1 => OpCodes.Conv_I1,
            dnlib.DotNet.ElementType.U1 => OpCodes.Conv_U1,
            dnlib.DotNet.ElementType.I2 => OpCodes.Conv_I2,
            dnlib.DotNet.ElementType.U2 => OpCodes.Conv_U2,
            _ => OpCodes.Conv_I4
        });
    }

    private void Write(MachineState state, Value pointer, Value value, TypeSig type)
    {
        if (pointer is LocalAddress address) { LoadAs(value, address.Slot.Type); Emit(OpCodes.Stloc, address.Slot); return; }
        if (pointer is LocalPointer local) { state.Locals[local.Index] = value; return; }
        if (pointer is Pointer { Base: Buffer buffer, Offset: Number offset })
        {
            Bounds(buffer, offset.Data, Size(type));
            if (state.Materialized.TryGetValue(buffer.Id, out var array))
            {
                LoadElementAddress(array, buffer, offset.Data);
                LoadAs(value, type);
                if (type.ElementType == dnlib.DotNet.ElementType.ValueType) Emit(OpCodes.Stobj, type.ToTypeDefOrRef());
                else Emit(StoreIndirect(type));
                return;
            }
            if (buffer.Data is not null) throw new NotSupportedException("字节码被动态改写");
            if (value is Buffer stored && state.Materialized.TryGetValue(stored.Id, out var materialized)) value = materialized;
            else if (buffer.Mutable && value is Buffer { Virtual: false, Data: null } allocated && allocated.Element.ElementType != ElementType.Object)
                value = Materialize(allocated);
            if (!buffer.Mutable && value is Number or Text or Null)
            {
                state.Memory = state.Memory.SetItem((buffer.Id, offset.Data), ConvertRead(value, type));
                return;
            }
            if (value is Pointer or LocalPointer or Function or Buffer or Boxed or TypeHandle or KnownType or Carrier)
            {
                state.Memory = state.Memory.SetItem((buffer.Id, offset.Data), value);
                return;
            }
            var slot = Slot("mem" + buffer.Id + ":" + offset.Data + ":" + type.FullName, type);
            LoadAs(value, type);
            Emit(OpCodes.Stloc, slot);
            state.Memory = state.Memory.SetItem((buffer.Id, offset.Data), new Runtime(slot, value is Runtime { Boolean: true }));
            return;
        }
        Load(pointer); LoadAs(value, type); Emit(StoreIndirect(type));
    }

    private static void Bounds(Buffer buffer, long offset, int size)
    {
        var length = buffer.Data?.LongLength ?? (long)buffer.Length * Size(buffer.Element);
        if (offset < 0 || offset > length - size) throw new InvalidDataException("虚拟内存访问越界");
    }

    private Value[] PopArguments(MachineState state, MethodSig signature, bool includeThis)
    {
        var count = signature.Params.Count + (includeThis && signature.HasThis ? 1 : 0);
        var arguments = new Value[count];
        for (var i = count - 1; i >= 0; i--) arguments[i] = state.Pop();
        return arguments;
    }

    private Value? Call(MachineState state, IMethod target, Value[] arguments, OpCode code, int depth = 0)
    {
        if (target.DeclaringType.FullName == "System.Type" && target.Name == "GetTypeFromHandle" && arguments is [TypeHandle handle]) return new KnownType(handle.Type);
        if (target.DeclaringType.FullName == "System.Type" && target.Name == "IsInstanceOfType" && arguments is [KnownType known, var instance])
        {
            Load(instance); Emit(OpCodes.Isinst, known.Type); Emit(OpCodes.Ldnull);
            return Residual(OpCodes.Cgt_Un, null, module.CorLibTypes.Boolean, true);
        }
        var definition = target.ResolveMethodDef();
        if (definition is not null && tables.Initializers.Contains(definition)) return null;
        if (code.Code == Code.Newobj && definition is not null && CarrierLayout(definition) is { } layout)
        {
            tables.RecoveredCarriers.Add(definition.DeclaringType);
            return new Carrier(definition.DeclaringType, layout.ToImmutableDictionary(p => p.Key, p => arguments[p.Value]));
        }
        if (code.Code == Code.Newobj && target.DeclaringType.FullName == "System.String" &&
            arguments is [Pointer { Base: Buffer buffer, Offset: Number offset }])
        {
            var bytes = new List<byte>();
            for (long i = offset.Data; i + 1 < buffer.Length * Size(buffer.Element); i += 2)
            {
                var lo = Read(state, new Pointer(buffer, new Number(i)), module.CorLibTypes.Byte);
                var hi = Read(state, new Pointer(buffer, new Number(i + 1)), module.CorLibTypes.Byte);
                if (lo is not Number l || hi is not Number h) throw new NotSupportedException("字符串不是常量");
                if (l.Data == 0 && h.Data == 0) break;
                bytes.Add((byte)l.Data); bytes.Add((byte)h.Data);
            }
            var text = new Text(Encoding.Unicode.GetString(bytes.ToArray()));
            if (buffer.Virtual && offset.Data == 0 && stringScratch.TryGetValue(currentPosition, out var scratch) && state.Locals[scratch.Buffer] == buffer &&
                state.Locals[scratch.Pointer] is Pointer { Base: Buffer written, Offset: Number count } && written == buffer && count.Data >= bytes.Count + 2 &&
                state.Memory.TryGetValue((buffer.Id, bytes.Count), out var low) && low is Number { Data: 0 } &&
                state.Memory.TryGetValue((buffer.Id, bytes.Count + 1), out var high) && high is Number { Data: 0 })
                foreach (var key in state.Memory.Keys.Where(key => key.Item1 == buffer.Id).ToArray()) state.Memory = state.Memory.Remove(key);
            return text;
        }
        if (constrained is null && code.Code != Code.Newobj && definition is { HasBody: true } && definition.Module == module &&
            definition.Body.Instructions.Count <= 64 && !definition.Body.HasExceptionHandlers && depth < 8 &&
            definition.Body.Instructions.All(CanInline))
        {
            if (definition.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli)) tables.RecoveredProxies.Add(definition);
            return Inline(state, definition, arguments, depth);
        }
        if (target.DeclaringType.FullName == "System.String" && target.Name == ".ctor" && arguments is [Buffer chars] && chars.Element.ElementType == dnlib.DotNet.ElementType.Char && !state.Materialized.ContainsKey(chars.Id))
        {
            var text = new StringBuilder(chars.Length);
            for (var i = 0; i < chars.Length; i++)
            {
                if (Read(state, new Pointer(chars, new Number(i * 2)), module.CorLibTypes.Char) is not Number n)
                    throw new NotSupportedException("字符数组包含动态值");
                text.Append((char)n.Data);
            }
            return new Text(text.ToString());
        }
        var parameterTypes = new List<TypeSig>();
        if (code.Code != Code.Newobj && target.MethodSig.HasThis)
            parameterTypes.Add(constrained is not null ? new ByRefSig(Sig(constrained)) : target.DeclaringType.IsValueType || arguments[0] is Pointer or LocalPointer || TypeOf(arguments[0]) is ByRefSig ? new ByRefSig(Sig(target.DeclaringType)) : Sig(target.DeclaringType));
        parameterTypes.AddRange(target.MethodSig.Params.Select(t => SignatureTypes.Resolve(t, target)));
        for (var i = 0; i < arguments.Length; i++) LoadAs(arguments[i], parameterTypes[i]);
        if (constrained is not null) { Emit(OpCodes.Constrained, constrained); constrained = null; }
        if (code.Code == Code.Newobj) return Residual(code, target, Sig(target.DeclaringType));
        if (target.MethodSig.RetType.ElementType == dnlib.DotNet.ElementType.Void) { Emit(code, target); return null; }
        return Residual(code, target, SignatureTypes.Resolve(target.MethodSig.RetType, target));
    }

    private static bool CanInline(Instruction instruction) => instruction.IsLdarg() || instruction.IsLdcI4() || instruction.IsLdloc() || instruction.IsStloc() ||
        instruction.OpCode.Code is Code.Nop or Code.Ret or Code.Ldsflda or Code.Ldsfld or Code.Ldelema or Code.Ldelem_Ref or Code.Ldelem_I or Code.Castclass or Code.Calli or
            Code.Unbox or Code.Ldfld or Code.Ldflda or Code.Stfld or Code.Dup or Code.Pop or Code.Conv_I or
            Code.Conv_U or Code.Conv_I1 or Code.Conv_U1 or Code.Conv_I2 or Code.Conv_U2 or Code.Conv_I4 or
            Code.Conv_U4 or Code.Conv_I8 or Code.Conv_U8 or Code.Add or Code.Sub or Code.Mul or Code.Div or
            Code.Div_Un or Code.Rem or Code.Rem_Un or Code.Xor or Code.And or Code.Or or Code.Shl or
            Code.Shr or Code.Shr_Un or Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un or
            Code.Newarr or Code.Call or Code.Callvirt or Code.Newobj;

    private Value? Inline(MachineState state, MethodDef target, Value[] arguments, int depth)
    {
        var stack = new Stack<Value>();
        var locals = target.Body.Variables.Select(Default).ToArray();
        var previous = context;
        var prefix = context + "/" + target.MDToken.Raw;
        try
        {
            for (var position = 0; position < target.Body.Instructions.Count; position++)
            {
                context = prefix + ":" + position;
                var instruction = target.Body.Instructions[position];
                if (instruction.IsLdarg()) { stack.Push(arguments[instruction.GetParameter(target.Parameters).Index]); continue; }
                if (instruction.IsLdcI4()) { stack.Push(new Number(instruction.GetLdcI4Value())); continue; }
                if (instruction.IsLdloc()) { stack.Push(locals[instruction.GetLocal(target.Body.Variables).Index]); continue; }
                if (instruction.IsStloc()) { locals[instruction.GetLocal(target.Body.Variables).Index] = stack.Pop(); continue; }
                switch (instruction.OpCode.Code)
                {
                    case Code.Nop: break;
                    case Code.Ret: return target.ReturnType.ElementType == dnlib.DotNet.ElementType.Void ? null : stack.Pop();
                    case Code.Ldsflda:
                        {
                            var field = ((IField)instruction.Operand).ResolveFieldDef()!;
                            if (!field.HasFieldRVA || field.InitialValue is not { Length: > 0 } bytes) throw new NotSupportedException("代理字段无数据");
                            if (!dataBuffers.TryGetValue(field, out var buffer)) dataBuffers[field] = buffer = new Buffer(nextBuffer++, module.CorLibTypes.Byte, bytes.Length, bytes);
                            stack.Push(new Pointer(buffer, new Number(0))); break;
                        }
                    case Code.Ldsfld:
                        {
                            var reference = (IField)instruction.Operand;
                            var field = reference.ResolveFieldDef();
                            if (field is not null && tables.Tables.TryGetValue(field, out var entries))
                            {
                                if (!tableBuffers.TryGetValue(field, out var buffer))
                                    tableBuffers[field] = buffer = new Buffer(nextBuffer++, module.CorLibTypes.IntPtr, entries.Keys.Max() + 1);
                                foreach (var pair in entries) state.Memory = state.Memory.SetItem((buffer.Id, pair.Key * 8L), new Function(pair.Value));
                                stack.Push(buffer);
                            }
                            else stack.Push(Residual(instruction.OpCode, reference, reference.FieldSig.Type));
                            break;
                        }
                    case Code.Ldelema:
                        {
                            var index = stack.Pop(); var array = stack.Pop();
                            if (array is Buffer buffer) stack.Push(new Pointer(buffer, Binary(OpCodes.Mul, index, new Number(Size(buffer.Element)))));
                            else { Load(array); Load(index); stack.Push(Residual(instruction.OpCode, instruction.Operand, new ByRefSig(Sig((ITypeDefOrRef)instruction.Operand)))); }
                            break;
                        }
                    case Code.Ldelem_Ref:
                    case Code.Ldelem_I:
                        {
                            var index = stack.Pop(); var array = stack.Pop();
                            if (array is Buffer buffer)
                                stack.Push(Read(state, new Pointer(buffer, Binary(OpCodes.Mul, index, new Number(Size(buffer.Element)))), buffer.Element));
                            else { Load(array); Load(index); stack.Push(Residual(instruction.OpCode, null, instruction.OpCode.Code == Code.Ldelem_I ? module.CorLibTypes.IntPtr : module.CorLibTypes.Object)); }
                            break;
                        }
                    case Code.Castclass:
                        {
                            var value = stack.Pop(); var type = (ITypeDefOrRef)instruction.Operand;
                            if (value is Null || value is Carrier carrier && (type.FullName == carrier.Type.FullName || type.FullName == "System.Object")) stack.Push(value);
                            else { Load(value); stack.Push(Residual(instruction.OpCode, type, Sig(type))); }
                            break;
                        }
                    case Code.Unbox:
                        Load(stack.Pop()); stack.Push(Residual(instruction.OpCode, instruction.Operand, new ByRefSig(Sig((ITypeDefOrRef)instruction.Operand)))); break;
                    case Code.Ldfld:
                    case Code.Ldflda:
                        {
                            var field = (IField)instruction.Operand;
                            stack.Push(ReadField(stack.Pop(), field, instruction.OpCode));
                            break;
                        }
                    case Code.Stfld:
                        {
                            var value = stack.Pop(); var instance = stack.Pop();
                            Load(instance); LoadAs(value, ((IField)instruction.Operand).FieldSig.Type);
                            Emit(instruction.OpCode, instruction.Operand); break;
                        }
                    case Code.Dup: stack.Push(stack.Peek()); break;
                    case Code.Pop: stack.Pop(); break;
                    case Code.Conv_I:
                    case Code.Conv_U:
                    case Code.Conv_I1:
                    case Code.Conv_U1:
                    case Code.Conv_I2:
                    case Code.Conv_U2:
                    case Code.Conv_I4:
                    case Code.Conv_U4:
                    case Code.Conv_I8:
                    case Code.Conv_U8:
                        stack.Push(ConvertValue(stack.Pop(), instruction.OpCode)); break;
                    case Code.Add:
                    case Code.Sub:
                    case Code.Mul:
                    case Code.Div:
                    case Code.Div_Un:
                    case Code.Rem:
                    case Code.Rem_Un:
                    case Code.Xor:
                    case Code.And:
                    case Code.Or:
                    case Code.Shl:
                    case Code.Shr:
                    case Code.Shr_Un:
                    case Code.Ceq:
                    case Code.Clt:
                    case Code.Clt_Un:
                    case Code.Cgt:
                    case Code.Cgt_Un:
                        {
                            var right = stack.Pop(); var left = stack.Pop();
                            stack.Push(Binary(instruction.OpCode, left, right)); break;
                        }
                    case Code.Newarr:
                        Load(stack.Pop()); stack.Push(Residual(instruction.OpCode, instruction.Operand, new SZArraySig(Sig((ITypeDefOrRef)instruction.Operand)))); break;
                    case Code.Call:
                    case Code.Callvirt:
                    case Code.Newobj:
                        {
                            var called = (IMethod)instruction.Operand;
                            var count = called.MethodSig.Params.Count + (instruction.OpCode.Code != Code.Newobj && called.MethodSig.HasThis ? 1 : 0);
                            var args = new Value[count];
                            for (var i = count - 1; i >= 0; i--) args[i] = stack.Pop();
                            var result = Call(state, called, args, instruction.OpCode, depth + 1);
                            if (result is not null) stack.Push(result);
                            break;
                        }
                    case Code.Calli:
                        {
                            if (stack.Pop() is not Function function) throw new NotSupportedException("代理函数指针未解析");
                            var signature = (MethodSig)instruction.Operand;
                            if (!new SigComparer().Equals(signature, function.Method.MethodSig)) throw new InvalidDataException("代理调用签名不一致");
                            var args = new Value[signature.Params.Count + (signature.HasThis ? 1 : 0)];
                            for (var i = args.Length - 1; i >= 0; i--) args[i] = stack.Pop();
                            var result = Call(state, function.Method, args, OpCodes.Call, depth + 1);
                            if (result is not null) stack.Push(result);
                            break;
                        }
                    default: throw new NotSupportedException("代理包含未支持指令 " + instruction.OpCode.Name);
                }
            }
        }
        finally { context = previous; }
        throw new InvalidDataException("代理缺少返回指令");
    }

    private Value ReadField(Value instance, IField field, OpCode code)
    {
        if (instance is Carrier carrier)
        {
            if (code.Code != Code.Ldfld || field.ResolveFieldDef() is not { } definition || !carrier.Fields.TryGetValue(definition, out var value))
                throw new NotSupportedException("代理字段地址未解析");
            return value;
        }
        Load(instance);
        return Residual(code, field, code.Code == Code.Ldflda ? new ByRefSig(field.FieldSig.Type) : field.FieldSig.Type);
    }

    private Dictionary<FieldDef, int>? CarrierLayout(MethodDef constructor)
    {
        if (carrierLayouts.TryGetValue(constructor, out var cached)) return cached;
        carrierLayouts[constructor] = null;
        var type = constructor.DeclaringType;
        if (!constructor.IsInstanceConstructor || constructor.Module != module || !constructor.HasBody || constructor.Body.HasExceptionHandlers ||
            type.IsPublic || type.IsNestedPublic || type.IsValueType || type.HasGenericParameters || type.HasCustomAttributes ||
            type.BaseType?.FullName != "System.Object" || type.Methods.Count != 1 || type.Fields.Count != 5 || type.Fields.Any(f => f.IsStatic) ||
            !constructor.MethodSig.Params.Select(p => p.FullName).SequenceEqual(new[] { "System.Object", "System.IntPtr", "System.Object[]", "System.Int32", "System.Int32[]" })) return null;
        var code = constructor.Body.Instructions.Where(i => i.OpCode.Code != Code.Nop).ToArray();
        if (code.Length != 16 || code[^1].OpCode.Code != Code.Ret) return null;
        var result = new Dictionary<FieldDef, int>();
        for (var i = 0; i < 15; i += 3)
        {
            if (!code[i].IsLdarg() || code[i].GetParameter(constructor.Parameters).Index != 0 ||
                !code[i + 1].IsLdarg() || code[i + 1].GetParameter(constructor.Parameters).Index is < 1 or > 5 ||
                code[i + 2].OpCode.Code != Code.Stfld || code[i + 2].Operand is not IField reference || reference.ResolveFieldDef() is not { } field ||
                field.DeclaringType != type || !result.TryAdd(field, code[i + 1].GetParameter(constructor.Parameters).Index - 1)) return null;
            if (field.FieldType.FullName != constructor.MethodSig.Params[result[field]].FullName) return null;
        }
        if (module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody && m != constructor).SelectMany(m => m.Body.Instructions)
            .Any(i => i.OpCode.Code is Code.Stfld or Code.Ldflda && i.Operand is IField f && f.ResolveFieldDef() is { } field && field.DeclaringType == type)) return null;
        carrierLayouts[constructor] = result;
        return result;
    }

    private Local Slot(string name, TypeSig type)
    {
        if (slots.TryGetValue(name, out var slot)) return slot;
        slot = new Local(type) { Name = "value" + output.Variables.Count };
        output.Variables.Add(slot); slots[name] = slot;
        return slot;
    }

    private Runtime Residual(OpCode code, object? operand, TypeSig type, bool boolean = false)
    {
        Emit(code, operand);
        var slot = Slot("tmp" + currentPosition + context + ":" + type.FullName, type);
        Emit(OpCodes.Stloc, slot);
        return new Runtime(slot, boolean);
    }

    private Runtime Materialize(Buffer buffer)
    {
        if (activeState.Materialized.TryGetValue(buffer.Id, out var existing)) return existing;
        if (buffer.Data is not null) throw new NotSupportedException("静态载荷不能作为运行时数组传出");
        var slot = Slot("array" + buffer.Id, new SZArraySig(buffer.Element));
        Emit(OpCodes.Ldc_I4, buffer.Length);
        Emit(OpCodes.Newarr, buffer.Element.ToTypeDefOrRef());
        Emit(OpCodes.Stloc, slot);
        var array = new Runtime(slot);
        activeState.Materialized = activeState.Materialized.SetItem(buffer.Id, array);
        foreach (var pair in activeState.Memory.Where(p => p.Key.Item1 == buffer.Id).OrderBy(p => p.Key.Item2).ToArray())
        {
            LoadElementAddress(array, buffer, pair.Key.Item2);
            LoadAs(pair.Value, buffer.Element);
            if (buffer.Element.ElementType == dnlib.DotNet.ElementType.ValueType) Emit(OpCodes.Stobj, buffer.Element.ToTypeDefOrRef());
            else Emit(StoreIndirect(buffer.Element));
        }
        return array;
    }

    private void LoadElementAddress(Runtime array, Buffer buffer, long offset)
    {
        var width = Size(buffer.Element);
        if (offset < 0 || offset % width != 0 || offset / width >= buffer.Length)
            throw new NotSupportedException("数组地址未对齐");
        Load(array);
        Emit(OpCodes.Ldc_I4, checked((int)(offset / width)));
        Emit(OpCodes.Ldelema, buffer.Element.ToTypeDefOrRef());
    }

    private void Load(Value value)
    {
        switch (value)
        {
            case Number n:
                if (n.Data is >= int.MinValue and <= int.MaxValue) Emit(OpCodes.Ldc_I4, (int)n.Data);
                else Emit(OpCodes.Ldc_I8, n.Data);
                break;
            case Text t: Emit(OpCodes.Ldstr, t.Data); break;
            case Real r: if (r.Single) Emit(OpCodes.Ldc_R4, (float)r.Data); else Emit(OpCodes.Ldc_R8, r.Data); break;
            case Null: Emit(OpCodes.Ldnull); break;
            case Runtime r: Emit(OpCodes.Ldloc, r.Slot); break;
            case Argument a: Emit(OpCodes.Ldarg, a.Parameter); break;
            case LocalAddress a: Emit(OpCodes.Ldloca, a.Slot); break;
            case Function f: Emit(OpCodes.Ldftn, f.Method); break;
            case Buffer b: Load(Materialize(b)); break;
            case Boxed b:
                if (!activeState.Boxes.TryGetValue(b.Id, out var boxed))
                {
                    var local = Slot("box" + b.Id, module.CorLibTypes.Object);
                    LoadAs(b.Content, b.Type); Emit(OpCodes.Box, b.Type.ToTypeDefOrRef()); Emit(OpCodes.Stloc, local);
                    boxed = new Runtime(local); activeState.Boxes = activeState.Boxes.SetItem(b.Id, boxed);
                }
                Load(boxed); break;
            case TypeHandle handle: Emit(OpCodes.Ldtoken, handle.Type); break;
            case KnownType type:
                Emit(OpCodes.Ldtoken, type.Type);
                Emit(OpCodes.Call, new MemberRefUser(module, "GetTypeFromHandle", MethodSig.CreateStatic(module.CorLibTypes.GetTypeRef("System", "Type").ToTypeSig(), new ValueTypeSig(module.CorLibTypes.GetTypeRef("System", "RuntimeTypeHandle"))), module.CorLibTypes.GetTypeRef("System", "Type")));
                break;
            case Deferred d: Load(d.Left); Load(d.Right); Emit(d.Code); break;
            case Choice c:
                {
                    var yes = Instruction.Create(OpCodes.Nop);
                    var end = Instruction.Create(OpCodes.Nop);
                    Load(c.Condition); Emit(OpCodes.Brtrue, yes);
                    Load(c.No); Emit(OpCodes.Br, end);
                    output.Instructions.Add(yes); Load(c.Yes); output.Instructions.Add(end);
                    break;
                }
            default: throw new NotSupportedException("静态地址泄漏到输出：" + (value is Pointer pointer ? ValueKey(pointer) + (pointer.Base is Buffer buffer ? $"，{buffer.Element}，{buffer.Length}，{buffer.Data is not null}" : "") : value.GetType().Name));
        }
    }

    private void LoadAs(Value value, TypeSig type)
    {
        if (value is LocalPointer pointer && type is ByRefSig referenceType)
        {
            if (activeState.Locals[pointer.Index] is not Runtime runtime)
            {
                var local = Slot("il" + pointer.Index, referenceType.Next);
                if (referenceType.Next.IsValueType && referenceType.Next.ElementType == ElementType.ValueType)
                { Emit(OpCodes.Ldloca, local); Emit(OpCodes.Initobj, referenceType.Next.ToTypeDefOrRef()); }
                else { LoadAs(activeState.Locals[pointer.Index], referenceType.Next); Emit(OpCodes.Stloc, local); }
                runtime = new Runtime(local); activeState.Locals[pointer.Index] = runtime;
            }
            Emit(OpCodes.Ldloca, runtime.Slot); return;
        }
        if (value is Pointer { Base: Buffer { Data: null } buffer, Offset: Number offset } && type is ByRefSig reference)
        {
            if (activeState.Materialized.TryGetValue(buffer.Id, out var array))
            {
                LoadElementAddress(array, buffer, offset.Data); return;
            }
            var existing = Read(activeState, value, reference.Next);
            Local address;
            if (existing is Runtime runtime && runtime.Slot.Type.FullName == reference.Next.FullName) address = runtime.Slot;
            else
            {
                address = Slot("address" + buffer.Id + ":" + offset.Data + ":" + reference.Next.FullName, reference.Next);
                LoadAs(existing, reference.Next); Emit(OpCodes.Stloc, address);
                activeState.Memory = activeState.Memory.SetItem((buffer.Id, offset.Data), new Runtime(address));
            }
            Emit(OpCodes.Ldloca, address); return;
        }
        Load(value);
        var source = TypeOf(value);
        if (type.ElementType == dnlib.DotNet.ElementType.Object && source.IsValueType) Emit(OpCodes.Box, source.ToTypeDefOrRef());
        else if (!type.IsValueType && !source.IsValueType && type is not ByRefSig and not PtrSig && source is not ByRefSig and not PtrSig &&
            type.ElementType != ElementType.Object && source.FullName != type.FullName && value is not Null)
            Emit(OpCodes.Castclass, type.ToTypeDefOrRef());
        else if (type.ElementType is dnlib.DotNet.ElementType.I8 or dnlib.DotNet.ElementType.U8 && source.ElementType is not dnlib.DotNet.ElementType.I8 and not dnlib.DotNet.ElementType.U8)
            Emit(type.ElementType == dnlib.DotNet.ElementType.I8 ? OpCodes.Conv_I8 : OpCodes.Conv_U8);
        else if (type.ElementType is dnlib.DotNet.ElementType.I or dnlib.DotNet.ElementType.U && source.ElementType is not dnlib.DotNet.ElementType.I and not dnlib.DotNet.ElementType.U)
            Emit(type.ElementType == dnlib.DotNet.ElementType.I ? OpCodes.Conv_I : OpCodes.Conv_U);
        else if (type.ElementType is dnlib.DotNet.ElementType.I4 or dnlib.DotNet.ElementType.U4 && source.ElementType is dnlib.DotNet.ElementType.I8 or dnlib.DotNet.ElementType.U8 or dnlib.DotNet.ElementType.I or dnlib.DotNet.ElementType.U)
            Emit(type.ElementType == dnlib.DotNet.ElementType.I4 ? OpCodes.Conv_I4 : OpCodes.Conv_U4);
    }

    private TypeSig TypeOf(Value value) => value switch
    {
        Runtime r => r.Slot.Type,
        Argument a => a.Parameter.Type,
        LocalAddress a => new ByRefSig(a.Slot.Type),
        Buffer b => new SZArraySig(b.Element),
        Choice c => TypeOf(c.Yes),
        Text => module.CorLibTypes.String,
        Number n => n.Data is >= int.MinValue and <= int.MaxValue ? module.CorLibTypes.Int32 : module.CorLibTypes.Int64,
        Real r => r.Single ? module.CorLibTypes.Single : module.CorLibTypes.Double,
        Boxed => module.CorLibTypes.Object,
        TypeHandle => new ValueTypeSig(module.CorLibTypes.GetTypeRef("System", "RuntimeTypeHandle")),
        KnownType => module.CorLibTypes.GetTypeRef("System", "Type").ToTypeSig(),
        Carrier carrier => carrier.Type.ToTypeSig(),
        Null => module.CorLibTypes.Object,
        _ => module.CorLibTypes.IntPtr
    };

    private TypeSig Sig(ITypeDefOrRef type, bool value = false) => type is TypeSpec specification ? specification.TypeSig : module.CorLibTypes.GetCorLibTypeSig(type) ?? (value || valueTypes.Contains(type.FullName) || type.IsValueType ? new ValueTypeSig(type) : type.ToTypeSig());

    private void LoadArray(Value array, Instruction instruction)
    {
        Load(array);
        if (TypeOf(array) is SZArraySig or ArraySig) return;
        var element = instruction.OpCode.Code switch
        {
            Code.Stelem_I2 => module.CorLibTypes.Char,
            Code.Stelem_I1 => module.CorLibTypes.Byte,
            Code.Stelem_I4 => module.CorLibTypes.Int32,
            Code.Stelem_I8 => module.CorLibTypes.Int64,
            _ => module.CorLibTypes.Object
        };
        Emit(OpCodes.Castclass, new TypeSpecUser(new SZArraySig(element)));
    }

    private TypeSig ArrayElementType(Instruction instruction, Value array) => instruction.OpCode.Code switch
    {
        Code.Ldelem_I1 or Code.Stelem_I1 => module.CorLibTypes.SByte,
        Code.Ldelem_U1 => module.CorLibTypes.Byte,
        Code.Ldelem_I2 or Code.Stelem_I2 => module.CorLibTypes.Int16,
        Code.Ldelem_U2 => module.CorLibTypes.UInt16,
        Code.Ldelem_I4 or Code.Stelem_I4 => module.CorLibTypes.Int32,
        Code.Ldelem_U4 => module.CorLibTypes.UInt32,
        Code.Ldelem_I8 or Code.Stelem_I8 => module.CorLibTypes.Int64,
        Code.Ldelem_I or Code.Stelem_I => module.CorLibTypes.IntPtr,
        Code.Ldelem_R4 or Code.Stelem_R4 => module.CorLibTypes.Single,
        Code.Ldelem_R8 or Code.Stelem_R8 => module.CorLibTypes.Double,
        Code.Ldelem or Code.Stelem => Sig((ITypeDefOrRef)instruction.Operand),
        _ => TypeOf(array) is SZArraySig sig ? sig.Next : module.CorLibTypes.Object
    };

    private TypeSig IndirectType(Instruction instruction) => instruction.OpCode.Code switch
    {
        Code.Ldind_I1 or Code.Stind_I1 => module.CorLibTypes.SByte,
        Code.Ldind_U1 => module.CorLibTypes.Byte,
        Code.Ldind_I2 or Code.Stind_I2 => module.CorLibTypes.Int16,
        Code.Ldind_U2 => module.CorLibTypes.UInt16,
        Code.Ldind_I4 or Code.Stind_I4 => module.CorLibTypes.Int32,
        Code.Ldind_U4 => module.CorLibTypes.UInt32,
        Code.Ldind_I8 or Code.Stind_I8 => module.CorLibTypes.Int64,
        Code.Ldind_R4 or Code.Stind_R4 => module.CorLibTypes.Single,
        Code.Ldind_R8 or Code.Stind_R8 => module.CorLibTypes.Double,
        Code.Ldind_Ref or Code.Stind_Ref => module.CorLibTypes.Object,
        Code.Ldobj or Code.Stobj => Sig((ITypeDefOrRef)instruction.Operand),
        _ => module.CorLibTypes.IntPtr
    };

    private static int Size(TypeSig type) => type.ElementType switch
    {
        dnlib.DotNet.ElementType.I1 or dnlib.DotNet.ElementType.U1 or dnlib.DotNet.ElementType.Boolean => 1,
        dnlib.DotNet.ElementType.I2 or dnlib.DotNet.ElementType.U2 or dnlib.DotNet.ElementType.Char => 2,
        dnlib.DotNet.ElementType.I4 or dnlib.DotNet.ElementType.U4 or dnlib.DotNet.ElementType.R4 => 4,
        _ => 8
    };

    private static OpCode LoadIndirect(TypeSig type) => type.ElementType switch
    {
        dnlib.DotNet.ElementType.I1 => OpCodes.Ldind_I1,
        dnlib.DotNet.ElementType.U1 or dnlib.DotNet.ElementType.Boolean => OpCodes.Ldind_U1,
        dnlib.DotNet.ElementType.I2 => OpCodes.Ldind_I2,
        dnlib.DotNet.ElementType.U2 or dnlib.DotNet.ElementType.Char => OpCodes.Ldind_U2,
        dnlib.DotNet.ElementType.I4 => OpCodes.Ldind_I4,
        dnlib.DotNet.ElementType.U4 => OpCodes.Ldind_U4,
        dnlib.DotNet.ElementType.I8 or dnlib.DotNet.ElementType.U8 => OpCodes.Ldind_I8,
        dnlib.DotNet.ElementType.I or dnlib.DotNet.ElementType.U => OpCodes.Ldind_I,
        dnlib.DotNet.ElementType.R4 => OpCodes.Ldind_R4,
        dnlib.DotNet.ElementType.R8 => OpCodes.Ldind_R8,
        _ => OpCodes.Ldind_Ref
    };

    private static OpCode StoreIndirect(TypeSig type) => type.ElementType switch
    {
        dnlib.DotNet.ElementType.I1 or dnlib.DotNet.ElementType.U1 or dnlib.DotNet.ElementType.Boolean => OpCodes.Stind_I1,
        dnlib.DotNet.ElementType.I2 or dnlib.DotNet.ElementType.U2 or dnlib.DotNet.ElementType.Char => OpCodes.Stind_I2,
        dnlib.DotNet.ElementType.I4 or dnlib.DotNet.ElementType.U4 => OpCodes.Stind_I4,
        dnlib.DotNet.ElementType.I8 or dnlib.DotNet.ElementType.U8 => OpCodes.Stind_I8,
        dnlib.DotNet.ElementType.I or dnlib.DotNet.ElementType.U => OpCodes.Stind_I,
        dnlib.DotNet.ElementType.R4 => OpCodes.Stind_R4,
        dnlib.DotNet.ElementType.R8 => OpCodes.Stind_R8,
        _ => OpCodes.Stind_Ref
    };

    private void Emit(OpCode code, object? operand = null) => output.Instructions.Add(new Instruction(code, operand));
}






















