using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed class NativeExceptionRecovery
{
    internal sealed record CaptureState(ExceptionHandler Handler, MachineState State);
    private readonly MethodDef method;
    private readonly CilBody body;
    private readonly Func<MachineState, Instruction> schedule;
    private readonly Dictionary<Instruction, int> positions;
    private readonly List<(int Region, Instruction[] Code)> nodes = [];
    private readonly Dictionary<Instruction, int> cases = [];
    private readonly Local exception;
    private readonly Local context;
    private readonly Local resume;
    private readonly Local? result;
    private readonly HashSet<int> stackArrays = [];
    private int stackPointer = -1;

    internal NativeExceptionRecovery(ModuleDefMD module, MethodDef method, CilBody body, Func<MachineState, Instruction> schedule)
    {
        this.method = method; this.body = body; this.schedule = schedule;
        if (method.Body.ExceptionHandlers.Count != 1 || method.Body.ExceptionHandlers[0].HandlerType != ExceptionHandlerType.Catch)
            throw new NotSupportedException("虚拟机原生异常区未识别：" + method.MDToken);
        positions = method.Body.Instructions.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var code = method.Body.Instructions;
        var handlerPosition = positions[method.Body.ExceptionHandlers[0].HandlerStart];
        if (handlerPosition + 1 < code.Count && code[handlerPosition].IsLdcI4() && code[handlerPosition].GetLdcI4Value() == 0 && code[handlerPosition + 1].IsStloc())
        {
            stackPointer = code[handlerPosition + 1].GetLocal(method.Body.Variables).Index;
            for (var index = 0; index + 2 < code.Count; index++)
            {
                if (!code[index].IsLdloc() || !code[index + 1].IsLdloc() || code[index + 1].GetLocal(method.Body.Variables).Index != stackPointer) continue;
                var array = code[index].GetLocal(method.Body.Variables);
                if (array.Type.RemovePinned() is not SZArraySig) continue;
                var end = index + 2;
                if (code[end].IsLdcI4() && end + 1 < code.Count && code[end + 1].OpCode.Code is Code.Add or Code.Sub) end += 2;
                if (end < code.Count && code[end].OpCode.Code is Code.Ldelema or Code.Ldelem_Ref or Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2 or Code.Ldelem_I4 or Code.Ldelem_I8 or Code.Stelem_Ref) stackArrays.Add(array.Index);
            }
        }
        exception = new Local(module.CorLibTypes.GetTypeRef("System", "Exception").ToTypeSig());
        context = new Local(module.CorLibTypes.Int32); resume = new Local(module.CorLibTypes.Int32);
        body.Variables.Add(exception); body.Variables.Add(context); body.Variables.Add(resume);
        if (method.ReturnType.ElementType != ElementType.Void) { result = new Local(method.ReturnType); body.Variables.Add(result); }
    }

    internal CaptureState? Capture(int position, MachineState state)
    {
        var handler = method.Body.ExceptionHandlers[0];
        if (position < positions[handler.TryStart] || position >= positions[handler.TryEnd]) return null;
        return new CaptureState(handler, state.Clone());
    }

    internal void EndNode(int start, int owner) => nodes.Add((owner, body.Instructions.Skip(start).ToArray()));

    internal bool StackAllocation(int next)
    {
        var code = method.Body.Instructions;
        if (next + 2 >= code.Count || code[next].OpCode.Code != Code.Dup || !code[next + 1].IsStloc() || !code[next + 2].IsStloc()) return false;
        return stackArrays.Contains(code[next + 1].GetLocal(method.Body.Variables).Index) || stackArrays.Contains(code[next + 2].GetLocal(method.Body.Variables).Index);
    }

    internal void TrimStack(MachineState state)
    {
        if (stackPointer < 0 || state.Position != positions[method.Body.ExceptionHandlers[0].TryStart] || state.Locals[stackPointer] is not Number { Data: >= 0 } depth) return;
        foreach (var index in stackArrays)
        {
            if (state.Locals[index] is not Buffer { Virtual: true, Data: null } buffer || depth.Data > buffer.Length) continue;
            var width = buffer.Element.ElementType switch
            {
                ElementType.I1 or ElementType.U1 or ElementType.Boolean => 1,
                ElementType.I2 or ElementType.U2 or ElementType.Char => 2,
                ElementType.I4 or ElementType.U4 or ElementType.R4 => 4,
                _ => 8
            };
            foreach (var key in state.Memory.Keys.Where(key => key.Item1 == buffer.Id && key.Item2 >= depth.Data * width).ToArray())
                state.Memory = state.Memory.Remove(key);
        }
    }

    internal void Protect(int start, CaptureState? capture)
    {
        if (!body.Instructions.Skip(start).Any(CanThrow)) return;
        var index = -1;
        if (capture is not null)
        {
            var state = capture.State;
            if (stackPointer >= 0)
            {
                state.Locals[stackPointer] = new Number(0);
                var buffers = stackArrays.Select(index => state.Locals[index]).Select(value => value is Pointer pointer ? pointer.Base : value).OfType<Buffer>().Where(buffer => buffer.Virtual).Select(buffer => buffer.Id).ToHashSet();
                foreach (var key in state.Memory.Keys.Where(key => buffers.Contains(key.Item1)).ToArray()) state.Memory = state.Memory.Remove(key);
            }
            state.NativeRegion = 1;
            state.Position = positions[capture.Handler.HandlerStart];
            state.Stack.Clear(); state.Stack.Add(new Runtime(exception));
            var target = schedule(state);
            if (!cases.TryGetValue(target, out index)) cases[target] = index = cases.Count;
        }
        body.Instructions.Insert(start, Instruction.Create(OpCodes.Ldc_I4, index));
        body.Instructions.Insert(start + 1, Instruction.Create(OpCodes.Stloc, context));
    }

    internal static bool CanThrow(Instruction instruction) => instruction.OpCode.Code is Code.Call or Code.Callvirt or Code.Newobj or Code.Newarr or Code.Throw or Code.Rethrow or
        Code.Div or Code.Div_Un or Code.Rem or Code.Rem_Un or Code.Ldfld or Code.Ldflda or Code.Stfld or Code.Ldsfld or Code.Stsfld or Code.Box or Code.Unbox or Code.Unbox_Any or Code.Castclass or
        Code.Ldelem or Code.Ldelem_Ref or Code.Ldelem_I or Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2 or Code.Ldelem_I4 or Code.Ldelem_U4 or Code.Ldelem_I8 or Code.Ldelem_R4 or Code.Ldelem_R8 or Code.Ldelema or
        Code.Stelem or Code.Stelem_Ref or Code.Stelem_I or Code.Stelem_I1 or Code.Stelem_I2 or Code.Stelem_I4 or Code.Stelem_I8 or Code.Stelem_R4 or Code.Stelem_R8 or Code.Ldobj or Code.Stobj or
        Code.Ldind_I or Code.Ldind_I1 or Code.Ldind_U1 or Code.Ldind_I2 or Code.Ldind_U2 or Code.Ldind_I4 or Code.Ldind_U4 or Code.Ldind_I8 or Code.Ldind_Ref or Code.Stind_I or Code.Stind_I1 or Code.Stind_I2 or Code.Stind_I4 or Code.Stind_I8 or Code.Stind_Ref or
        Code.Ldlen or Code.Ldvirtftn or Code.Initobj or Code.Add_Ovf or Code.Add_Ovf_Un or Code.Sub_Ovf or Code.Sub_Ovf_Un or Code.Mul_Ovf or Code.Mul_Ovf_Un or Code.Conv_Ovf_I or Code.Conv_Ovf_U or Code.Conv_Ovf_I_Un or Code.Conv_Ovf_U_Un;

    internal void Finish()
    {
        var normal = nodes.Where(n => n.Region == 0).SelectMany(n => n.Code).ToArray();
        var caught = nodes.Where(n => n.Region != 0).SelectMany(n => n.Code).ToArray();
        var normalLabels = nodes.Where(n => n.Region == 0).Select(n => n.Code[0]).ToHashSet();
        var destinations = new Dictionary<Instruction, int>();
        var portal = Instruction.Create(OpCodes.Nop);
        var start = Instruction.Create(OpCodes.Nop);
        var handler = Instruction.Create(OpCodes.Stloc, exception);
        var exit = Instruction.Create(OpCodes.Nop);
        var rewritten = new List<Instruction>();
        foreach (var instruction in caught)
        {
            if (instruction.OpCode.Code is Code.Leave or Code.Leave_S && instruction.Operand is Instruction target && normalLabels.Contains(target))
            {
                if (!destinations.TryGetValue(target, out var index)) destinations[target] = index = destinations.Count;
                instruction.OpCode = OpCodes.Ldc_I4; instruction.Operand = index;
                rewritten.Add(instruction); rewritten.Add(Instruction.Create(OpCodes.Stloc, resume)); rewritten.Add(Instruction.Create(OpCodes.Leave, portal));
            }
            else rewritten.Add(instruction);
        }
        body.Instructions.Clear();
        body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4_M1)); body.Instructions.Add(Instruction.Create(OpCodes.Stloc, resume));
        body.Instructions.Add(portal); body.Instructions.Add(start);
        body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, resume)); body.Instructions.Add(Instruction.Create(OpCodes.Switch, destinations.OrderBy(p => p.Value).Select(p => p.Key).ToArray()));
        void Append(IEnumerable<Instruction> code, bool isNormal)
        {
            foreach (var instruction in code)
            {
                if (instruction.OpCode.Code == Code.Ret)
                {
                    if (result is not null) { instruction.OpCode = OpCodes.Stloc; instruction.Operand = result; body.Instructions.Add(instruction); body.Instructions.Add(Instruction.Create(OpCodes.Leave, exit)); }
                    else { instruction.OpCode = OpCodes.Leave; instruction.Operand = exit; body.Instructions.Add(instruction); }
                }
                else
                {
                    if (isNormal && instruction.OpCode.Code is Code.Leave or Code.Leave_S) instruction.OpCode = OpCodes.Br;
                    body.Instructions.Add(instruction);
                }
            }
        }
        Append(normal, true);
        body.Instructions.Add(handler); body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, context));
        body.Instructions.Add(Instruction.Create(OpCodes.Switch, cases.OrderBy(p => p.Value).Select(p => p.Key).ToArray()));
        body.Instructions.Add(Instruction.Create(OpCodes.Rethrow));
        Append(rewritten, false);
        body.Instructions.Add(exit);
        if (result is not null) body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, result));
        body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Catch) { TryStart = start, TryEnd = handler, HandlerStart = handler, HandlerEnd = exit, CatchType = method.Body.ExceptionHandlers[0].CatchType });
    }
}

