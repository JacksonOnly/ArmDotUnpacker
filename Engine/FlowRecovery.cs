using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal static class FlowRecovery
{
    internal static bool Matches(MethodDef method, PointerTables tables) => method.HasBody &&
        (method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli) &&
        method.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldsfld && i.Operand is IField f && f.ResolveFieldDef() is { } field && tables.Tables.TryGetValue(field, out var entries) && entries.Values.Any(m => IsController(m.MethodSig))) || InlineLayout.Read(method) is not null);

    private static bool IsController(MethodSig sig) => sig.Params.Count >= 3 && sig.Params.Take(3).All(t => t.FullName == "System.Int32&");

    internal static CilBody Restore(ModuleDefMD module, MethodDef host, PointerTables tables)
    {
        host.Body.SimplifyMacros(host.Parameters);
        var code = host.Body.Instructions;
        var inline = InlineLayout.Read(host);
        var call = code.Select((i, n) => (i, n)).SingleOrDefault(p => p.i.OpCode.Code == Code.Calli && IsController((MethodSig)p.i.Operand));
        var table = new Dictionary<int, IMethod>();
        Instruction[] arguments = [];
        Local[] controls;
        if (call.i is not null)
        {
            var signature = (MethodSig)call.i.Operand;
            if (code[call.n - 1].OpCode.Code != Code.Ldelem_I || !code[call.n - 2].IsLdloc() || code[call.n - 3].Operand is not IField fieldRef) throw new NotSupportedException("控制流分发表加载未识别");
            table = tables.Tables[fieldRef.ResolveFieldDef()];
            arguments = code.Skip(call.n - 3 - signature.Params.Count).Take(signature.Params.Count).ToArray();
            if (arguments.Take(3).Any(i => i.OpCode.Code != Code.Ldloca)) throw new NotSupportedException("控制流状态参数未识别");
            controls = arguments.Take(3).Select(i => (Local)i.Operand).ToArray();
        }
        else if (inline is not null) controls = [inline.Pc, inline.Flag, inline.Leave];
        else throw new NotSupportedException("控制流入口未识别");
        var limit = call.i is not null ? call.n : code.IndexOf(inline!.Entry);
        int Initial(Local local)
        {
            for (var i = 1; i < limit; i++)
                if (code[i].IsStloc() && code[i].GetLocal(host.Body.Variables) == local && code[i - 1].IsLdcI4()) return code[i - 1].GetLdcI4Value();
            throw new InvalidDataException("控制流初始状态缺失");
        }
        var first = Initial(controls[0]);
        var terminal = -1;
        for (var i = 0; i + 2 < code.Count; i++)
            if (code[i].IsLdloc() && code[i].GetLocal(host.Body.Variables) == controls[1] && code[i + 1].IsLdcI4() && code[i + 2].OpCode.FlowControl == FlowControl.Cond_Branch)
            { terminal = code[i + 1].GetLdcI4Value(); break; }
        if (terminal < 0) throw new InvalidDataException("控制流结束状态缺失");
        int? rethrowKind = null;
        for (var i = 0; i + 5 < limit; i++)
        {
            if (!code[i].IsLdloc() || code[i].GetLocal(host.Body.Variables) != controls[1] || !code[i + 1].IsLdcI4() ||
                code[i + 2].OpCode.Code is not (Code.Bne_Un or Code.Bne_Un_S) || code[i + 2].Operand is not Instruction next) continue;
            var end = code.IndexOf(next);
            if (end <= i + 3 || end > limit) continue;
            var arm = code.Skip(i + 3).Take(end - i - 3).ToArray();
            if (arm.Length < 7 || !arm[0].IsLdcI4() || arm[0].GetLdcI4Value() != Initial(controls[1]) || !arm[1].IsStloc() || arm[1].GetLocal(host.Body.Variables) != controls[1] ||
                !arm[2].IsLdloc() || !arm[3].IsLdcI4() || arm[4].OpCode.Code != Code.Ldelem_Ref || arm[5].OpCode.Code != Code.Castclass ||
                arm[5].Operand is not ITypeDefOrRef type || type.FullName != "System.Exception" || !arm[6].IsStloc() ||
                !arm.Zip(arm.Skip(1)).Any(pair => pair.First.IsLdcI4() && pair.First.GetLdcI4Value() == -1 && pair.Second.IsStloc())) continue;
            var value = code[i + 1].GetLdcI4Value();
            if (rethrowKind is not null && rethrowKind != value) throw new NotSupportedException("异常重抛状态存在歧义");
            rethrowKind = value;
        }
        var count = inline?.Count ?? table.Keys.Max() + 1;
        var catches = host.Body.HasExceptionHandlers ? ExceptionLayout.Read(module, host, first, count) : [];
        var body = new CilBody { InitLocals = true };
        var shared = host.Body.Variables.Select(v => new Local(v.Type.RemovePinned())).ToList();
        foreach (var local in shared) body.Variables.Add(local);
        var exception = arguments.Skip(3).FirstOrDefault(i => i.IsLdloc() && i.GetLocal(host.Body.Variables).Type.FullName == "System.Exception")?.GetLocal(host.Body.Variables) ?? inline?.Exception;
        var result = host.ReturnType.ElementType == ElementType.Void ? null : new Local(host.ReturnType);
        if (result is not null) { body.Variables.Add(result); shared.Add(result); }
        var labels = (inline is not null ? Enumerable.Range(0, count) : table.Keys.AsEnumerable()).ToDictionary(i => i, _ => Instruction.Create(OpCodes.Nop));
        var exit = Instruction.Create(OpCodes.Nop);
        var entries = catches.Select(c => c.TryStart).Distinct().ToDictionary(s => s, _ => Instruction.Create(OpCodes.Nop));
        var edges = new List<(int Source, int? Destination, Instruction Instruction)>();
        var states = new SortedSet<int> { first };
        foreach (var handler in catches) states.Add(handler.Entry ?? handler.HandlerStart);
        var fragments = new Dictionary<int, CilBody>();
        var liveLayouts = new Dictionary<uint, NativeLiveness>();
        bool InHandler(int state, RecoveredCatch handler) => handler.Contains(state);
        while (states.Count > 0)
        {
            var stateNumber = states.Min; states.Remove(stateNumber);
            if (fragments.ContainsKey(stateNumber)) continue;
            var isInline = inline?.Map.GetValueOrDefault(stateNumber) > 0;
            var prototype = new MethodDefUser("fragment", host.MethodSig, host.ImplAttributes, host.Attributes);
            Instruction? inlineEntry = null;
            if (isInline) prototype.Body = CloneHost(host, prototype, inline!.Entry, out inlineEntry);
            else
            {
                if (!table.TryGetValue(stateNumber, out var targetRef) || targetRef.ResolveMethodDef() is not { HasBody: true } target) throw new InvalidDataException("控制流目标缺失");
                prototype.Body = Clone(target, host, prototype, arguments, shared);
            }
            SwitchRecovery.Run(prototype);
            var layoutKey = isInline ? 0U : table[stateNumber].ResolveMethodDef().MDToken.Raw;
            if (!liveLayouts.TryGetValue(layoutKey, out var live)) liveLayouts[layoutKey] = live = new NativeLiveness(prototype);
            prototype.DeclaringType = host.DeclaringType;
            var config = new FragmentConfiguration
            {
                Shared = shared,
                Entry = inlineEntry,
                Liveness = live,
                Complete = (fragment, state, value) =>
                {
                    if (value is not null)
                    {
                        if (result is null) fragment.Instructions.Add(Instruction.Create(OpCodes.Pop));
                        else fragment.Instructions.Add(Instruction.Create(OpCodes.Stloc, result));
                    }
                    else if (isInline && result is not null && inline!.Return is { } returnLocal)
                    {
                        fragment.Instructions.Add(Instruction.Create(OpCodes.Ldloc, shared[returnLocal.Index]));
                        fragment.Instructions.Add(Instruction.Create(OpCodes.Stloc, result));
                    }
                    if (state.Locals[controls[0].Index] is not Number next || state.Locals[controls[1].Index] is not Number kind)
                        throw new NotSupportedException("控制流后继未静态确定");
                    if (kind.Data == rethrowKind)
                    {
                        if (!catches.Any(c => c.Kind == ExceptionHandlerType.Catch && InHandler(stateNumber, c)))
                            throw new NotSupportedException("异常重抛不在 catch 内");
                        fragment.Instructions.Add(Instruction.Create(OpCodes.Rethrow));
                        return;
                    }
                    if (kind.Data != Initial(controls[1]) && catches.Any(c => c.Kind is ExceptionHandlerType.Finally or ExceptionHandlerType.Fault && InHandler(stateNumber, c)))
                    {
                        fragment.Instructions.Add(Instruction.Create(OpCodes.Endfinally));
                        return;
                    }
                    int? destination = kind.Data == terminal ? null : (int)next.Data;
                    if (destination is not null && catches.Count > 0 && kind.Data != Initial(controls[1]))
                    {
                        if (state.Locals[controls[2].Index] is not Number leave) throw new NotSupportedException("异常区离开目标未确定");
                        destination = (int)leave.Data;
                    }
                    if (destination is int d) { if (!labels.ContainsKey(d)) throw new InvalidDataException("控制流后继越界"); states.Add(d); }
                    var branch = Instruction.Create(OpCodes.Br, destination is int n ? labels[n] : exit);
                    fragment.Instructions.Add(branch); edges.Add((stateNumber, destination, branch));
                }
            };
            for (var i = 0; i < host.Body.Variables.Count; i++)
                if (!controls.Contains(host.Body.Variables[i]) && (!isInline || inline!.Physical.Contains(host.Body.Variables[i]) || arguments.Skip(3).Any(a => a.Operand == host.Body.Variables[i]))) config.Physical[i] = shared[i];
            config.Controls.UnionWith(controls.Select(l => l.Index));
            config.Initial[controls[0].Index] = new Number(stateNumber);
            config.Initial[controls[1].Index] = new Number(Initial(controls[1]));
            config.Initial[controls[2].Index] = new Number(0);
            try { fragments[stateNumber] = new Specializer(module, prototype, tables, config).Restore(); }
            catch (Exception failure) { throw new InvalidDataException($"分发方法 {host.MDToken}，块 {stateNumber}：{failure.Message}", failure); }
            finally { prototype.DeclaringType = null; }
        }
        ExceptionBodyLayout.Assemble(host, body, shared, result, exception, labels, fragments, catches, edges, first);
        return body;
    }

    private static CilBody CloneHost(MethodDef host, MethodDef prototype, Instruction entry, out Instruction clonedEntry)
    {
        var body = new CilBody { InitLocals = true };
        foreach (var local in host.Body.Variables) body.Variables.Add(new Local(local.Type.RemovePinned()));
        var map = new Dictionary<Instruction, Instruction>();
        foreach (var instruction in host.Body.Instructions)
        {
            object? operand = instruction.Operand;
            if (operand is Local local) operand = body.Variables[local.Index];
            else if (operand is Parameter parameter) operand = prototype.Parameters[parameter.Index];
            var clone = new Instruction(instruction.OpCode, operand) { Offset = instruction.Offset };
            map[instruction] = clone; body.Instructions.Add(clone);
        }
        foreach (var instruction in body.Instructions)
        {
            if (instruction.Operand is Instruction target) instruction.Operand = map[target];
            else if (instruction.Operand is IList<Instruction> targets) instruction.Operand = targets.Select(t => map[t]).ToArray();
        }
        clonedEntry = map[entry];
        return body;
    }

    private static CilBody Clone(MethodDef target, MethodDef host, MethodDef prototype, Instruction[] arguments, IList<Local> shared)
    {
        if (target.Body.HasExceptionHandlers) throw new NotSupportedException("分发块包含嵌套异常区");
        target.Body.SimplifyMacros(target.Parameters);
        var body = new CilBody { InitLocals = true };
        foreach (var local in shared) body.Variables.Add(new Local(local.Type));
        var locals = new Dictionary<Local, Local>();
        foreach (var local in target.Body.Variables) { var clone = new Local(local.Type.RemovePinned()); body.Variables.Add(clone); locals[local] = clone; }
        var map = new Dictionary<Instruction, Instruction>();
        foreach (var instruction in target.Body.Instructions)
        {
            Instruction clone;
            if (instruction.IsLdarg())
            {
                var parameter = instruction.GetParameter(target.Parameters);
                if (parameter.Index >= arguments.Length) throw new InvalidDataException($"分发参数越界：方法 {target.MDToken}，参数 {parameter.Index}，实参 {arguments.Length}");
                var argument = arguments[parameter.Index];
                if (argument.IsLdarg()) clone = Instruction.Create(OpCodes.Ldarg, prototype.Parameters[argument.GetParameter(host.Parameters).Index]);
                else if (argument.OpCode.Code == Code.Ldarga) clone = Instruction.Create(OpCodes.Ldarga, prototype.Parameters[((Parameter)argument.Operand).Index]);
                else if (argument.Operand is Local local) clone = new Instruction(argument.OpCode, body.Variables[local.Index]);
                else throw new NotSupportedException("分发参数表达式未识别");
            }
            else if (instruction.Operand is Local local) clone = new Instruction(instruction.OpCode, locals[local]);
            else clone = new Instruction(instruction.OpCode, instruction.Operand);
            clone.Offset = instruction.Offset;
            map[instruction] = clone; body.Instructions.Add(clone);
        }
        foreach (var instruction in body.Instructions)
        {
            if (instruction.Operand is Instruction branch) instruction.Operand = map[branch];
            else if (instruction.Operand is IList<Instruction> branches) instruction.Operand = branches.Select(i => map[i]).ToArray();
        }
        prototype.MethodSig = host.MethodSig.Clone();
        prototype.MethodSig.RetType = target.ReturnType;
        return body;
    }
}




