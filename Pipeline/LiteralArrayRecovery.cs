using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class LiteralArrayRecovery
{
    private sealed class Characters(int length, IEnumerable<Instruction> start)
    {
        internal char[] Data = new char[length];
        internal HashSet<int> Assigned = [];
        internal HashSet<Instruction> Operations = [.. start];
        internal HashSet<Local> Aliases = [];
        internal Instruction? Constructor;
    }

    private sealed record Integer(int Value, Instruction Source);

    internal static int Run(MethodDef method)
    {
        if (!method.HasBody) return 0;
        var body = method.Body;
        body.SimplifyMacros(method.Parameters);
        var code = body.Instructions;
        var stack = new List<object?>();
        var locals = new Dictionary<Local, object?>();
        var candidates = new List<Characters>();
        object? Pop()
        {
            if (stack.Count == 0) return null;
            var value = stack[^1]; stack.RemoveAt(stack.Count - 1); return value;
        }
        foreach (var instruction in code)
        {
            if (instruction.IsLdcI4()) { stack.Add(new Integer(instruction.GetLdcI4Value(), instruction)); continue; }
            if (instruction.IsLdloc())
            {
                var value = locals.GetValueOrDefault(instruction.GetLocal(body.Variables));
                if (value is Characters chars) chars.Operations.Add(instruction);
                stack.Add(value); continue;
            }
            if (instruction.IsStloc())
            {
                var value = Pop(); var local = instruction.GetLocal(body.Variables);
                locals[local] = value;
                if (value is Characters chars) { chars.Aliases.Add(local); chars.Operations.Add(instruction); }
                continue;
            }
            switch (instruction.OpCode.Code)
            {
                case Code.Nop: break;
                case Code.Dup:
                    stack.Add(stack.LastOrDefault());
                    if (stack.LastOrDefault() is Characters duplicated) duplicated.Operations.Add(instruction);
                    break;
                case Code.Newarr:
                    {
                        var length = Pop();
                        stack.Add(length is Integer n && n.Value is >= 0 and <= 1048576 && ((ITypeDefOrRef)instruction.Operand).FullName == "System.Char" ? new Characters(n.Value, [n.Source, instruction]) : null);
                        break;
                    }
                case Code.Castclass:
                    {
                        var value = Pop();
                        if (value is Characters chars && ((ITypeDefOrRef)instruction.Operand).FullName is "System.Char[]" or "System.Object")
                        { chars.Operations.Add(instruction); stack.Add(value); }
                        else stack.Add(null);
                        break;
                    }
                case Code.Stelem_I2:
                    {
                        var value = Pop(); var index = Pop(); var array = Pop();
                        if (array is Characters chars && value is Integer v && index is Integer n && n.Value >= 0 && n.Value < chars.Data.Length)
                        {
                            chars.Data[n.Value] = (char)v.Value; chars.Assigned.Add(n.Value);
                            chars.Operations.UnionWith([v.Source, n.Source, instruction]);
                        }
                        break;
                    }
                case Code.Newobj:
                    {
                        var target = (IMethod)instruction.Operand;
                        var arguments = new object?[target.MethodSig.Params.Count];
                        for (var i = arguments.Length - 1; i >= 0; i--) arguments[i] = Pop();
                        if (target.DeclaringType.FullName == "System.String" && arguments is [Characters chars] && chars.Assigned.Count == chars.Data.Length)
                        { chars.Constructor = instruction; candidates.Add(chars); }
                        stack.Add(null); break;
                    }
                default:
                    if (instruction.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw)
                    { stack.Clear(); locals.Clear(); break; }
                    instruction.CalculateStackUsage(out var pushes, out var pops);
                    if (pops < 0) stack.Clear();
                    else for (var i = 0; i < pops; i++) Pop();
                    for (var i = 0; i < pushes; i++) stack.Add(null);
                    break;
            }
        }
        var operations = candidates.SelectMany(c => c.Operations).ToHashSet();
        var indices = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var targets = code.SelectMany(i => i.Operand is Instruction target ? [target] : i.Operand is IList<Instruction> list ? list : []).ToHashSet();
        var count = 0;
        foreach (var chars in candidates)
        {
            if (chars.Constructor is null) continue;
            if (code.Any(i => i.Operand is Local local && chars.Aliases.Contains(local) && (i.IsLdloc() || i.OpCode.Code == Code.Ldloca) && !operations.Contains(i))) continue;
            var first = chars.Operations.Min(i => indices[i]);
            var last = indices[chars.Constructor];
            if (targets.Any(t => indices[t] > first && indices[t] <= last)) continue;
            if (code.Skip(first).Take(last - first).Any(i => i.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch)) continue;
            foreach (var instruction in chars.Operations) { instruction.OpCode = OpCodes.Nop; instruction.Operand = null; }
            chars.Constructor.OpCode = OpCodes.Ldstr; chars.Constructor.Operand = new string(chars.Data);
            count++;
        }
        return count;
    }
}
