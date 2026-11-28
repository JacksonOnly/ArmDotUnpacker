using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class BlockCleanup
{
    private sealed record Atom(OpCode Code, object? Operand);

    internal static void Run(MethodDef method)
    {
        var body = method.Body;
        var code = body.Instructions;
        var positions = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        if (body.ExceptionHandlers.Count <= 21)
        {
            var masks = new ulong[code.Count];
            for (var h = 0; h < body.ExceptionHandlers.Count; h++)
            {
                var handler = body.ExceptionHandlers[h];
                for (var n = positions[handler.TryStart]; n < (handler.TryEnd is null ? code.Count : positions[handler.TryEnd]); n++) masks[n] |= 1UL << (h * 3);
                for (var n = positions[handler.HandlerStart]; n < (handler.HandlerEnd is null ? code.Count : positions[handler.HandlerEnd]); n++) masks[n] |= 2UL << (h * 3);
                if (handler.FilterStart is not null) for (var n = positions[handler.FilterStart]; n < positions[handler.HandlerStart]; n++) masks[n] |= 4UL << (h * 3);
            }
            Instruction Resolve(Instruction instruction)
            {
                var seen = new HashSet<Instruction>();
                while (seen.Add(instruction))
                {
                    var index = positions[instruction];
                    var next = instruction.OpCode.Code is Code.Br or Code.Br_S ? (Instruction)instruction.Operand : instruction.OpCode.Code == Code.Nop && index + 1 < code.Count ? code[index + 1] : null;
                    if (next is null || masks[index] != masks[positions[next]]) break;
                    instruction = next;
                }
                return instruction;
            }
            foreach (var instruction in code)
                if (instruction.Operand is Instruction target) instruction.Operand = Resolve(target);
                else if (instruction.Operand is IList<Instruction> targets) instruction.Operand = targets.Select(Resolve).ToArray();
            for (var n = 0; n + 1 < code.Count; n++)
                if (code[n].OpCode.Code is Code.Br or Code.Br_S && code[n].Operand == Resolve(code[n + 1])) Nop(code[n]);
        }
        var starts = new SortedSet<int> { 0, code.Count };
        foreach (var handler in body.ExceptionHandlers)
            foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart }) if (boundary is not null) starts.Add(positions[boundary]);
        for (var n = 0; n < code.Count; n++)
        {
            if (code[n].Operand is Instruction target) starts.Add(positions[target]);
            if (code[n].Operand is IList<Instruction> targets) foreach (var branch in targets) starts.Add(positions[branch]);
            if (code[n].OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw) starts.Add(n + 1);
        }
        var addressed = code.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S).Select(i => (Local)i.Operand).ToHashSet();
        var ranges = starts.ToArray();
        for (var b = 0; b + 1 < ranges.Length; b++)
        {
            var aliases = new Dictionary<Local, Atom>();
            for (var n = ranges[b]; n < ranges[b + 1]; n++)
            {
                var instruction = code[n];
                if (instruction.IsLdloc() && aliases.TryGetValue(instruction.GetLocal(body.Variables), out var alias)) { instruction.OpCode = alias.Code; instruction.Operand = alias.Operand; }
                if (!instruction.IsStloc()) continue;
                var local = instruction.GetLocal(body.Variables);
                foreach (var key in aliases.Keys.Where(k => k == local || aliases[k].Operand == local).ToArray()) aliases.Remove(key);
                if (addressed.Contains(local) || n == ranges[b]) continue;
                var previous = code[n - 1];
                Atom? atom = previous.IsLdloc() ? new Atom(OpCodes.Ldloc, previous.GetLocal(body.Variables)) : previous.IsLdarg() ? new Atom(OpCodes.Ldarg, previous.GetParameter(method.Parameters)) : previous.IsLdcI4() ? new Atom(OpCodes.Ldc_I4, previous.GetLdcI4Value()) : previous.OpCode.Code is Code.Ldnull or Code.Ldstr or Code.Ldc_I8 ? new Atom(previous.OpCode, previous.Operand) : null;
                if (atom is null || atom.Operand is Local from && addressed.Contains(from)) continue;
                var source = atom.Operand is Local l ? l.Type : atom.Operand is Parameter p ? p.Type : atom.Code.Code == Code.Ldc_I4 ? method.Module.CorLibTypes.Int32 : atom.Code.Code == Code.Ldc_I8 ? method.Module.CorLibTypes.Int64 : atom.Code.Code == Code.Ldstr ? method.Module.CorLibTypes.String : method.Module.CorLibTypes.Object;
                if (source.FullName == local.Type.FullName || atom.Code.Code == Code.Ldnull && !local.Type.IsValueType || local.Type.ElementType == ElementType.Object && !source.IsValueType && source is not ByRefSig and not PtrSig) aliases[local] = atom;
            }
        }
        for (var n = 0; n + 1 < code.Count; n++)
        {
            if (starts.Contains(n + 1)) continue;
            if (code[n + 1].OpCode.Code == Code.Pop && code[n].OpCode.Code == Code.Ldtoken) { Nop(code[n]); Nop(code[n + 1]); }
            if (n + 2 < code.Count && !starts.Contains(n + 2) && code[n].IsLdcI4() && code[n].GetLdcI4Value() is >= 0 and <= 4096 && code[n + 1].OpCode.Code == Code.Newarr && code[n + 2].OpCode.Code == Code.Pop) { Nop(code[n]); Nop(code[n + 1]); Nop(code[n + 2]); }
        }
        InlineExpressions(method, ranges, addressed);
    }

    private static void InlineExpressions(MethodDef method, int[] ranges, HashSet<Local> addressed)
    {
        var code = method.Body.Instructions;
        var loads = code.Select((instruction, index) => (instruction, index)).Where(p => p.instruction.IsLdloc()).GroupBy(p => p.instruction.GetLocal(method.Body.Variables)).ToDictionary(g => g.Key, g => g.Select(p => p.index).ToArray());
        var stores = code.Where(i => i.IsStloc()).GroupBy(i => i.GetLocal(method.Body.Variables)).ToDictionary(g => g.Key, g => g.Count());
        var replacements = new Dictionary<Instruction, Instruction[]>();
        var removed = new HashSet<Instruction>();
        for (var b = 0; b + 1 < ranges.Length; b++)
            for (var n = ranges[b]; n < ranges[b + 1]; n++)
            {
                if (!code[n].IsStloc()) continue;
                var local = code[n].GetLocal(method.Body.Variables);
                if (addressed.Contains(local) || stores[local] != 1 || !loads.TryGetValue(local, out var uses) || uses.Length != 1) continue;
                var use = uses[0];
                if (use <= n || use >= ranges[b + 1] || use - n > 256 || removed.Contains(code[use]) || replacements.ContainsKey(code[use])) continue;
                var required = 1;
                var start = n - 1;
                for (; start >= ranges[b] && n - start <= 64; start--)
                {
                    var instruction = code[start];
                    if (!Pure(instruction) || removed.Contains(instruction) || replacements.ContainsKey(instruction)) break;
                    instruction.CalculateStackUsage(out var pushes, out var pops);
                    if (pops < 0 || pushes > required) break;
                    required += pops - pushes;
                    if (required == 0) break;
                }
                if (required != 0 || start < ranges[b]) continue;
                var expression = code.Skip(start).Take(n - start).ToArray();
                var readLocals = expression.Where(i => i.IsLdloc()).Select(i => i.GetLocal(method.Body.Variables)).ToHashSet();
                var between = code.Skip(n + 1).Take(use - n - 1).ToArray();
                if (between.Any(i => i.IsStloc() && readLocals.Contains(i.GetLocal(method.Body.Variables)) || i.OpCode.Code is Code.Starg or Code.Starg_S)) continue;
                if (readLocals.Overlaps(addressed) && between.Any(i => i.OpCode.FlowControl == FlowControl.Call || i.OpCode.Code is Code.Stobj or Code.Initobj or Code.Stind_I or Code.Stind_I1 or Code.Stind_I2 or Code.Stind_I4 or Code.Stind_I8 or Code.Stind_Ref or Code.Stind_R4 or Code.Stind_R8)) continue;
                if (expression.Any(i => i.IsLdloc() && i.GetLocal(method.Body.Variables).Type is PtrSig or ByRefSig)) continue;
                replacements[code[use]] = expression.Select(i => new Instruction(i.OpCode, i.Operand)).ToArray();
                foreach (var instruction in expression) removed.Add(instruction);
                removed.Add(code[n]);
            }
        if (replacements.Count == 0) return;
        foreach (var instruction in removed) Nop(instruction);
        var rewritten = code.SelectMany(i => replacements.TryGetValue(i, out var expression) ? expression : new[] { i }).ToArray();
        code.Clear(); foreach (var instruction in rewritten) code.Add(instruction);
    }

    private static bool Pure(Instruction instruction) => instruction.IsLdcI4() || instruction.IsLdloc() || instruction.IsLdarg() || instruction.OpCode.Code is
        Code.Nop or Code.Ldc_I8 or Code.Ldc_R4 or Code.Ldc_R8 or Code.Ldstr or Code.Ldnull or Code.Add or Code.Sub or Code.Mul or Code.And or Code.Or or Code.Xor or Code.Not or Code.Neg or
        Code.Shl or Code.Shr or Code.Shr_Un or Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un or Code.Conv_I1 or Code.Conv_U1 or Code.Conv_I2 or Code.Conv_U2 or Code.Conv_I4 or Code.Conv_U4 or Code.Conv_I8 or Code.Conv_U8 or Code.Conv_R4 or Code.Conv_R8;

    private static void Nop(Instruction instruction) { instruction.OpCode = OpCodes.Nop; instruction.Operand = null; }
}
