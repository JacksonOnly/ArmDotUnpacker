using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class BodyCleanup
{
    internal static void Run(MethodDef method)
    {
        if (!method.HasBody) return;
        var body = method.Body;
        body.SimplifyMacros(method.Parameters);
        if (body.HasExceptionHandlers)
        {
            for (var round = 0; round < 16; round++)
            {
                var before = Fingerprint(body);
                BlockCleanup.Run(method);
                RemoveUnreachable(body);
                RemoveDeadStores(body);
                SimplifyPairs(body, method);
                var anchors = body.Instructions.SelectMany(i => i.Operand is Instruction target ? [target] : i.Operand is IList<Instruction> targets ? targets : []).ToHashSet();
                foreach (var handler in body.ExceptionHandlers)
                    foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart })
                        if (boundary is not null) anchors.Add(boundary);
                var kept = body.Instructions.Where(i => i.OpCode.Code != Code.Nop || anchors.Contains(i)).ToArray();
                body.Instructions.Clear();
                foreach (var instruction in kept) body.Instructions.Add(instruction);
                if (Fingerprint(body) == before) break;
            }
            CompactLocals(body);
            return;
        }
        for (var round = 0; round < 16; round++)
        {
            var before = Fingerprint(body);
            ThreadBranches(body);
            RemoveUnreachable(body);
            RemoveNops(body);
            PropagateCopies(body, method);
            RemoveDeadStores(body);
            SimplifyPairs(body, method);
            if (Fingerprint(body) == before) break;
        }
        CompactLocals(body);
    }

    private static void CompactLocals(CilBody body)
    {
        var used = body.Instructions.Select(i => i.Operand).OfType<Local>().ToHashSet();
        var kept = body.Variables.Where(used.Contains).ToArray();
        body.Variables.Clear();
        foreach (var local in kept) body.Variables.Add(local);
        for (var i = 0; i < body.Variables.Count; i++) body.Variables[i].Name = "value" + i;
        body.OptimizeMacros();
        body.OptimizeBranches();
    }

    private static string Fingerprint(CilBody body) => string.Join("|", body.Instructions.Select(i => i.OpCode.Code + ":" + i.Operand));

    private static IEnumerable<Instruction> Successors(CilBody body, int index)
    {
        var instruction = body.Instructions[index];
        foreach (var handler in body.ExceptionHandlers)
        {
            var start = body.Instructions.IndexOf(handler.TryStart);
            var end = handler.TryEnd is null ? body.Instructions.Count : body.Instructions.IndexOf(handler.TryEnd);
            if (index >= start && index < end) yield return handler.HandlerStart;
        }
        if (instruction.Operand is Instruction target) yield return target;
        if (instruction.Operand is IList<Instruction> targets)
            foreach (var item in targets) yield return item;
        if (instruction.OpCode.FlowControl is not FlowControl.Return and not FlowControl.Throw and not FlowControl.Branch && index + 1 < body.Instructions.Count)
            yield return body.Instructions[index + 1];
    }

    private static void ThreadBranches(CilBody body)
    {
        var code = body.Instructions;
        var indices = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        Instruction Resolve(Instruction start)
        {
            var seen = new HashSet<Instruction>();
            while (seen.Add(start))
            {
                if (start.OpCode.Code is Code.Br or Code.Br_S && start.Operand is Instruction target) start = target;
                else if (start.OpCode.Code == Code.Nop && indices[start] + 1 < code.Count) start = code[indices[start] + 1];
                else break;
            }
            return start;
        }
        foreach (var instruction in code)
        {
            if (instruction.Operand is Instruction target) instruction.Operand = Resolve(target);
            else if (instruction.Operand is IList<Instruction> targets)
                instruction.Operand = targets.Select(Resolve).ToArray();
        }
        for (var i = 0; i + 1 < code.Count; i++)
            if (code[i].OpCode.Code is Code.Br or Code.Br_S && ReferenceEquals(code[i].Operand, Resolve(code[i + 1]))) Nop(code[i]);
    }

    private static void RemoveUnreachable(CilBody body)
    {
        if (body.Instructions.Count == 0) return;
        var code = body.Instructions;
        var positions = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var handlers = body.ExceptionHandlers.Select(h => (Start: positions[h.TryStart], End: h.TryEnd is null ? code.Count : positions[h.TryEnd], Entry: h.FilterStart ?? h.HandlerStart)).ToArray();
        var boundaries = body.ExceptionHandlers.SelectMany(h => new[] { h.TryStart, h.TryEnd, h.HandlerStart, h.HandlerEnd, h.FilterStart }).OfType<Instruction>().ToHashSet();
        var leaves = code.Where(i => i.OpCode.Code is Code.Leave or Code.Leave_S).Select(i => (Instruction)i.Operand).Distinct().ToArray();
        var seen = new HashSet<Instruction>();
        var queue = new Queue<Instruction>();
        queue.Enqueue(code[0]);
        foreach (var handler in body.ExceptionHandlers)
        {
            queue.Enqueue(handler.HandlerStart);
            if (handler.FilterStart is not null) queue.Enqueue(handler.FilterStart);
        }
        while (queue.TryDequeue(out var instruction))
        {
            if (!seen.Add(instruction)) continue;
            var index = positions[instruction];
            if (instruction.Operand is Instruction target) queue.Enqueue(target);
            if (instruction.Operand is IList<Instruction> targets) foreach (var branch in targets) queue.Enqueue(branch);
            if (instruction.OpCode.Code == Code.Endfinally) foreach (var leave in leaves) queue.Enqueue(leave);
            if (instruction.OpCode.FlowControl is not FlowControl.Return and not FlowControl.Throw and not FlowControl.Branch && index + 1 < code.Count) queue.Enqueue(code[index + 1]);
            foreach (var handler in handlers) if (index >= handler.Start && index < handler.End) queue.Enqueue(handler.Entry);
        }
        foreach (var instruction in code.Where(i => !seen.Contains(i)).ToArray())
            if (boundaries.Contains(instruction)) Nop(instruction); else code.Remove(instruction);
    }

    private static void RemoveNops(CilBody body)
    {
        var code = body.Instructions;
        var remap = new Dictionary<Instruction, Instruction>();
        for (var i = code.Count - 2; i >= 0; i--)
            if (code[i].OpCode.Code == Code.Nop) remap[code[i]] = remap.GetValueOrDefault(code[i + 1], code[i + 1]);
        foreach (var instruction in code)
        {
            if (instruction.Operand is Instruction target && remap.TryGetValue(target, out var replacement)) instruction.Operand = replacement;
            else if (instruction.Operand is IList<Instruction> targets)
                instruction.Operand = targets.Select(t => remap.GetValueOrDefault(t, t)).ToArray();
        }
        foreach (var instruction in remap.Keys) code.Remove(instruction);
    }

    private sealed record Atom(OpCode Code, object? Operand);

    private static void PropagateCopies(CilBody body, MethodDef method)
    {
        var code = body.Instructions;
        if (code.Count == 0) return;
        var indices = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var predecessors = Enumerable.Range(0, code.Count).Select(_ => new List<int>()).ToArray();
        for (var i = 0; i < code.Count; i++)
            foreach (var next in Successors(body, i)) predecessors[indices[next]].Add(i);
        var addressed = code.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S).Select(i => (Local)i.Operand).ToHashSet();
        var inputs = new Dictionary<Local, Atom>?[code.Count];
        var outputs = new Dictionary<Local, Atom>?[code.Count];
        var converged = false;
        for (var round = 0; round < 40; round++)
        {
            var changed = false;
            for (var i = 0; i < code.Count; i++)
            {
                var incoming = predecessors[i].Where(p => outputs[p] is not null).Select(p => outputs[p]!).ToArray();
                var input = incoming.Length == 0 ? new Dictionary<Local, Atom>() : new(incoming[0]);
                if (i == 0) input.Clear();
                foreach (var key in input.Keys.ToArray())
                    if (incoming.Any(d => !d.TryGetValue(key, out var atom) || atom != input[key])) input.Remove(key);
                inputs[i] = input;
                var next = new Dictionary<Local, Atom>(input);
                if (code[i].IsStloc())
                {
                    var local = code[i].GetLocal(body.Variables);
                    foreach (var key in next.Keys.Where(k => k == local || next[k].Operand == local).ToArray()) next.Remove(key);
                    if (!addressed.Contains(local) && i > 0 && predecessors[i].SequenceEqual([i - 1]))
                    {
                        var atom = AsAtom(code[i - 1], body, method);
                        if (atom is { Code.Code: Code.Ldloc, Operand: Local source } && inputs[i - 1]!.TryGetValue(source, out var alias)) atom = alias;
                        if (atom is not null && atom.Operand != local && (atom.Operand is not Local from || !addressed.Contains(from)) && Compatible(local.Type, atom, body, method)) next[local] = atom;
                    }
                }
                if (code[i].OpCode.FlowControl == FlowControl.Call)
                    foreach (var key in next.Keys.Where(k => addressed.Contains(k) || next[k].Operand is Local l && addressed.Contains(l)).ToArray()) next.Remove(key);
                if (outputs[i] is null || outputs[i]!.Count != next.Count || next.Any(p => !outputs[i]!.TryGetValue(p.Key, out var atom) || atom != p.Value))
                { outputs[i] = next; changed = true; }
            }
            if (!changed) { converged = true; break; }
        }
        if (!converged) return;
        for (var i = 0; i < code.Count; i++)
            if (code[i].IsLdloc() && inputs[i]!.TryGetValue(code[i].GetLocal(body.Variables), out var atom))
            { code[i].OpCode = atom.Code; code[i].Operand = atom.Operand; }
    }

    private static bool Compatible(TypeSig target, Atom atom, CilBody body, MethodDef method)
    {
        var source = atom.Operand switch
        {
            Local local => local.Type,
            Parameter parameter => parameter.Type,
            _ => atom.Code.Code switch
            {
                Code.Ldstr => method.Module.CorLibTypes.String,
                Code.Ldc_I4 => method.Module.CorLibTypes.Int32,
                Code.Ldc_I8 => method.Module.CorLibTypes.Int64,
                _ => method.Module.CorLibTypes.Object
            }
        };
        if (target.FullName == source.FullName) return true;
        if (!target.IsValueType && !source.IsValueType && source is not ByRefSig and not PtrSig && target.ElementType == ElementType.Object) return true;
        return false;
    }

    private static Atom? AsAtom(Instruction instruction, CilBody body, MethodDef method)
    {
        if (instruction.IsLdloc()) return new Atom(OpCodes.Ldloc, instruction.GetLocal(body.Variables));
        if (instruction.IsLdarg()) return new Atom(OpCodes.Ldarg, instruction.GetParameter(method.Parameters));
        if (instruction.IsLdcI4()) return new Atom(OpCodes.Ldc_I4, instruction.GetLdcI4Value());
        if (instruction.OpCode.Code is Code.Ldstr or Code.Ldnull or Code.Ldc_I8) return new Atom(instruction.OpCode, instruction.Operand);
        return null;
    }

    private sealed class LiveBlock
    {
        internal int Start;
        internal int End;
        internal HashSet<int> Next = [];
        internal HashSet<int> Exceptional = [];
        internal HashSet<int> Previous = [];
        internal required ulong[] Use;
        internal required ulong[] Kill;
        internal required ulong[] Input;
        internal required ulong[] Output;
    }

    private static void RemoveDeadStores(CilBody body)
    {
        var code = body.Instructions;
        var positions = code.Select((instruction, index) => (instruction, index)).ToDictionary(p => p.instruction, p => p.index);
        var starts = new SortedSet<int> { 0, code.Count };
        for (var i = 0; i < code.Count; i++)
        {
            if (code[i].Operand is Instruction target) starts.Add(positions[target]);
            if (code[i].Operand is IList<Instruction> targets) foreach (var branch in targets) starts.Add(positions[branch]);
            if (code[i].OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw) starts.Add(i + 1);
        }
        foreach (var handler in body.ExceptionHandlers)
            foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart })
                if (boundary is not null) starts.Add(positions[boundary]);
        var boundaries = starts.ToArray();
        var words = (body.Variables.Count + 63) / 64;
        var blocks = Enumerable.Range(0, boundaries.Length - 1).Select(i => new LiveBlock { Start = boundaries[i], End = boundaries[i + 1], Use = new ulong[words], Kill = new ulong[words], Input = new ulong[words], Output = new ulong[words] }).ToArray();
        var owner = new int[code.Count];
        for (var b = 0; b < blocks.Length; b++)
            for (var i = blocks[b].Start; i < blocks[b].End; i++) owner[i] = b;
        static bool Has(ulong[] bits, int index) => (bits[index / 64] & (1UL << (index % 64))) != 0;
        static void Add(ulong[] bits, int index) => bits[index / 64] |= 1UL << (index % 64);
        static void Clear(ulong[] bits, int index) => bits[index / 64] &= ~(1UL << (index % 64));
        var leaves = code.Where(i => i.OpCode.Code is Code.Leave or Code.Leave_S).Select(i => owner[positions[(Instruction)i.Operand]]).Distinct().ToArray();
        var addressed = code.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S).Select(i => (Local)i.Operand).ToHashSet();
        foreach (var block in blocks)
        {
            for (var i = block.Start; i < block.End; i++)
            {
                var instruction = code[i];
                if (instruction.IsLdloc() || instruction.OpCode.Code is Code.Ldloca or Code.Ldloca_S)
                {
                    var index = instruction.GetLocal(body.Variables).Index;
                    if (!Has(block.Kill, index)) Add(block.Use, index);
                }
                if (instruction.IsStloc()) Add(block.Kill, instruction.GetLocal(body.Variables).Index);
            }
            var last = code[block.End - 1];
            if (last.Operand is Instruction target) block.Next.Add(owner[positions[target]]);
            if (last.Operand is IList<Instruction> targets) foreach (var branch in targets) block.Next.Add(owner[positions[branch]]);
            if (last.OpCode.Code == Code.Endfinally) block.Next.UnionWith(leaves);
            if (last.OpCode.FlowControl is not FlowControl.Return and not FlowControl.Throw and not FlowControl.Branch && block.End < code.Count) block.Next.Add(owner[block.End]);
            foreach (var handler in body.ExceptionHandlers)
                if (block.Start >= positions[handler.TryStart] && block.Start < (handler.TryEnd is null ? code.Count : positions[handler.TryEnd])) block.Exceptional.Add(owner[positions[handler.FilterStart ?? handler.HandlerStart]]);
        }
        for (var b = 0; b < blocks.Length; b++)
            foreach (var target in blocks[b].Next.Concat(blocks[b].Exceptional)) blocks[target].Previous.Add(b);
        var pending = new Queue<int>(Enumerable.Range(0, blocks.Length).Reverse());
        var queued = Enumerable.Repeat(true, blocks.Length).ToArray();
        while (pending.TryDequeue(out var b))
        {
            queued[b] = false;
            var block = blocks[b];
            var input = new ulong[words];
            for (var word = 0; word < words; word++)
            {
                ulong normal = 0, exceptional = 0;
                foreach (var next in block.Next) normal |= blocks[next].Input[word];
                foreach (var next in block.Exceptional) exceptional |= blocks[next].Input[word];
                block.Output[word] = normal | exceptional;
                input[word] = block.Use[word] | (normal & ~block.Kill[word]) | exceptional;
            }
            if (block.Input.AsSpan().SequenceEqual(input)) continue;
            block.Input = input;
            foreach (var previous in block.Previous) if (!queued[previous]) { queued[previous] = true; pending.Enqueue(previous); }
        }
        foreach (var block in blocks)
        {
            var live = (ulong[])block.Output.Clone();
            var exceptional = new ulong[words];
            foreach (var next in block.Exceptional)
                for (var word = 0; word < words; word++) exceptional[word] |= blocks[next].Input[word];
            for (var i = block.End - 1; i >= block.Start; i--)
            {
                if (code[i].IsStloc())
                {
                    var local = code[i].GetLocal(body.Variables);
                    if (!addressed.Contains(local) && !Has(live, local.Index)) { code[i].OpCode = OpCodes.Pop; code[i].Operand = null; }
                    Clear(live, local.Index);
                }
                if (code[i].IsLdloc() || code[i].OpCode.Code is Code.Ldloca or Code.Ldloca_S) Add(live, code[i].GetLocal(body.Variables).Index);
                for (var word = 0; word < words; word++) live[word] |= exceptional[word];
            }
        }
    }

    private static void SimplifyPairs(CilBody body, MethodDef method)
    {
        var code = body.Instructions;
        var targets = code.SelectMany(i => i.Operand is Instruction target ? [target] : i.Operand is IList<Instruction> list ? list : []).ToHashSet();
        foreach (var handler in body.ExceptionHandlers)
            foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart })
                if (boundary is not null) targets.Add(boundary);
        var reads = code.Where(i => i.IsLdloc()).GroupBy(i => i.GetLocal(body.Variables)).ToDictionary(g => g.Key, g => g.Count());
        var addressed = code.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S).Select(i => (Local)i.Operand).ToHashSet();
        for (var i = 0; i + 1 < code.Count; i++)
        {
            var first = code[i]; var next = code[i + 1];
            if (targets.Contains(next)) continue;
            if (first.IsStloc() && next.IsLdloc() && first.Operand == next.Operand &&
                reads.GetValueOrDefault((Local)first.Operand) == 1 && !addressed.Contains((Local)first.Operand))
            { Nop(first); Nop(next); continue; }
            if (next.OpCode.Code == Code.Pop && AsAtom(first, body, method) is not null) { Nop(first); Nop(next); continue; }
            if (next.OpCode.Code == Code.Pop && first.OpCode.Code is Code.Box or Code.Conv_I or Code.Conv_U or Code.Conv_I1 or Code.Conv_U1 or Code.Conv_I2 or Code.Conv_U2 or Code.Conv_I4 or Code.Conv_U4 or Code.Conv_I8 or Code.Conv_U8 or Code.Neg or Code.Not)
            { Nop(first); continue; }
            if (next.OpCode.Code == Code.Pop && first.OpCode.Code is Code.Add or Code.Sub or Code.Mul or Code.Xor or Code.And or Code.Or or Code.Shl or Code.Shr or Code.Shr_Un or Code.Ceq or Code.Clt or Code.Clt_Un or Code.Cgt or Code.Cgt_Un)
            { first.OpCode = OpCodes.Pop; first.Operand = null; continue; }
            if (next.OpCode.Code == Code.Pop && first.OpCode.Code == Code.Ldsfld && first.Operand is IField field && field.ResolveFieldDef()?.DeclaringType.IsGlobalModuleType == true)
            { Nop(first); Nop(next); continue; }
            if (next.OpCode.Code == Code.Castclass && next.Operand is ITypeDefOrRef type)
            {
                var source = first.IsLdloc() ? first.GetLocal(body.Variables).Type.FullName : first.IsLdarg() ? first.GetParameter(method.Parameters).Type.FullName : first.OpCode.Code == Code.Ldstr ? "System.String" : null;
                if (source == type.FullName || first.OpCode.Code == Code.Ldnull) Nop(next);
            }
            if (first.OpCode.Code == Code.Box && next.OpCode.Code == Code.Unbox_Any && first.Operand is ITypeDefOrRef boxed && next.Operand is ITypeDefOrRef unboxed && boxed.FullName == unboxed.FullName)
            { Nop(first); Nop(next); }
        }
    }

    private static void Nop(Instruction instruction) { instruction.OpCode = OpCodes.Nop; instruction.Operand = null; }
}



