using System.Text;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class RepeatedBlockRecovery
{
    private sealed record Candidate(MethodDef Method, Instruction[] Code, Local[] Locals, Parameter[] Arguments, HashSet<Local> Internal, string Key);

    internal static int Run(ModuleDefMD module, HashSet<MethodDef> restored)
    {
        var count = 0;
        foreach (var method in restored.Where(m => m.DeclaringType?.Module == module && m.HasBody && m.IsStatic && m.Body.Instructions.Count > 20000 && !m.HasGenericParameters && !m.DeclaringType.HasGenericParameters).ToArray())
        {
            method.Body.SimplifyMacros(method.Parameters);
            var candidates = Find(method).Concat(FindRegions(method)).ToArray();
            var replacements = new Dictionary<Instruction, Instruction[]>();
            var removed = new HashSet<Instruction>();
            foreach (var group in candidates.GroupBy(c => c.Key).Where(g => g.Count() > 1 && g.First().Code.Length * g.Count() >= 128).OrderByDescending(g => g.First().Code.Length * (g.Count() - 1)))
            {
                var selected = new List<Candidate>();
                var claimed = new HashSet<Instruction>();
                foreach (var candidate in group)
                    if (!candidate.Code.Any(i => removed.Contains(i) || replacements.ContainsKey(i) || claimed.Contains(i)))
                    { selected.Add(candidate); claimed.UnionWith(candidate.Code); }
                if (selected.Count < 2 || count >= 128) continue;
                var internalIndices = Enumerable.Range(0, selected[0].Locals.Length).Where(n => selected.All(c => c.Internal.Contains(c.Locals[n]))).ToHashSet();
                selected = selected.Select(c => c with { Internal = c.Locals.Where((_, n) => internalIndices.Contains(n)).ToHashSet() }).ToList();
                if (selected.Any(c => c.Locals.Count(l => !c.Internal.Contains(l)) + c.Arguments.Length > 64 || c.Locals.Any(l => !c.Internal.Contains(l) && l.Type.RemovePinned() is ByRefSig && c.Code.Where(i => i.Operand == l).Any(i => !i.IsLdloc())))) continue;
                var template = selected[0];
                if (template.Code.Length <= (template.Locals.Length - template.Internal.Count + template.Arguments.Length) * 2 + 4) continue;
                var helper = Create(module, template, ++count);
                method.DeclaringType.Methods.Add(helper);
                foreach (var candidate in selected)
                {
                    var call = new List<Instruction>();
                    foreach (var local in candidate.Locals.Where(l => !candidate.Internal.Contains(l)))
                        call.Add(Instruction.Create(local.Type.RemovePinned() is ByRefSig ? OpCodes.Ldloc : OpCodes.Ldloca, local));
                    foreach (var argument in candidate.Arguments) call.Add(Instruction.Create(OpCodes.Ldarg, argument));
                    call.Add(Instruction.Create(OpCodes.Call, helper));
                    var anchor = candidate.Code[0]; anchor.OpCode = OpCodes.Nop; anchor.Operand = null;
                    replacements[anchor] = call.ToArray();
                    foreach (var instruction in candidate.Code.Skip(1)) removed.Add(instruction);
                }
                BodyCleanup.Run(helper);
            }
            if (replacements.Count == 0) continue;
            var original = method.Body.Instructions.ToArray(); method.Body.Instructions.Clear();
            foreach (var instruction in original)
            {
                if (removed.Contains(instruction)) continue;
                method.Body.Instructions.Add(instruction);
                if (replacements.TryGetValue(instruction, out var replacement)) foreach (var next in replacement) method.Body.Instructions.Add(next);
            }
            BodyCleanup.Run(method);
        }
        return count;
    }

    private static List<Candidate> Find(MethodDef method)
    {
        var body = method.Body; var code = body.Instructions;
        var positions = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var starts = new SortedSet<int> { 0, code.Count };
        var handlers = body.ExceptionHandlers.Select(h => h.HandlerStart).ToHashSet();
        foreach (var h in body.ExceptionHandlers)
            foreach (var boundary in new[] { h.TryStart, h.TryEnd, h.HandlerStart, h.HandlerEnd, h.FilterStart }) if (boundary is not null) starts.Add(positions[boundary]);
        for (var n = 0; n < code.Count; n++)
        {
            if (code[n].Operand is Instruction branch) starts.Add(positions[branch]);
            if (code[n].Operand is IList<Instruction> branches) foreach (var target in branches) starts.Add(positions[target]);
            if (code[n].OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw) starts.Add(n + 1);
        }
        var references = code.Select(i => i.Operand).OfType<Local>().GroupBy(l => l).ToDictionary(g => g.Key, g => g.Count());
        static ulong Hash(string text)
        {
            var hash = 14695981039346656037UL;
            foreach (var character in text) hash = unchecked((hash ^ character) * 1099511628211UL);
            return hash;
        }
        var hashes = code.Select(i => Hash(((int)i.OpCode.Code).ToString() + ":" + (i.Operand is Local local ? "L:" + local.Type.RemovePinned().FullName : i.Operand is Parameter parameter ? "A:" + parameter.Type.FullName : i.Operand?.ToString()))).ToArray();
        var prefix = new ulong[code.Count + 1]; var powers = new ulong[code.Count + 1]; powers[0] = 1;
        for (var n = 0; n < code.Count; n++) { prefix[n + 1] = unchecked(prefix[n] * 1099511628211UL + hashes[n]); powers[n + 1] = unchecked(powers[n] * 1099511628211UL); }
        var windows = new Dictionary<(int Length, ulong Hash), List<(int Start, int End)>>();
        var ranges = starts.ToArray();
        for (var b = 0; b + 1 < ranges.Length; b++)
        {
            if (handlers.Contains(code[ranges[b]])) continue;
            var boundaries = new List<int> { ranges[b] }; var depth = 0;
            for (var n = ranges[b]; n < ranges[b + 1]; n++)
            {
                var instruction = code[n];
                if (instruction.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw || instruction.OpCode.Code is Code.Jmp or Code.Tailcall or Code.Starg or Code.Starg_S or Code.Ldarga or Code.Ldarga_S) break;
                instruction.CalculateStackUsage(out var pushes, out var pops);
                if (pops < 0 || pops > depth) break;
                depth += pushes - pops;
                if (depth == 0 && instruction.OpCode.Code != Code.Nop) boundaries.Add(n + 1);
            }
            foreach (var size in new[] { 8, 16, 32, 64 })
                for (var n = 0; n + size < boundaries.Count; n++)
                {
                    var start = boundaries[n]; var end = boundaries[n + size]; var length = end - start;
                    if (length < 32 || length > 2048) continue;
                    var key = (length, unchecked(prefix[end] - prefix[start] * powers[length]));
                    if (!windows.TryGetValue(key, out var found)) windows[key] = found = [];
                    found.Add((start, end));
                }
        }
        var result = new List<Candidate>();
        foreach (var window in windows.Values.Where(w => w.Count > 1))
            foreach (var (start, end) in window)
            {
                var part = code.Skip(start).Take(end - start).ToArray();
                var locals = part.Select(i => i.Operand).OfType<Local>().Distinct().ToArray();
                var arguments = part.Select(i => i.Operand).OfType<Parameter>().Distinct().ToArray();
                var localCounts = part.Select(i => i.Operand).OfType<Local>().GroupBy(l => l).ToDictionary(g => g.Key, g => g.Count());
                var internals = locals.Where(l => localCounts[l] == references[l]).ToHashSet();
                if (locals.Any(l => l.Type.RemovePinned() is PtrSig)) continue;
                var text = new StringBuilder();
                foreach (var local in locals) text.Append(local.Type.RemovePinned().FullName).Append(';');
                foreach (var argument in arguments) text.Append(argument.Type.FullName).Append(';');
                foreach (var instruction in part)
                {
                    text.Append((int)instruction.OpCode.Code).Append(':');
                    if (instruction.Operand is Local local) text.Append('L').Append(Array.IndexOf(locals, local));
                    else if (instruction.Operand is Parameter argument) text.Append('A').Append(Array.IndexOf(arguments, argument));
                    else text.Append(instruction.Operand);
                    text.Append('|');
                }
                result.Add(new Candidate(method, part, locals, arguments, internals, text.ToString()));
            }
        return result;
    }

    private static MethodDef Create(ModuleDef module, Candidate candidate, int index)
    {
        var external = candidate.Locals.Where(l => !candidate.Internal.Contains(l)).ToArray();
        var parameters = external.Select(l => l.Type.RemovePinned() is ByRefSig ? l.Type.RemovePinned() : new ByRefSig(l.Type.RemovePinned())).Concat(candidate.Arguments.Select(p => p.Type)).ToArray();
        var helper = new MethodDefUser("ComputeBlock_" + index.ToString("D4"), MethodSig.CreateStatic(module.CorLibTypes.Void, parameters), MethodImplAttributes.IL, MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.HideBySig);
        for (var n = 0; n < parameters.Length; n++)
        {
            var type = parameters[n] is ByRefSig reference ? reference.Next : parameters[n];
            var name = type.FullName switch
            {
                "System.Byte[]" => "buffer",
                "System.UInt32[]" or "System.UInt64[]" => "words",
                "System.Int32" => "value",
                "System.Boolean" => "flag",
                "System.String" => "text",
                _ => "state"
            };
            helper.ParamDefs.Add(new ParamDefUser(name + (n + 1), (ushort)(n + 1), (ParamAttributes)0));
        }
        var body = helper.Body = new CilBody { InitLocals = true };
        var map = new Dictionary<Instruction, Instruction>();
        var locals = new Dictionary<Local, Local>();
        foreach (var local in candidate.Internal) { var clone = new Local(local.Type); body.Variables.Add(clone); locals[local] = clone; }
        foreach (var instruction in candidate.Code)
        {
            var start = body.Instructions.Count;
            if (instruction.Operand is Local local)
            {
                if (locals.TryGetValue(local, out var clone)) body.Instructions.Add(new Instruction(instruction.OpCode, clone));
                else
                {
                    var parameter = helper.Parameters[Array.IndexOf(external, local)]; var type = local.Type.RemovePinned();
                    if (type is ByRefSig || instruction.OpCode.Code is Code.Ldloca or Code.Ldloca_S) body.Instructions.Add(Instruction.Create(OpCodes.Ldarg, parameter));
                    else if (instruction.IsLdloc()) { body.Instructions.Add(Instruction.Create(OpCodes.Ldarg, parameter)); body.Instructions.Add(Instruction.Create(OpCodes.Ldobj, type.ToTypeDefOrRef())); }
                    else if (instruction.IsStloc())
                    {
                        var temporary = new Local(type); body.Variables.Add(temporary);
                        body.Instructions.Add(Instruction.Create(OpCodes.Stloc, temporary)); body.Instructions.Add(Instruction.Create(OpCodes.Ldarg, parameter)); body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, temporary)); body.Instructions.Add(Instruction.Create(OpCodes.Stobj, type.ToTypeDefOrRef()));
                    }
                    else throw new InvalidDataException("重复块局部变量未识别");
                }
            }
            else if (instruction.Operand is Parameter argument) body.Instructions.Add(Instruction.Create(OpCodes.Ldarg, helper.Parameters[external.Length + Array.IndexOf(candidate.Arguments, argument)]));
            else body.Instructions.Add(new Instruction(instruction.OpCode, instruction.Operand));
            map[instruction] = body.Instructions[start];
        }
        var exit = Instruction.Create(OpCodes.Ret);
        foreach (var instruction in body.Instructions)
            if (instruction.Operand is Instruction target) instruction.Operand = map.GetValueOrDefault(target, exit);
            else if (instruction.Operand is IList<Instruction> targets) instruction.Operand = targets.Select(t => map.GetValueOrDefault(t, exit)).ToArray();
        body.Instructions.Add(exit); return helper;
    }

    private static IEnumerable<Candidate> FindRegions(MethodDef method)
    {
        var body = method.Body; var code = body.Instructions;
        var positions = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var incoming = Enumerable.Range(0, code.Count).Select(_ => new List<int>()).ToArray();
        var edges = new List<(int Source, int Target)>();
        for (var n = 0; n < code.Count; n++)
        {
            if (code[n].Operand is Instruction target) edges.Add((n, positions[target]));
            if (code[n].Operand is IList<Instruction> targets) foreach (var branch in targets) edges.Add((n, positions[branch]));
        }
        foreach (var edge in edges) incoming[edge.Target].Add(edge.Source);
        var heights = new int?[code.Count];
        var pending = new Queue<(int Index, int Height)>(); pending.Enqueue((0, 0));
        foreach (var handler in body.ExceptionHandlers)
        {
            pending.Enqueue((positions[handler.HandlerStart], handler.HandlerType == ExceptionHandlerType.Catch ? 1 : 0));
            if (handler.FilterStart is not null) pending.Enqueue((positions[handler.FilterStart], 1));
        }
        while (pending.TryDequeue(out var item))
        {
            if (heights[item.Index] is not null) continue;
            heights[item.Index] = item.Height;
            var instruction = code[item.Index]; instruction.CalculateStackUsage(out var pushes, out var pops);
            if (pops < 0 || item.Height < pops) continue;
            var height = instruction.OpCode.Code is Code.Leave or Code.Leave_S ? 0 : item.Height + pushes - pops;
            if (instruction.Operand is Instruction target) pending.Enqueue((positions[target], height));
            if (instruction.Operand is IList<Instruction> targets) foreach (var branch in targets) pending.Enqueue((positions[branch], height));
            if (instruction.OpCode.FlowControl is not FlowControl.Branch and not FlowControl.Return and not FlowControl.Throw && item.Index + 1 < code.Count) pending.Enqueue((item.Index + 1, height));
        }
        var boundaries = body.ExceptionHandlers.SelectMany(h => new[] { h.TryStart, h.TryEnd, h.HandlerStart, h.HandlerEnd, h.FilterStart }).OfType<Instruction>().Select(i => positions[i]).ToHashSet();
        var references = code.Select(i => i.Operand).OfType<Local>().GroupBy(l => l).ToDictionary(g => g.Key, g => g.Count());
        var found = new HashSet<(int Start, int End)>();
        foreach (var edge in edges.Where(e => e.Target < e.Source))
        {
            var start = edge.Target; var end = edge.Source + 1;
            for (var round = 0; round < 3; round++)
            {
                var preheaders = Enumerable.Range(start + 1, end - start - 1).SelectMany(n => incoming[n]).Where(n => n < start).Distinct().ToArray();
                if (preheaders.Length == 1 && start - preheaders[0] <= 3) start = preheaders[0]; else break;
            }
            if (end - start is < 100 or > 12000 || !found.Add((start, end)) || end >= code.Count || heights[start] != 0 || heights[end] != 0) continue;
            if (boundaries.Any(n => n > start && n < end)) continue;
            if (Enumerable.Range(start + 1, end - start - 1).Any(n => incoming[n].Any(source => source < start || source >= end))) continue;
            if (edges.Any(e => e.Source >= start && e.Source < end && (e.Target < start || e.Target > end))) continue;
            var part = code.Skip(start).Take(end - start).ToArray();
            if (part.Any(i => i.OpCode.FlowControl is FlowControl.Return or FlowControl.Throw || i.OpCode.Code is Code.Leave or Code.Leave_S or Code.Tailcall or Code.Starg or Code.Starg_S or Code.Ldarga or Code.Ldarga_S)) continue;
            var locals = part.Select(i => i.Operand).OfType<Local>().Distinct().ToArray();
            if (locals.Any(l => l.Type.RemovePinned() is PtrSig)) continue;
            var arguments = part.Select(i => i.Operand).OfType<Parameter>().Distinct().ToArray();
            var localCounts = part.Select(i => i.Operand).OfType<Local>().GroupBy(l => l).ToDictionary(g => g.Key, g => g.Count());
            var internals = locals.Where(l => localCounts[l] == references[l]).ToHashSet();
            var indices = part.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
            var text = new StringBuilder("region|");
            foreach (var local in locals) text.Append(local.Type.RemovePinned().FullName).Append(';');
            foreach (var argument in arguments) text.Append(argument.Type.FullName).Append(';');
            foreach (var instruction in part)
            {
                text.Append((int)instruction.OpCode.Code).Append(':');
                if (instruction.Operand is Local local) text.Append('L').Append(Array.IndexOf(locals, local));
                else if (instruction.Operand is Parameter argument) text.Append('A').Append(Array.IndexOf(arguments, argument));
                else if (instruction.Operand is Instruction target) text.Append('B').Append(indices.GetValueOrDefault(target, part.Length));
                else if (instruction.Operand is IList<Instruction> targets) text.AppendJoin(',', targets.Select(t => indices.GetValueOrDefault(t, part.Length)));
                else text.Append(instruction.Operand);
                text.Append('|');
            }
            yield return new Candidate(method, part, locals, arguments, internals, text.ToString());
        }
    }
}

