using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed record RecoveredCatch(int TryStart, int TryEnd, int HandlerStart, int HandlerEnd, ITypeDefOrRef? Type, ExceptionHandlerType Kind = ExceptionHandlerType.Catch, int? Entry = null, IReadOnlyList<(int Start, int End)>? HandlerRanges = null)
{
    internal bool Contains(int state) => HandlerRanges?.Any(r => state >= r.Start && state < r.End) ?? (state >= HandlerStart && state < HandlerEnd);
}

internal static class ExceptionLayout
{
    private sealed record Range(int Start, int Length, int Reference);
    private sealed record Table(int Base, int Stride, int[] Fields);
    private sealed record Access(int Offset, int Start, int Position, Local Index);

    internal static List<RecoveredCatch> Read(ModuleDefMD module, MethodDef method, int first, int count)
    {
        var code = method.Body.Instructions;
        byte[] data;
        int Word(int address)
        {
            if (address < 0 || address + 8 > data.Length || address % 8 != 0) throw new InvalidDataException("异常表地址无效");
            return BitConverter.ToInt32(data, address + 4);
        }
        var groups = new Dictionary<(int Base, int Stride), HashSet<int>>();
        var payloadLocals = new HashSet<Local>();
        for (var i = 0; i + 9 < code.Count; i++)
        {
            if (!code[i].IsLdloc() || !code[i + 1].IsLdcI4() || code[i + 2].OpCode.Code != Code.Add ||
                !code[i + 3].IsLdloc() || !code[i + 4].IsLdcI4() || code[i + 5].OpCode.Code != Code.Mul || code[i + 6].OpCode.Code != Code.Add) continue;
            var end = i + 7;
            var offset = 0;
            if (code[end].IsLdcI4() && code[end + 1].OpCode.Code == Code.Add) { offset = code[end].GetLdcI4Value(); end += 2; }
            if (end + 2 >= code.Count || !code[end].IsLdloc() || code[end + 1].OpCode.Code != Code.Add || code[end + 2].OpCode.Code != Code.Ldind_I4) continue;
            payloadLocals.Add(code[i].GetLocal(method.Body.Variables));
            var key = (code[i + 1].GetLdcI4Value(), code[i + 4].GetLdcI4Value());
            if (!groups.TryGetValue(key, out var fields)) groups[key] = fields = [];
            fields.Add(offset);
        }
        var tables = groups.OrderBy(p => p.Key.Base).Select(p => new Table(p.Key.Base, p.Key.Stride, p.Value.Order().ToArray())).ToArray();
        if (tables.Length != 2 || tables.Any(t => t.Fields.Length != 3)) throw new NotSupportedException("异常表布局未识别");
        var payloads = new HashSet<FieldDef>();
        foreach (var local in payloadLocals)
        {
            var stores = code.Select((instruction, index) => (instruction, index))
                .Where(p => p.instruction.IsStloc() && p.instruction.GetLocal(method.Body.Variables) == local).ToArray();
            if (stores.Length != 1 || stores[0].index == 0 || code[stores[0].index - 1].OpCode.Code != Code.Ldsflda ||
                code[stores[0].index - 1].Operand is not IField source || source.ResolveFieldDef() is not { HasFieldRVA: true } field)
                throw new NotSupportedException("异常表载荷来源未确定");
            payloads.Add(field);
        }
        if (payloads.Count != 1) throw new NotSupportedException("异常表载荷来源存在歧义");
        data = payloads.Single().InitialValue ?? throw new InvalidDataException("异常表载荷缺失");
        var candidates = new List<List<Range>>();
        foreach (var table in tables)
        {
            var limit = tables.Where(t => t.Base > table.Base).Select(t => t.Base).DefaultIfEmpty(data.Length).Min();
            if ((limit - table.Base) % table.Stride != 0) throw new InvalidDataException("异常表记录未对齐");
            var records = (limit - table.Base) / table.Stride;
            var found = new List<List<Range>>();
            foreach (var start in table.Fields)
                foreach (var length in table.Fields.Where(f => f != start))
                {
                    var reference = table.Fields.Single(f => f != start && f != length);
                    var ranges = Enumerable.Range(0, records).Select(i => new Range(Word(table.Base + i * table.Stride + start), Word(table.Base + i * table.Stride + length), Word(table.Base + i * table.Stride + reference))).ToList();
                    if (ranges.Count == 0 || ranges[0].Start > first || ranges.Any(r => r.Length <= 0 || r.Start < 0 || r.Start + (long)r.Length > count || r.Reference < -1 || r.Reference >= tables[0].Base || r.Reference >= 0 && r.Reference % 8 != 0)) continue;
                    if (ranges.Zip(ranges.Skip(1)).Any(p => p.First.Start + p.First.Length != p.Second.Start)) continue;
                    found.Add(ranges);
                }
            if (found.Count > 1)
            {
                var exact = found.Where(ranges => ranges[0].Start == first).ToList();
                if (exact.Count == 1) found = exact;
            }
            if (found.Count != 1) throw new NotSupportedException($"异常区间存在歧义：表 {table.Base}，候选 {found.Count}，上限 {count}");
            candidates.Add(found[0]);
        }
        var reads = new List<Access>();
        for (var i = 0; i + 5 < code.Count; i++)
        {
            if (!code[i].IsLdloc() || !code[i + 1].IsLdloc() || code[i + 2].OpCode.Code != Code.Add) continue;
            var end = i + 3;
            var offset = 0;
            if (code[end].IsLdcI4() && code[end + 1].OpCode.Code == Code.Add) { offset = code[end].GetLdcI4Value(); end += 2; }
            if (end + 2 < code.Count && code[end].IsLdloc() && code[end + 1].OpCode.Code == Code.Add && code[end + 2].OpCode.Code == Code.Ldind_I4)
                reads.Add(new Access(offset, i, end + 2, code[i + 1].GetLocal(method.Body.Variables)));
        }
        var kinds = new List<(int Offset, int Kind, int Position)>();
        foreach (var read in reads)
        {
            if (read.Position + 1 >= code.Count || !code[read.Position + 1].IsStloc()) continue;
            var local = code[read.Position + 1].GetLocal(method.Body.Variables);
            var tail = code.Skip(read.Position + 2).Take(60).ToArray();
            if (!tail.Any(i => i.Operand is IMethod target && target.Name == "IsInstanceOfType")) continue;
            for (var i = 0; i + 2 < Math.Min(10, tail.Length); i++)
            {
                int? kind = null;
                if (tail[i].IsLdcI4() && tail[i + 1].IsLdloc() && tail[i + 1].GetLocal(method.Body.Variables) == local && tail[i + 2].OpCode.FlowControl == FlowControl.Cond_Branch) kind = tail[i].GetLdcI4Value();
                if (tail[i].IsLdloc() && tail[i].GetLocal(method.Body.Variables) == local && tail[i + 1].IsLdcI4() && tail[i + 2].OpCode.FlowControl == FlowControl.Cond_Branch) kind = tail[i + 1].GetLdcI4Value();
                if (kind is int value) { kinds.Add((read.Offset, value, read.Position)); break; }
            }
        }
        var kindCandidates = kinds.Where(k => k.Kind is >= 0 and <= 8).Select(k => (k.Offset, k.Kind)).Distinct().ToArray();
        if (kindCandidates.Length != 1) throw new NotSupportedException("异常处理器类型未识别：" + method.MDToken);
        var kindInfo = kindCandidates[0];
        var kindPosition = kinds.First(k => k.Offset == kindInfo.Offset && k.Kind == kindInfo.Kind).Position;
        var kindLocal = code[kindPosition + 1].GetLocal(method.Body.Variables);
        var kindComparisons = new List<int>();
        for (var index = kindPosition + 2; index + 2 < Math.Min(code.Count, kindPosition + 12); index++)
        {
            if (code[index].IsLdcI4() && code[index + 1].IsLdloc() && code[index + 1].GetLocal(method.Body.Variables) == kindLocal && code[index + 2].OpCode.FlowControl == FlowControl.Cond_Branch) kindComparisons.Add(code[index].GetLdcI4Value());
            else if (code[index].IsLdloc() && code[index].GetLocal(method.Body.Variables) == kindLocal && code[index + 1].IsLdcI4() && code[index + 2].OpCode.FlowControl == FlowControl.Cond_Branch) kindComparisons.Add(code[index + 1].GetLdcI4Value());
        }
        if (kindComparisons.Count != 2) throw new NotSupportedException("异常筛选器标识未确定");
        var filterKind = kindComparisons[1];
        var parentReads = reads.Where(r =>
        {
            var end = r.Position + 1;
            if (end >= code.Count || code[end++].OpCode.Code != Code.Add) return false;
            if (end + 1 < code.Count && code[end].IsLdcI4() && code[end + 1].OpCode.Code == Code.Add) end += 2;
            return end + 2 < code.Count && code[end].IsLdloc() && code[end + 1].OpCode.Code == Code.Add && code[end + 2].OpCode.Code == Code.Ldind_I4;
        }).Select(r => r.Offset).Distinct().ToArray();
        var finallyOffsets = new HashSet<int>();
        var handlerStartOffsets = new HashSet<int>();
        foreach (var read in reads)
        {
            var p = read.Position;
            if (p + 4 >= code.Count || !code[p + 1].IsStloc() || !code[p + 2].IsLdloc() || code[p + 1].GetLocal(method.Body.Variables) != code[p + 2].GetLocal(method.Body.Variables) || !code[p + 3].IsLdcI4() || code[p + 3].GetLdcI4Value() != -1 || code[p + 4].OpCode.Code is not (Code.Beq or Code.Beq_S)) continue;
            var next = reads.FirstOrDefault(r => r.Start == p + 5 && r.Index == code[p + 1].GetLocal(method.Body.Variables));
            if (next is not null && next.Position + 3 < code.Count && code[next.Position + 2].IsLdcI4() && code[next.Position + 3].OpCode.Code == Code.Newarr) { finallyOffsets.Add(read.Offset); handlerStartOffsets.Add(next.Offset); }
        }
        if (finallyOffsets.Count != 1 || handlerStartOffsets.Count != 1) throw new NotSupportedException("终结处理器布局未确定");
        var choices = new List<(List<Range> Tries, List<Range> Handlers, int Parent)>();
        var typeOffset = reads.First(r => r.Position > kindPosition).Offset;
        var typeIndices = new HashSet<int> { -1 };
        for (var i = 1; i + 1 < code.Count; i++)
            if (code[i].OpCode.Code == Code.Ldtoken && code[i].Operand is ITypeDefOrRef && code[i - 1].IsLdcI4() && code[i + 1].OpCode.Code == Code.Stelem) typeIndices.Add(code[i - 1].GetLdcI4Value());
        for (var h = 0; h < 2; h++)
        {
            var tries = candidates[1 - h]; var handlers = candidates[h];
            var tryRefs = tries.Where(r => r.Reference >= 0).Select(r => r.Reference).ToHashSet();
            var refs = handlers.Where(r => r.Reference >= 0).Select(r => r.Reference).Distinct().ToArray();
            if (refs.Length == 0) continue;
            foreach (var parent in parentReads)
                if (refs.All(r => r + parent + 8 <= tables[0].Base && tryRefs.Contains(Word(r + parent))) && refs.All(r => r + kindInfo.Offset + 8 <= tables[0].Base && Word(r + kindInfo.Offset) is >= 0 and <= 8) && refs.All(r => r + typeOffset + 8 <= tables[0].Base && typeIndices.Contains(Word(r + typeOffset))) && refs.All(r => r + handlerStartOffsets.Single() + 8 <= tables[0].Base && handlers.Any(h => h.Reference == r && Word(r + handlerStartOffsets.Single()) >= h.Start && Word(r + handlerStartOffsets.Single()) < h.Start + h.Length)))
                    choices.Add((tries, handlers, parent));
        }
        if (choices.Count != 1) throw new NotSupportedException("异常处理器归属未确定");
        var selected = choices[0];
        var tryReferences = selected.Tries.Where(r => r.Reference >= 0).Select(r => r.Reference).ToHashSet();
        var parentOffsets = reads.Where(r => r.Position + 1 < code.Count && code[r.Position + 1].IsStloc() && code[r.Position + 1].GetLocal(method.Body.Variables) == r.Index).Select(r => r.Offset).Distinct()
            .Where(offset => tryReferences.All(reference => reference + offset + 8 <= tables[0].Base && (Word(reference + offset) == -1 || tryReferences.Contains(Word(reference + offset))))).ToArray();
        var nestedParents = parentOffsets.Where(offset => tryReferences.Any(reference => Word(reference + offset) >= 0)).ToArray();
        if (nestedParents.Length > 1) throw new NotSupportedException("嵌套异常区归属存在歧义");
        bool Belongs(int reference, int owner)
        {
            var visited = new HashSet<int>();
            while (reference >= 0)
            {
                if (reference == owner) return true;
                if (nestedParents.Length == 0) return false;
                if (!visited.Add(reference)) throw new InvalidDataException("异常区父链循环");
                reference = Word(reference + nestedParents[0]);
            }
            return false;
        }
        var handlerRefs = selected.Handlers.Where(r => r.Reference >= 0).Select(r => r.Reference).Distinct().ToArray();
        var finallyRefs = selected.Tries.Where(r => r.Reference >= 0).Select(r => Word(r.Reference + finallyOffsets.Single())).Where(r => r >= 0).ToHashSet();
        if (finallyRefs.Any(r => !handlerRefs.Contains(r))) throw new InvalidDataException("终结处理器引用无效");
        var types = new Dictionary<int, ITypeDefOrRef>();
        for (var i = 1; i + 1 < code.Count; i++)
            if (code[i].OpCode.Code == Code.Ldtoken && code[i].Operand is ITypeDefOrRef type && code[i - 1].IsLdcI4() && code[i + 1].OpCode.Code == Code.Stelem)
                types[code[i - 1].GetLdcI4Value()] = type;
        var result = new List<RecoveredCatch>();
        foreach (var reference in handlerRefs)
        {
            var kind = finallyRefs.Contains(reference) ? ExceptionHandlerType.Finally : Word(reference + kindInfo.Offset) == kindInfo.Kind ? ExceptionHandlerType.Catch : Word(reference + kindInfo.Offset) != filterKind ? ExceptionHandlerType.Fault : throw new NotSupportedException("异常筛选器未还原");
            var handlerRanges = selected.Handlers.Where(r => r.Reference == reference).ToArray();

            var owner = Word(reference + selected.Parent);
            var typeIndex = kind == ExceptionHandlerType.Catch ? Word(reference + typeOffset) : -1;
            if (typeIndex >= 0 && !types.ContainsKey(typeIndex)) throw new InvalidDataException("异常类型索引无效");
            var ranges = selected.Tries.Where(r => Belongs(r.Reference, owner)).ToArray();
            var merged = new List<(int Start, int End)>();
            foreach (var range in ranges)
                if (merged.Count > 0 && merged[^1].End == range.Start) merged[^1] = (merged[^1].Start, range.Start + range.Length);
                else merged.Add((range.Start, range.Start + range.Length));
            foreach (var range in merged)
                result.Add(new RecoveredCatch(range.Start, range.End, handlerRanges.Min(r => r.Start), handlerRanges.Max(r => r.Start + r.Length), kind is ExceptionHandlerType.Finally or ExceptionHandlerType.Fault ? null : typeIndex == -1 ? module.CorLibTypes.GetTypeRef("System", "Exception") : types[typeIndex], kind, Word(reference + handlerStartOffsets.Single()), handlerRanges.Select(r => (r.Start, r.Start + r.Length)).ToArray()));
        }
        return result;
    }
}





