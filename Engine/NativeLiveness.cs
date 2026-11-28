using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed class NativeLiveness
{
    private readonly ulong[][] input;
    internal NativeLiveness(MethodDef method)
    {
        var code = method.Body.Instructions;
        var words = (method.Body.Variables.Count + 63) / 64;
        input = Enumerable.Range(0, code.Count).Select(_ => new ulong[words]).ToArray();
        var positions = code.Select((i, n) => (i, n)).ToDictionary(p => p.i, p => p.n);
        var next = Enumerable.Range(0, code.Count).Select(_ => new HashSet<int>()).ToArray();
        var previous = Enumerable.Range(0, code.Count).Select(_ => new HashSet<int>()).ToArray();
        for (var i = 0; i < code.Count; i++)
        {
            if (code[i].Operand is Instruction target) next[i].Add(positions[target]);
            if (code[i].Operand is IList<Instruction> targets) foreach (var targetInstruction in targets) next[i].Add(positions[targetInstruction]);
            if (code[i].OpCode.FlowControl is not FlowControl.Return and not FlowControl.Throw and not FlowControl.Branch && i + 1 < code.Count) next[i].Add(i + 1);
            foreach (var handler in method.Body.ExceptionHandlers)
                if (i >= positions[handler.TryStart] && i < positions[handler.TryEnd] && NativeExceptionRecovery.CanThrow(code[i])) next[i].Add(positions[handler.HandlerStart]);
            foreach (var successor in next[i]) previous[successor].Add(i);
        }
        var pending = new Queue<int>(Enumerable.Range(0, code.Count).Reverse());
        var queued = Enumerable.Repeat(true, code.Count).ToArray();
        while (pending.TryDequeue(out var index))
        {
            queued[index] = false;
            var bits = new ulong[words];
            foreach (var successor in next[index])
                for (var word = 0; word < words; word++) bits[word] |= input[successor][word];
            var instruction = code[index];
            if (instruction.IsStloc()) { var local = instruction.GetLocal(method.Body.Variables).Index; bits[local / 64] &= ~(1UL << (local % 64)); }
            if (instruction.IsLdloc() || instruction.OpCode.Code is Code.Ldloca or Code.Ldloca_S) { var local = instruction.GetLocal(method.Body.Variables).Index; bits[local / 64] |= 1UL << (local % 64); }
            if (input[index].AsSpan().SequenceEqual(bits)) continue;
            input[index] = bits;
            foreach (var predecessor in previous[index]) if (!queued[predecessor]) { queued[predecessor] = true; pending.Enqueue(predecessor); }
        }
    }
    internal bool Contains(int position, int local) => position < input.Length && (input[position][local / 64] & (1UL << (local % 64))) != 0;
}
