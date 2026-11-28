using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal static class SwitchRecovery
{
    internal static void Run(MethodDef method)
    {
        var code = method.Body.Instructions;
        for (var i = 0; i + 11 < code.Count; i++)
        {
            var part = code.Skip(i).Take(12).ToArray();
            if (!part[0].IsLdloc() || !part[1].IsLdloc() || !part[4].IsLdloc() ||
                part[0].GetLocal(method.Body.Variables) != part[1].GetLocal(method.Body.Variables) ||
                part[0].GetLocal(method.Body.Variables) != part[4].GetLocal(method.Body.Variables) ||
                !part[2].IsLdcI4() || !part[5].IsLdcI4() || !part[9].IsLdcI4() || !part[11].IsStloc() ||
                part[3].OpCode.Code != Code.Sub || part[6].OpCode.Code != Code.Cgt_Un ||
                part[7].OpCode.Code != Code.Mul || part[8].OpCode.Code != Code.Sub || part[10].OpCode.Code != Code.Add) continue;
            var count = part[2].GetLdcI4Value();
            if (count is < 1 or > 1024 || part[5].GetLdcI4Value() != count - 1) continue;
            var interior = part.Skip(1).ToHashSet();
            if (code.Any(x => x.Operand is Instruction target && interior.Contains(target) || x.Operand is IList<Instruction> targets && targets.Any(interior.Contains))) continue;
            var basis = part[9].GetLdcI4Value();
            var labels = Enumerable.Range(0, count).Select(n => Instruction.Create(OpCodes.Ldc_I4, unchecked(basis + n))).ToArray();
            var join = Instruction.Create(OpCodes.Stloc, part[11].GetLocal(method.Body.Variables));
            var replacement = new List<Instruction> { Instruction.Create(OpCodes.Switch, labels), Instruction.Create(OpCodes.Ldc_I4, unchecked(basis + count)), Instruction.Create(OpCodes.Br, join) };
            foreach (var label in labels) { replacement.Add(label); replacement.Add(Instruction.Create(OpCodes.Br, join)); }
            replacement.Add(join);
            for (var n = 0; n < 11; n++) code.RemoveAt(i + 1);
            for (var n = 0; n < replacement.Count; n++) code.Insert(i + 1 + n, replacement[n]);
            i += replacement.Count;
        }
    }
}
