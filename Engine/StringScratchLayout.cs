using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal static class StringScratchLayout
{
    internal static Dictionary<int, (int Buffer, int Pointer)> Read(MethodDef method)
    {
        var result = new Dictionary<int, (int, int)>();
        var code = method.Body.Instructions;
        int Local(int index) => code[index].GetLocal(method.Body.Variables).Index;
        bool Load(int index, int local) => code[index].IsLdloc() && Local(index) == local;
        bool Store(int index, int local) => code[index].IsStloc() && Local(index) == local;
        bool Constant(int index, int value) => code[index].IsLdcI4() && code[index].GetLdcI4Value() == value;
        for (var start = 0; start + 27 < code.Count; start++)
        {
            if (!code[start].IsLdloc() || !Constant(start + 1, 0) || code[start + 2].OpCode.Code != Code.Ldelema ||
                code[start + 2].Operand is not ITypeDefOrRef { FullName: "System.Byte" } || !code[start + 3].IsStloc()) continue;
            var buffer = Local(start); var pointer = Local(start + 3);
            if (method.Body.Variables[buffer].Type.FullName != "System.Byte[]" || code[start + 4].OpCode.Code != Code.Nop ||
                !code[start + 5].IsLdloc() || !code[start + 6].IsLdloc() || code[start + 7].OpCode.Code is not Code.Beq and not Code.Beq_S ||
                code[start + 7].Operand != code[start + 23] || !Load(start + 8, pointer) || !Load(start + 9, Local(start + 5)) ||
                code[start + 10].OpCode.Code != Code.Ldind_I1 || !code[start + 11].IsLdloc() || code[start + 12].OpCode.Code != Code.Xor ||
                code[start + 13].OpCode.Code != Code.Stind_I1 || !Load(start + 14, Local(start + 5)) || !Constant(start + 15, 1) ||
                code[start + 16].OpCode.Code != Code.Add || !Store(start + 17, Local(start + 5)) || !Load(start + 18, pointer) ||
                !Constant(start + 19, 1) || code[start + 20].OpCode.Code != Code.Add || !Store(start + 21, pointer) ||
                code[start + 22].OpCode.Code is not Code.Br and not Code.Br_S || code[start + 22].Operand != code[start + 4] ||
                code[start + 23].OpCode.Code != Code.Nop || !Load(start + 24, buffer) || !Constant(start + 25, 0) ||
                code[start + 26].OpCode.Code != Code.Ldelema || code[start + 26].Operand is not ITypeDefOrRef { FullName: "System.Byte" } ||
                code[start + 27].OpCode.Code != Code.Newobj || code[start + 27].Operand is not IMethod target ||
                target.DeclaringType.FullName != "System.String" || target.MethodSig.Params.Count != 1 || target.MethodSig.Params[0].FullName != "System.Char*") continue;
            var valid = true;
            for (var index = 0; index < code.Count; index++)
            {
                if (code[index].OpCode.Code is Code.Ldloca or Code.Ldloca_S && (Local(index) == buffer || Local(index) == pointer)) { valid = false; break; }
                if (code[index].IsLdloc() && Local(index) == buffer && index != start && index != start + 24 &&
                    (index + 2 >= code.Count || code[index + 1].OpCode.Code != Code.Ldnull || code[index + 2].OpCode.Code is not Code.Bne_Un and not Code.Bne_Un_S)) { valid = false; break; }
                if (code[index].IsStloc() && Local(index) == buffer && (index == 0 || code[index - 1].OpCode.Code != Code.Newarr)) { valid = false; break; }
                if (code[index].IsLdloc() && Local(index) == pointer && index != start + 8 && index != start + 18 ||
                    code[index].IsStloc() && Local(index) == pointer && index != start + 3 && index != start + 21) { valid = false; break; }
            }
            if (valid) result[start + 27] = (buffer, pointer);
        }
        return result;
    }
}
