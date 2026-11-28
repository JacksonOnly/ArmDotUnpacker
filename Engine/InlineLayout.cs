using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed record InlineLayout(int Count, Dictionary<int, int> Map, Local Pc, Local Flag, Local Leave, Instruction Entry, HashSet<Local> Physical, Local? Exception, Local? Return)
{
    internal static InlineLayout? Read(MethodDef method)
    {
        if (!method.HasBody || !method.Body.HasExceptionHandlers) return null;
        var code = method.Body.Instructions;
        var entry = method.Body.ExceptionHandlers[0].TryStart;
        var boundary = code.IndexOf(entry);
        for (var n = 1; n + 1 < boundary; n++)
        {
            if (code[n].OpCode.Code != Code.Newarr || code[n].Operand is not ITypeDefOrRef element || element.FullName != "System.Int32" || !code[n - 1].IsLdcI4() || !code[n + 1].IsStloc()) continue;
            var count = code[n - 1].GetLdcI4Value();
            if (count is < 1 or > 65536) continue;
            var array = code[n + 1].GetLocal(method.Body.Variables);
            var map = new Dictionary<int, int>();
            for (var i = n + 2; i + 3 < boundary; i++)
                if (code[i].IsLdloc() && code[i].GetLocal(method.Body.Variables) == array && code[i + 1].IsLdcI4() && code[i + 2].IsLdcI4() && code[i + 3].OpCode.Code == Code.Stelem_I4)
                    map[code[i + 1].GetLdcI4Value()] = code[i + 2].GetLdcI4Value();
            if (map.Count == 0) continue;
            Local? pc = null;
            for (var i = boundary; i + 4 < code.Count; i++)
                if (code[i].IsLdloc() && code[i].GetLocal(method.Body.Variables) == array && code[i + 1].IsLdloc() && code[i + 2].IsLdcI4() && code[i + 2].GetLdcI4Value() == 0 && code[i + 3].OpCode.Code == Code.Add && code[i + 4].OpCode.Code == Code.Ldelem_I4)
                { pc = code[i + 1].GetLocal(method.Body.Variables); break; }
            if (pc is null || !code[boundary + 1].IsLdloc()) continue;
            var flag = code[boundary + 1].GetLocal(method.Body.Variables);
            var controller = code.Select((instruction, index) => (instruction, index)).FirstOrDefault(p => p.instruction.OpCode.Code == Code.Calli && p.instruction.Operand is MethodSig sig && sig.Params.Count >= 3 && sig.Params.Take(3).All(t => t.FullName == "System.Int32&"));
            if (controller.instruction is not null)
            {
                var signature = (MethodSig)controller.instruction.Operand;
                var arguments = code.Skip(controller.index - 3 - signature.Params.Count).Take(signature.Params.Count).ToArray();
                if (arguments.Take(3).All(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S) && arguments[0].Operand == pc && arguments[1].Operand == flag)
                {
                    var physicalArguments = arguments.Skip(3).Select(i => i.Operand).OfType<Local>().ToHashSet();
                    var exceptionArgument = physicalArguments.FirstOrDefault(l => l.Type.FullName == "System.Exception");
                    var retInstruction = code.LastOrDefault(i => i.OpCode.Code == Code.Ret);
                    var retLocal = retInstruction is not null && code.IndexOf(retInstruction) > 0 && code[code.IndexOf(retInstruction) - 1].IsLdloc() ? code[code.IndexOf(retInstruction) - 1].GetLocal(method.Body.Variables) : null;
                    if (retLocal is not null) physicalArguments.Add(retLocal);
                    return new InlineLayout(count, map, pc, flag, (Local)arguments[2].Operand, entry, physicalArguments, exceptionArgument, retLocal);
                }
            }
            var leaves = new HashSet<Local>();
            for (var i = boundary; i + 2 < code.Count; i++)
                if (code[i].OpCode.Code is Code.Ldloca or Code.Ldloca_S && code[i].Operand is Local local && local != pc && local != flag && local.Type.ElementType == ElementType.I4 && code[i + 1].IsLdcI4() && code[i + 2].OpCode.Code == Code.Stind_I4) leaves.Add(local);
            if (leaves.Count != 1) continue;
            var leave = leaves.Single();
            var types = method.Body.Variables.FirstOrDefault(l => l.Index > leave.Index && l.Type.FullName == "System.Type[]");
            if (types is null) continue;
            var physical = method.Body.Variables.Where(l => l.Index > leave.Index && l.Index < types.Index - 1).ToHashSet();
            var exception = method.Body.Variables.LastOrDefault(l => l.Index < leave.Index && l.Type.FullName == "System.Exception");
            if (exception is not null) physical.Add(exception);
            var ret = code.LastOrDefault(i => i.OpCode.Code == Code.Ret);
            var returnLocal = ret is not null && code.IndexOf(ret) > 0 && code[code.IndexOf(ret) - 1].IsLdloc() ? code[code.IndexOf(ret) - 1].GetLocal(method.Body.Variables) : null;
            if (returnLocal is not null) physical.Add(returnLocal);
            return new InlineLayout(count, map, pc, flag, leave, entry, physical, exception, returnLocal);
        }
        return null;
    }
}
