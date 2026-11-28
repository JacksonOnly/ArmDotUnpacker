using dnlib.DotNet;
using dnlib.DotNet.Emit;
using dnlib.DotNet.Writer;

namespace ArmDot.Unpacker.Pipeline;

internal static class OutputValidation
{
    internal static void Run(ModuleDefMD module, bool executable)
    {
        if (executable && module.EntryPoint is null) throw new InvalidDataException("输出入口点丢失");
        var tables = new ArmDot.Unpacker.Engine.PointerTables(module);
        foreach (var method in module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody))
        {
            var code = method.Body.Instructions;
            var members = code.ToHashSet();
            if (code.Count == 0) throw new InvalidDataException("输出含空方法体");
            if (RecoveryPipeline.IsVirtualized(method)) throw new InvalidDataException("输出仍有虚拟机方法");
            if (ArmDot.Unpacker.Engine.FlowRecovery.Matches(method, tables)) throw new InvalidDataException("输出仍有控制流分发器");
            foreach (var instruction in code)
            {
                if (instruction.OpCode.Code is Code.UNKNOWN1 or Code.UNKNOWN2 ||
                    instruction.OpCode.OperandType != OperandType.InlineNone && instruction.Operand is null)
                    throw new InvalidDataException("输出含无效指令");
                if (instruction.Operand is Instruction target && !members.Contains(target) ||
                    instruction.Operand is IList<Instruction> targets && targets.Any(t => !members.Contains(t)))
                    throw new InvalidDataException("输出含无效跳转");
                if (instruction.Operand is Local local && !method.Body.Variables.Contains(local))
                    throw new InvalidDataException("输出含无效局部变量");
            }
            if (!MaxStackCalculator.GetMaxStack(code, method.Body.ExceptionHandlers, out _))
                throw new InvalidDataException("输出栈验证失败：" + method.MDToken);
        }
    }
}
