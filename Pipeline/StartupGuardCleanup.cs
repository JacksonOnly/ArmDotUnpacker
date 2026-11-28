using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class StartupGuardCleanup
{
    internal static int Run(ModuleDefMD module, HashSet<MethodDef> restored)
    {
        var initializer = module.GlobalType.FindStaticConstructor();
        if (initializer is null || !restored.Contains(initializer) || !initializer.HasBody) return 0;
        var code = initializer.Body.Instructions;
        if (!code.Any(i => i.OpCode.Code == Code.Ldstr && i.Operand is string s && s.StartsWith("This assembly was protected by demo version of ArmDot more than 7 days ago", StringComparison.Ordinal))) return 0;
        foreach (var instruction in code)
        {
            if (instruction.Operand is IMethod { MethodSig: not null } method && !Allowed(method)) return 0;
            if (instruction.OpCode.Code is Code.Stsfld or Code.Stfld or Code.Calli or Code.Callvirt or Code.Jmp) return 0;
            if (instruction.OpCode.Code is Code.Stind_I or Code.Stind_I1 or Code.Stind_I2 or Code.Stind_I4 or Code.Stind_I8 or Code.Stind_Ref or Code.Stind_R4 or Code.Stind_R8 or Code.Stobj or Code.Initobj or Code.Cpobj or Code.Cpblk or Code.Initblk) return 0;
            if (instruction.Operand is IField { FieldSig: not null } field && (field.ResolveFieldDef()?.DeclaringType != module.GlobalType || field.FieldSig.Type.FullName != "System.DateTime")) return 0;
            if (instruction.OpCode.Code == Code.Ldstr && instruction.Operand is string text &&
                !text.StartsWith("This assembly was protected by demo version of ArmDot more than 7 days ago", StringComparison.Ordinal)) return 0;
        }
        module.GlobalType.Methods.Remove(initializer);
        return 1;
    }

    private static bool Allowed(IMethod method) => (method.DeclaringType.FullName, method.Name.String) is
        ("System.DateTime", "get_UtcNow") or ("System.DateTime", "get_Ticks") or
        ("System.Environment", "FailFast") or ("System.Exception", ".ctor");
}

