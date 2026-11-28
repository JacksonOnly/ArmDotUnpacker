using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal sealed class PointerTables
{
    internal Dictionary<FieldDef, Dictionary<int, IMethod>> Tables { get; } = [];
    internal HashSet<MethodDef> Initializers { get; } = [];
    internal HashSet<MethodDef> RecoveredProxies { get; } = [];
    internal HashSet<TypeDef> RecoveredCarriers { get; } = [];

    internal PointerTables(ModuleDefMD module)
    {
        foreach (var method in module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody))
        {
            var instructions = method.Body.Instructions;
            var found = false;
            for (var i = 3; i < instructions.Count; i++)
            {
                if (instructions[i].OpCode.Code != Code.Stelem_I ||
                    instructions[i - 1] is not { OpCode.Code: Code.Ldftn, Operand: IMethod target } ||
                    !instructions[i - 2].IsLdcI4() ||
                    instructions[i - 3] is not { OpCode.Code: Code.Ldsfld, Operand: IField field }) continue;
                var definition = field.ResolveFieldDef();
                if (definition is null || definition.FieldType.FullName != "System.IntPtr[]") continue;
                if (!Tables.TryGetValue(definition, out var entries)) Tables[definition] = entries = [];
                var index = instructions[i - 2].GetLdcI4Value();
                if (index is < 0 or > 65535) throw new InvalidDataException("函数指针表索引超限");
                if (entries.TryGetValue(index, out var existing) && existing.FullName != target.FullName)
                    throw new InvalidDataException("函数指针表存在冲突");
                entries[index] = target;
                found = true;
            }
            if (found && instructions.All(i => i.OpCode.Code is Code.Ldc_I4 or Code.Ldc_I4_S or
                    Code.Ldc_I4_0 or Code.Ldc_I4_1 or Code.Ldc_I4_2 or Code.Ldc_I4_3 or
                    Code.Ldc_I4_4 or Code.Ldc_I4_5 or Code.Ldc_I4_6 or Code.Ldc_I4_7 or
                    Code.Ldc_I4_8 or Code.Newarr or Code.Stsfld or Code.Ldsfld or Code.Ldftn or
                    Code.Stelem_I or Code.Ret or Code.Nop)) Initializers.Add(method);
        }
    }
}
