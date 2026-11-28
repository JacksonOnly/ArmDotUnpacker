using ArmDot.Unpacker.Engine;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class ArtifactCleanup
{
    internal static int Run(ModuleDefMD module, PointerTables tables, HashSet<MethodDef> restored)
    {
        var removed = 0;
        var candidates = tables.Tables.Values.SelectMany(t => t.Values).Select(m => m.ResolveMethodDef())
            .Where(m => m is not null && m.Module == module && !restored.Contains(m)).Cast<MethodDef>().ToHashSet();
        candidates.UnionWith(tables.Initializers);
        candidates.UnionWith(tables.RecoveredProxies);
        foreach (var method in Methods(module).Where(m => m.HasBody))
        {
            var changed = false;
            foreach (var instruction in method.Body.Instructions)
                if (instruction.OpCode.Code == Code.Call && instruction.Operand is IMethod target &&
                    target.ResolveMethodDef() is { } definition && tables.Initializers.Contains(definition))
                { instruction.OpCode = OpCodes.Nop; instruction.Operand = null; changed = true; }
            if (changed || restored.Contains(method)) BodyCleanup.Run(method);
        }
        removed += StartupGuardCleanup.Run(module, restored);
        for (var round = 0; round < 16; round++)
        {
            var references = Methods(module).Where(m => m.HasBody).SelectMany(m => m.Body.Instructions)
                .Select(i => (i.Operand as IMethod)?.ResolveMethodDef()).OfType<MethodDef>().ToHashSet();
            var deleted = 0;
            foreach (var candidate in candidates.Where(m => m.DeclaringType is not null && !references.Contains(m)).ToArray())
            {
                if (candidate.IsPublic || candidate.IsFamily || candidate.IsFamilyOrAssembly) continue;
                candidate.DeclaringType.Methods.Remove(candidate); candidates.Remove(candidate); removed++; deleted++;
            }
            if (deleted == 0) break;
        }
        foreach (var type in module.GetTypes().ToArray())
        {
            var initializer = type.FindStaticConstructor();
            if (initializer is not null && !restored.Contains(initializer) && initializer.HasBody && initializer.Body.Instructions.All(i => i.OpCode.Code is Code.Ret or Code.Nop))
            { type.Methods.Remove(initializer); removed++; }
        }
        foreach (var type in tables.RecoveredCarriers.Where(t => !Referenced(module, t)).ToArray())
        {
            if (type.DeclaringType is null) module.Types.Remove(type); else type.DeclaringType.NestedTypes.Remove(type);
            removed += 1 + type.Methods.Count + type.Fields.Count;
        }
        var fieldsRead = Methods(module).Where(m => m.HasBody).SelectMany(m => m.Body.Instructions)
            .Select(i => (i.Operand as IField)?.ResolveFieldDef()).OfType<FieldDef>().ToHashSet();
        foreach (var type in module.GetTypes().ToArray())
            foreach (var field in type.Fields.ToArray())
            {
                if (fieldsRead.Contains(field) || !type.IsGlobalModuleType && (field.IsPublic || field.IsFamily || field.IsFamilyOrAssembly)) continue;
                if (tables.Tables.ContainsKey(field) || field.HasFieldRVA || type.IsGlobalModuleType || type.Methods.Count == 0 && field.IsStatic)
                { type.Fields.Remove(field); removed++; }
            }
        foreach (var type in module.GetTypes().Where(t => !t.IsGlobalModuleType && !t.IsPublic && !t.IsNestedPublic && t.Methods.Count == 0 && t.Fields.Count == 0 && t.Properties.Count == 0 && t.Events.Count == 0 && t.CustomAttributes.Count == 0).Reverse().ToArray())
        {
            if (Referenced(module, type)) continue;
            if (type.DeclaringType is null) module.Types.Remove(type);
            else type.DeclaringType.NestedTypes.Remove(type);
            removed++;
        }
        foreach (var type in module.GetTypes().Where(t => !t.IsGlobalModuleType && !t.IsPublic && !t.IsNestedPublic && t.Fields.Count == 0 && t.Properties.Count == 0 && t.Events.Count == 0 && t.CustomAttributes.Count == 0 && t.Methods.Count == 1).ToArray())
        {
            var constructor = type.Methods[0];
            if (!restored.Contains(constructor) || !constructor.IsInstanceConstructor || !constructor.HasBody || constructor.Body.Instructions.Count > 4 ||
                constructor.Body.Instructions.Any(i => i.OpCode.Code is not Code.Ldarg and not Code.Ldarg_0 and not Code.Call and not Code.Ret) || Referenced(module, type)) continue;
            if (type.DeclaringType is null) module.Types.Remove(type); else type.DeclaringType.NestedTypes.Remove(type);
            removed += 2;
        }
        var residual = Methods(module).Where(m => m.HasBody && m.Body.Instructions.Any(i =>
                i.Operand is IField f && f.ResolveFieldDef() is { } definition && tables.Tables.ContainsKey(definition))).ToArray();
        if (residual.Length > 0) throw new InvalidDataException("函数指针表残留：" + string.Join("，", residual.Take(4).Select(m => m.MDToken.ToString())));
        return removed;
    }

    private static IEnumerable<MethodDef> Methods(ModuleDef module) => module.GetTypes().SelectMany(t => t.Methods);

    private static bool Referenced(ModuleDef module, TypeDef type)
    {
        bool Contains(string? text) => text is not null && text.Contains(type.FullName, StringComparison.Ordinal);
        foreach (var owner in module.GetTypes().Where(t => t != type))
        {
            if (Contains(owner.BaseType?.FullName) || owner.Interfaces.Any(i => Contains(i.Interface.FullName)) || owner.Fields.Any(f => Contains(f.FieldType.FullName))) return true;
            foreach (var method in owner.Methods)
            {
                if (Contains(method.MethodSig.ToString())) return true;
                if (method.HasBody && (method.Body.Variables.Any(v => Contains(v.Type.FullName)) ||
                    method.Body.Instructions.Any(i => Contains(i.Operand?.ToString())))) return true;
            }
        }
        return module.CustomAttributes.Concat(module.Assembly?.CustomAttributes ?? []).Any(a => Contains(a.TypeFullName));
    }
}

