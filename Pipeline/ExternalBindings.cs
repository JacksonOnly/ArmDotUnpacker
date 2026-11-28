using dnlib.DotNet;

namespace ArmDot.Unpacker.Pipeline;

internal static class ExternalBindings
{
    internal static HashSet<TypeDef> Read(ModuleDefMD module, string input)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        var directory = Path.GetDirectoryName(input)!;
        foreach (var file in Directory.EnumerateFiles(directory).Where(f => Path.GetExtension(f).ToLowerInvariant() is ".dll" or ".exe"))
        {
            if (string.Equals(Path.GetFullPath(file), Path.GetFullPath(input), StringComparison.OrdinalIgnoreCase)) continue;
            try
            {
                using var sibling = ModuleDefMD.Load(file);
                if (sibling.Assembly?.Name == module.Assembly?.Name) continue;
                foreach (var reference in sibling.GetTypeRefs())
                    if (reference.DefinitionAssembly?.Name == module.Assembly?.Name) names.Add(reference.FullName);
            }
            catch (BadImageFormatException) { }
        }
        var result = module.GetTypes().Where(t => names.Contains(t.FullName)).ToHashSet();
        foreach (var type in result.ToArray())
            for (var parent = type.DeclaringType; parent is not null; parent = parent.DeclaringType) result.Add(parent);
        return result;
    }
}
