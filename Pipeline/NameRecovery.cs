using System.Text.RegularExpressions;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static partial class NameRecovery
{
    internal static int Run(ModuleDefMD module, HashSet<MethodDef> restored, Dictionary<TypeDef, string>? hints = null, Dictionary<MethodDef, string>? methodHints = null, HashSet<TypeDef>? bindings = null)
    {
        var renamed = 0;
        var evidence = new NameEvidence(module);
        var names = new Dictionary<string, string>();
        var fieldHints = new Dictionary<FieldDef, string>();
        foreach (var method in module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody))
        {
            var code = method.Body.Instructions;
            for (var index = 1; index < code.Count; index++)
                if (code[index].OpCode.Code == Code.Stsfld && code[index].Operand is IField reference && reference.ResolveFieldDef() is { } field && code[index - 1].OpCode.Code == Code.Ldstr && code[index - 1].Operand is string value)
                {
                    if (value.StartsWith("--", StringComparison.Ordinal) && value.Length < 80) fieldHints[field] = "option" + string.Concat(value[2..].Split('-').Select(word => word.Length == 0 ? "" : char.ToUpperInvariant(word[0]) + word[1..]));
                    else if (value.EndsWith(".exe", StringComparison.OrdinalIgnoreCase) && !value.Contains('\\') && !value.Contains('/')) fieldHints[field] = "programName";
                }
        }
        var operandReferences = module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody).SelectMany(m => m.Body.Instructions)
            .Select(i => i.Operand is MethodSpec specification ? specification.Method : i.Operand).OfType<MemberRef>();
        var overrideReferences = module.GetTypes().SelectMany(t => t.Methods).SelectMany(m => m.Overrides)
            .SelectMany(o => new[] { o.MethodBody, o.MethodDeclaration }).OfType<MemberRef>();
        var references = module.GetMemberRefs().Concat(operandReferences).Concat(overrideReferences).Distinct()
            .Select(r => (Reference: r, Method: r.IsMethodRef ? ResolveMethod(module, r) : null, Field: r.IsFieldRef ? ResolveField(module, r) : null)).ToArray();
        var typeReferences = module.GetTypeRefs().Select(r => (Reference: r, Definition: r.ResolveTypeDef())).Where(p => p.Definition?.Module == module).ToArray();
        var literals = module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody)
            .SelectMany(m => m.Body.Instructions).Where(i => i.OpCode.Code == Code.Ldstr).Select(i => (string)i.Operand).ToHashSet();
        var hasMarkup = module.Resources.Any(r => r.Name.String.EndsWith(".g.resources", StringComparison.OrdinalIgnoreCase));
        if (hasMarkup) return 0;
        foreach (var type in module.GetTypes().Where(t => !t.IsGlobalModuleType))
        {
            if (type.Name == "<PrivateImplementationDetails>" || type.IsExplicitLayout && type.ClassLayout is not null && type.Methods.Count == 0) continue;
            var bound = bindings?.Contains(type) == true;
            var generated = type.CustomAttributes.Any(a => a.TypeFullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute");
            var changedType = restored.Any(m => m.DeclaringType == type);
            if (!bound && !ExternallyVisible(type) && (!type.IsSerializable || generated) && (type == module.EntryPoint?.DeclaringType || Obfuscated(type.Name) || type.Name.String.StartsWith("RecoveredType_", StringComparison.Ordinal) || hints?.ContainsKey(type) == true || evidence.Get(type) is not null))
            {
                var previous = type.ReflectionFullName;
                var name = module.EntryPoint?.DeclaringType == type ? "Program" : hints?.GetValueOrDefault(type) ?? evidence.Get(type) ?? TypeHint(type) ?? "RecoveredType_" + type.MDToken.Rid.ToString("X4");
                if (type.HasGenericParameters) name += "`" + type.GenericParameters.Count;
                type.Name = UniqueTypeName(module, type, name);
                names[previous] = type.ReflectionFullName;
                renamed++;
            }
            foreach (var method in type.Methods)
            {
                if (method.IsConstructor) continue;
                var accessor = type.Properties.Any(p => p.GetMethods.Contains(method) || p.SetMethods.Contains(method)) ||
                    type.Events.Any(e => e.AddMethod == method || e.RemoveMethod == method || e.InvokeMethod == method);
                if (accessor && !Obfuscated(method.Name)) continue;
                if (bound && !method.IsPrivate && !method.IsPublic && !method.IsFamily && !method.IsFamilyOrAssembly) continue;
                var initialize = evidence.Get(method) == "InitializeComponent";
                var inherited = method.Overrides.Select(o => o.MethodDeclaration).FirstOrDefault(d => d.DeclaringType.FullName is "System.ComponentModel.Component" or "System.Windows.Forms.Form");
                if (method != module.EntryPoint && (method.IsVirtual && inherited is null || (method.IsPublic || method.IsFamily || method.IsFamilyOrAssembly) && ExternallyVisible(type) && inherited is null ||
                    !Obfuscated(method.Name) && !method.Name.String.StartsWith("Method_", StringComparison.Ordinal) && !initialize && inherited is null && evidence.Get(method) is null && methodHints?.ContainsKey(method) != true)) continue;
                var name = method == module.EntryPoint ? "Main" : inherited?.Name.String ?? (initialize ? "InitializeComponent" : methodHints?.GetValueOrDefault(method) ?? evidence.Get(method) ?? Hint(method));
                if (name is null) name = "Method_" + method.MDToken.Rid.ToString("X4");
                var used = type.Methods.Where(m => m != method).Select(m => m.Name.String).ToHashSet();
                var unique = name;
                for (var i = 2; used.Contains(unique); i++) unique = name + "_" + i;
                if (method.Name != unique) { method.Name = unique; renamed++; }
                for (var i = 0; i < method.ParamDefs.Count; i++)
                {
                    var parameter = method.ParamDefs[i];
                    if (parameter.Sequence == 0 || !Obfuscated(parameter.Name)) continue;
                    parameter.Name = "arg" + parameter.Sequence;
                    renamed++;
                }
            }
            foreach (var field in type.Fields.Where(f => (f.IsPrivate && (Obfuscated(f.Name) || fieldHints.ContainsKey(f) || evidence.Get(f) is not null) || !ExternallyVisible(type) && Obfuscated(f.Name)) && !f.Name.String.StartsWith("<", StringComparison.Ordinal) && !literals.Contains(f.Name) && (!type.IsSerializable || generated)))
            {
                var property = type.Properties.FirstOrDefault(p => p.GetMethod?.HasBody == true &&
                    p.GetMethod.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldfld && i.Operand is IField reference && reference.ResolveFieldDef() == field));
                if (bound && !field.IsPrivate) continue;
                var candidate = evidence.Get(field) ?? fieldHints.GetValueOrDefault(field) ?? FieldHint(field) ?? (property is null ? "field_" + field.MDToken.Rid.ToString("X4") : "_" + property.Name);
                var unique = candidate;
                for (var i = 2; type.Fields.Any(f => f != field && f.Name == unique); i++) unique = candidate + "_" + i;
                field.Name = unique;
                renamed++;
            }
        }
        foreach (var instruction in module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody).SelectMany(m => m.Body.Instructions))
            if (instruction.OpCode.Code == Code.Ldstr && instruction.Operand is string value && names.TryGetValue(value, out var replacement)) instruction.Operand = replacement;
        foreach (var pair in references)
        {
            if (pair.Method?.Module == module) pair.Reference.Name = pair.Method.Name;
            if (pair.Field?.Module == module) pair.Reference.Name = pair.Field.Name;
        }
        foreach (var pair in typeReferences)
        { pair.Reference.Name = pair.Definition!.Name; pair.Reference.Namespace = pair.Definition.Namespace; }
        return renamed;
    }

    private static MethodDef? ResolveMethod(ModuleDef module, MemberRef reference)
    {
        var resolved = reference.ResolveMethod();
        if (resolved is not null) return resolved;
        var type = reference.DeclaringType?.ResolveTypeDef();
        if (type?.Module != module) return null;
        var matches = type.Methods.Where(m => m.Name == reference.Name && new SigComparer().Equals(m.MethodSig, reference.MethodSig)).ToArray();
        return matches.Length == 1 ? matches[0] : null;
    }

    private static FieldDef? ResolveField(ModuleDef module, MemberRef reference)
    {
        var resolved = reference.ResolveField();
        if (resolved is not null) return resolved;
        var type = reference.DeclaringType?.ResolveTypeDef();
        if (type?.Module != module) return null;
        var matches = type.Fields.Where(f => f.Name == reference.Name && new SigComparer().Equals(f.FieldSig, reference.FieldSig)).ToArray();
        return matches.Length == 1 ? matches[0] : null;
    }

    private static bool ExternallyVisible(TypeDef type) => type.DeclaringType is null ? type.IsPublic : type.IsNestedPublic && ExternallyVisible(type.DeclaringType);

    private static string? TypeHint(TypeDef type)
    {
        var fields = type.Fields.Select(f => f.FieldType.FullName).ToArray();
        if (type.Properties.Any(p => p.PropertySig.RetType.FullName == "System.Resources.ResourceManager")) return "Resources";
        if (type.Methods.Any(m => m.Name == "MoveNext") && type.Interfaces.Any(i => i.Interface.FullName.StartsWith("System.Collections", StringComparison.Ordinal))) return "ArgumentEnumerator";
        if (type.Methods.Any(m => m.Name == "OnError") && type.Methods.Any(m => m.Name == "OnFinished")) return "BuildReporter";
        if (fields.Contains("System.String[]") && fields.Any(f => f.StartsWith("System.Collections.Generic.Stack`1", StringComparison.Ordinal))) return "CommandLineContext";
        if (type.Fields.Any(f => f.IsStatic && f.FieldType.FullName.StartsWith("System.Collections.Generic.Dictionary`2<System.String," + type.FullName, StringComparison.Ordinal))) return "CommandOption";
        if (fields.Count(f => f == "System.String") >= 2 && fields.Count(f => f == "System.Nullable`1<System.Boolean>") >= 2) return "AssemblyOptions";
        if (type.IsNested && type.Fields.Any(f => f.IsStatic && f.FieldType.FullName == type.FullName)) return "DelegateCache";
        if (type.IsNested && fields.Contains("System.Int32") && type.Fields.Any(f => f.FieldType.ToTypeDefOrRef()?.ResolveTypeDef()?.DeclaringType == type.DeclaringType)) return "ArgumentCursor";
        if (type.Methods.Count(m => m.ReturnType.FullName == "System.String") >= 2 && type.Fields.Count == 0) return "ArgumentFileReader";
        if (type.Fields.Count == 0 && type.Methods.Any(m => m.ReturnType.FullName == "System.Collections.Generic.IEnumerable`1<System.String>")) return "ArgumentFileReader";
        if (type.CustomAttributes.Any(a => a.TypeFullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute")) return "DisplayContext";
        return null;
    }

    private static string? FieldHint(FieldDef field)
    {
        var type = field.FieldType.FullName;
        if (field.DeclaringType.Name == "DelegateCache" && type == field.DeclaringType.FullName) return "instance";
        if (type == "System.Threading.EventWaitHandle") return "completionEvent";
        if (type == "System.String[]") return "arguments";
        if (type.StartsWith("System.Collections.Generic.Stack`1", StringComparison.Ordinal)) return "assemblyOptions";
        if (field.DeclaringType.Name == "CommandLineContext" && type == "System.Int32") return "argumentIndex";
        if (field.DeclaringType.Name == "ArgumentCursor" && type == "System.Int32") return "index";
        if (field.DeclaringType.Name == "CommandOption" && type == "System.Boolean") return "requiresValue";
        if (field.DeclaringType.Name == "CommandOption" && type.StartsWith("System.Action`2", StringComparison.Ordinal)) return "apply";
        if (field.DeclaringType.Name == "CommandOption" && field.IsStatic && type.StartsWith("System.Collections.Generic.Dictionary`2", StringComparison.Ordinal)) return "definitions";
        return null;
    }

    private static string UniqueTypeName(ModuleDef module, TypeDef type, string name)
    {
        var siblings = type.DeclaringType?.NestedTypes ?? module.Types;
        var used = siblings.Where(t => t != type && t.Namespace == type.Namespace).Select(t => t.Name.String).ToHashSet();
        var candidate = name;
        for (var i = 2; used.Contains(candidate); i++) candidate = name + "_" + i;
        return candidate;
    }

    private static string? Hint(MethodDef method)
    {
        if (!method.HasBody) return null;
        var calls = method.Body.Instructions.Select(i => i.Operand).OfType<IMethod>().ToArray();
        bool Calls(string type, string name) => calls.Any(m => m.DeclaringType.FullName == type && m.Name == name);
        var literals = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Ldstr).Select(i => (string)i.Operand).ToHashSet();
        if (literals.Contains("ArmDotConsole: a command line tool created to automate protecting assemblies and generating license keys.")) return "PrintHelp";
        if (literals.Any(s => s.StartsWith("ArmDotConsole: a command line tool", StringComparison.Ordinal))) return "PrintHelp";
        if (literals.Any(s => s.Contains("Softanics. All Rights Reserved", StringComparison.Ordinal))) return "PrintBanner";
        if (Calls("System.Threading.WaitHandle", "WaitOne")) return "WaitForCompletion";
        if (Calls("ArmDot.Engine.DataModel.Assembly", ".ctor")) return "CreateAssembly";
        if (Calls("System.Convert", "FromBase64String") && method.ReturnType.FullName == "System.Byte[]") return "ParseBase64Option";
        if (Calls("System.Convert", "FromBase64String") && method.ReturnType.ElementType == ElementType.Void) return "ValidateBase64Option";
        if (calls.Any(m => m.DeclaringType.FullName.StartsWith("System.Collections.Generic.Stack`1", StringComparison.Ordinal) && m.Name == "Peek")) return "GetCurrentOptions";
        if (Calls("System.IO.File", "ReadAllText") || Calls("System.IO.File", "ReadAllLines")) return "ReadArgumentFile";
        if (literals.Contains("System.Security.Cryptography.SHA256Managed") && literals.Contains("ComputeHash")) return "ComputeSha256Base64";
        if (Calls("System.String", "Split") && Calls("System.String", "op_Equality")) return "MatchesHashList";
        if (Calls("System.Net.Dns", "GetHostAddresses")) return "CheckConnectivity";
        if (Calls("System.Windows.Forms.ResourceManager", "GetString")) return "GetResourceText";
        if (calls.Length == 1 && method.Body.Instructions.Count < 16 && Calls("System.Array", "Reverse") && method.ReturnType.ElementType == ElementType.Void) return "ReverseArray";
        if (Calls("System.Console", "ReadLine")) return "ReadInput";
        if (method.Body.Instructions.Any(i => i.OpCode.Code == Code.Xor) && method.ReturnType.FullName == "System.Byte[]") return "XorBytes";
        if (Calls("System.Console", "WriteLine")) return method.MethodSig.Params.FirstOrDefault()?.FullName == "System.Byte[]" ? "WriteBytes" : "WriteText";
        return null;
    }

    private static bool Obfuscated(string name)
    {
        var stem = Regex.Replace(name, @"`\d+$", "");
        if (!Identifier().IsMatch(stem)) return true;
        if (stem.Length < 24) return false;
        var transitions = stem.Zip(stem.Skip(1)).Count(pair => char.IsUpper(pair.First) != char.IsUpper(pair.Second));
        return stem.All(c => !char.IsLetter(c) || char.IsUpper(c)) || stem.Count(char.IsUpper) >= 6 && transitions >= 12;
    }

    [GeneratedRegex("^[A-Za-z_][A-Za-z0-9_]*$")]
    private static partial Regex Identifier();
}
