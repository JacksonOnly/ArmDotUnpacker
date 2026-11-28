using System.Text.RegularExpressions;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static partial class AsyncMetadataRecovery
{
    internal static Dictionary<TypeDef, string> Run(ModuleDefMD module, Dictionary<MethodDef, string>? methodNames = null)
    {
        var names = new Dictionary<TypeDef, string>();
        foreach (var method in module.GetTypes().SelectMany(t => t.Methods))
        {
            var attribute = method.CustomAttributes.FirstOrDefault(a => a.TypeFullName == "System.Runtime.CompilerServices.AsyncStateMachineAttribute");
            if (attribute is null || !method.HasBody || attribute.ConstructorArguments.Count != 1) continue;
            var start = method.Body.Instructions.Select(i => i.Operand).OfType<MethodSpec>()
                .FirstOrDefault(m => m.Method.Name == "Start" && m.GenericInstMethodSig.GenericArguments.Count == 1);
            var state = start?.GenericInstMethodSig.GenericArguments[0].ToTypeDefOrRef()?.ResolveTypeDef();
            if (state is null) continue;
            var original = attribute.ConstructorArguments[0].Value?.ToString() ?? "";
            var match = OriginalMethod().Match(original);
            if (match.Success)
            {
                names[state] = "StateMachine_" + match.Groups[1].Value;
                if (methodNames is not null) methodNames[method] = match.Groups[1].Value;
            }
            var previous = attribute.ConstructorArguments[0];
            attribute.ConstructorArguments[0] = new CAArgument(previous.Type, state.ToTypeSig());
        }
        return names;
    }

    [GeneratedRegex(@"<([^<>]+)>d__\d+")]
    private static partial Regex OriginalMethod();
}
