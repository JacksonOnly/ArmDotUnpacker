using System.Text.RegularExpressions;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal sealed class NameEvidence
{
    private readonly Dictionary<object, HashSet<string>> candidates = [];
    internal string? Get(object member) => candidates.TryGetValue(member, out var names) && names.Count == 1 ? names.Single() : null;

    private void Add(object member, string name)
    {
        if (!Regex.IsMatch(name, "^[A-Za-z_][A-Za-z0-9_]*$")) return;
        if (!candidates.TryGetValue(member, out var names)) candidates[member] = names = [];
        names.Add(name);
    }

    internal NameEvidence(ModuleDef module)
    {
        var methods = module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody).ToArray();
        foreach (var method in methods)
        {
            var code = method.Body.Instructions.Where(i => i.OpCode.Code != Code.Nop).ToArray();
            var stores = Stores(method, code);
            for (var i = 2; i < code.Length; i++)
            {
                if (code[i].OpCode.Code is not (Code.Call or Code.Callvirt) || code[i].Operand is not IMethod call || call.Name != "set_Name" ||
                    !call.DeclaringType.FullName.StartsWith("System.Windows.Forms.", StringComparison.Ordinal) || Origin(method, code, stores, i - 1) is not string name) continue;
                var receiver = Origin(method, code, stores, i - 2);
                if (receiver is FieldDef field && field.Module == module) Add(field, name);
                else if (receiver == method.DeclaringType &&
                    method.DeclaringType.BaseType?.FullName is "System.Windows.Forms.Form" or "System.Windows.Forms.UserControl") Add(method.DeclaringType, name);
            }
        }
        foreach (var method in methods)
        {
            if (method.HasImplMap) Add(method, method.ImplMap.Name);
            var code = method.Body.Instructions.Where(i => i.OpCode.Code != Code.Nop).ToArray();
            var stores = Stores(method, code);
            var calls = code.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt).Select(i => i.Operand).OfType<IMethod>().ToArray();
            if (calls.Any(c => c.Name == "SuspendLayout") && calls.Any(c => c.Name == "ResumeLayout") &&
                code.Any(i => i.OpCode.Code == Code.Newobj && i.Operand is IMethod c && c.DeclaringType.FullName.StartsWith("System.Windows.Forms.", StringComparison.Ordinal))) Add(method, "InitializeComponent");
            for (var i = 4; i < code.Length; i++)
            {
                if (code[i].OpCode.Code is not (Code.Call or Code.Callvirt) || code[i].Operand is not IMethod call || !call.Name.String.StartsWith("add_", StringComparison.Ordinal) ||
                    !call.DeclaringType.FullName.StartsWith("System.Windows.Forms.", StringComparison.Ordinal) ||
                    Origin(method, code, stores, i - 1) is not MethodDef handler || handler.Module != module) continue;
                var receiverIndex = code[i - 1].OpCode.Code == Code.Newobj ? i - 4 : i - 2;
                var source = Origin(method, code, stores, receiverIndex);
                var receiver = source is FieldDef field ? Get(field) : source is TypeDef type ? Get(type) : null;
                if (receiver is not null) Add(handler, receiver + "_" + call.Name.String[4..]);
            }
        }
    }

    private static Dictionary<Local, int[]> Stores(MethodDef method, Instruction[] code) => code.Select((instruction, index) => (instruction, index))
        .Where(p => p.instruction.IsStloc()).GroupBy(p => p.instruction.GetLocal(method.Body.Variables)).ToDictionary(g => g.Key, g => g.Select(p => p.index).ToArray());

    private static object? Origin(MethodDef method, Instruction[] code, Dictionary<Local, int[]> stores, int index, int depth = 0)
    {
        if (index < 0 || index >= code.Length || depth > 16) return null;
        var instruction = code[index];
        if (instruction.OpCode.Code == Code.Ldstr) return instruction.Operand;
        if (instruction.OpCode.Code is Code.Ldfld or Code.Ldsfld && instruction.Operand is IField field) return field.ResolveFieldDef();
        if (instruction.OpCode.Code == Code.Ldftn && instruction.Operand is IMethod called) return called.ResolveMethodDef();
        if (instruction.IsLdarg() && instruction.GetParameter(method.Parameters).IsHiddenThisParameter) return method.DeclaringType;
        if (instruction.OpCode.Code == Code.Castclass) return Origin(method, code, stores, index - 1, depth + 1);
        if (instruction.OpCode.Code == Code.Newobj && instruction.Operand is IMethod constructor && constructor.MethodSig.Params.Count == 2 &&
            constructor.MethodSig.Params[1].FullName == "System.IntPtr" && index > 0 && code[index - 1].OpCode.Code == Code.Ldftn)
            return Origin(method, code, stores, index - 1, depth + 1);
        if (instruction.IsLdloc() && stores.TryGetValue(instruction.GetLocal(method.Body.Variables), out var writes) && writes.Length == 1 && writes[0] < index)
            return Origin(method, code, stores, writes[0] - 1, depth + 1);
        return null;
    }
}
