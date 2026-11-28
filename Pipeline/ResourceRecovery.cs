using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class ResourceRecovery
{
    internal static int Run(ModuleDefMD module)
    {
        var removed = 0;
        foreach (var handler in module.GlobalType.Methods.Where(m => m.HasBody && m.MethodSig.Params.Count == 2 && m.MethodSig.Params[1].FullName == "System.ResolveEventArgs").ToArray())
        {
            var code = handler.Body.Instructions;
            if (!code.Any(i => i.Operand is IMethod target && target.DeclaringType.FullName == "System.AppDomain" && target.Name == "Load")) continue;
            var field = code.Where(i => i.OpCode.Code == Code.Ldsflda).Select(i => (i.Operand as IField)?.ResolveFieldDef()).FirstOrDefault(f => f?.InitialValue is { Length: > 0 });
            if (field?.InitialValue is not { } bytes) continue;
            var keys = code.Select((i, n) => (i, n)).Where(p => p.i.OpCode.Code == Code.Xor && p.n > 0 && code[p.n - 1].IsLdcI4()).Select(p => code[p.n - 1].GetLdcI4Value()).Distinct().ToArray();
            if (keys.Length != 1) throw new NotSupportedException("资源异或密钥未确定");
            var decoded = bytes.Select(b => (byte)(b ^ keys[0])).ToArray();
            using var payload = ModuleDefMD.Load(decoded);
            if (payload.GetTypes().Any(t => t.Methods.Count > 0)) throw new NotSupportedException("资源载荷含可执行代码");
            foreach (var resource in payload.Resources.OfType<EmbeddedResource>())
            {
                var data = resource.CreateReader().ToArray();
                if (module.Resources.FirstOrDefault(r => r.Name == resource.Name) is { } existing)
                {
                    if (existing is not EmbeddedResource embedded || !embedded.CreateReader().ToArray().SequenceEqual(data)) throw new InvalidDataException("资源名称冲突");
                }
                else module.Resources.Add(new EmbeddedResource(resource.Name, data, resource.Attributes));
            }
            var registrations = module.GlobalType.Methods.Where(m => m != handler && m.HasBody &&
                m.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldftn && i.Operand is IMethod target && target.ResolveMethodDef() == handler) &&
                m.Body.Instructions.Any(i => i.Operand is IMethod target && target.DeclaringType.FullName == "System.AppDomain" && target.Name == "add_ResourceResolve")).ToArray();
            if (registrations.Any(m => m.Body.Instructions.Count > 10)) throw new NotSupportedException("资源注册含额外逻辑");
            foreach (var method in module.GetTypes().SelectMany(t => t.Methods).Where(m => m.HasBody))
                foreach (var instruction in method.Body.Instructions)
                    if (instruction.OpCode.Code == Code.Call && instruction.Operand is IMethod target && registrations.Contains(target.ResolveMethodDef()))
                    { instruction.OpCode = OpCodes.Nop; instruction.Operand = null; }
            foreach (var registration in registrations) { module.GlobalType.Methods.Remove(registration); removed++; }
            module.GlobalType.Methods.Remove(handler); removed++;
        }
        return removed;
    }
}
