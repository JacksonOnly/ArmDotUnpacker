using ArmDot.Unpacker.Engine;
using ArmDot.Unpacker.IO;
using dnlib.DotNet;
using dnlib.DotNet.Emit;
using dnlib.DotNet.Writer;

namespace ArmDot.Unpacker.Pipeline;

internal sealed record RecoveryResult(int Restored, int Removed, int Renamed, bool DelaySigned);

internal static class RecoveryPipeline
{
    internal static RecoveryResult Run(string input, string output)
    {
        using var module = ModuleDefMD.Load(input);
        if (!module.IsILOnly) throw new NotSupportedException("暂不支持混合模式程序集");
        var signed = module.IsStrongNameSigned;
        var executable = module.EntryPoint is not null;
        var bindings = ExternalBindings.Read(module, input);
        var tables = new PointerTables(module);
        var methods = module.GetTypes().SelectMany(t => t.Methods).ToArray();
        var flowMethods = methods.Where(m => FlowRecovery.Matches(m, tables)).ToHashSet();
        var protectedMethods = methods.Where(m => IsVirtualized(m) && !flowMethods.Contains(m)).ToArray();
        if (protectedMethods.Length == 0 && flowMethods.Count == 0) throw new NotSupportedException("未识别到支持的 ArmDot 虚拟机");
        var restored = new Dictionary<MethodDef, CilBody>();
        foreach (var method in protectedMethods)
            restored[method] = new Specializer(module, method, tables).Restore();
        foreach (var method in flowMethods)
            restored[method] = FlowRecovery.Restore(module, method, tables);
        foreach (var pair in restored) pair.Key.Body = pair.Value;
        foreach (var method in restored.Keys) LiteralArrayRecovery.Run(method);
        var removed = ResourceRecovery.Run(module);
        removed += ArtifactCleanup.Run(module, tables, restored.Keys.ToHashSet());
        foreach (var method in restored.Keys) BoxingRecovery.Run(method);
        LiteralDataRecovery.Run(module, restored.Keys);
        RepeatedBlockRecovery.Run(module, restored.Keys.ToHashSet());
        var methodNames = new Dictionary<MethodDef, string>();
        var asyncNames = AsyncMetadataRecovery.Run(module, methodNames);
        var renamed = NameRecovery.Run(module, restored.Keys.ToHashSet(), asyncNames, methodNames, bindings);
        OutputValidation.Run(module, executable);
        var directory = Path.GetDirectoryName(output)!;
        Directory.CreateDirectory(directory);
        using var publisher = new OutputPublisher(input, output);
        publisher.Prepare(module);
        var temporary = Path.Combine(directory, "." + Guid.NewGuid().ToString("N") + ".tmp");
        try
        {
            var options = new ModuleWriterOptions(module);
            if (signed)
            {
                options.DelaySign = true;
                options.StrongNamePublicKey = new StrongNamePublicKey(module.Assembly.PublicKey.Data);
            }
            module.Write(temporary, options);
            using (var verify = ModuleDefMD.Load(temporary))
                OutputValidation.Run(verify, executable);
            publisher.Publish(temporary);
            return new RecoveryResult(restored.Count, removed, renamed, signed);
        }
        finally { if (File.Exists(temporary)) File.Delete(temporary); }
    }

    internal static bool IsVirtualized(MethodDef method)
    {
        if (!method.HasBody || method.Body.Instructions.Count <= 60) return false;
        var code = method.Body.Instructions;
        if (!code.Any(i => i.OpCode.Code == Code.Ldsflda && i.Operand is IField f && f.ResolveFieldDef() is { HasFieldRVA: true })) return false;
        for (var i = 0; i + 4 < code.Count; i++)
            if (code[i].OpCode.Code is Code.Ldloca or Code.Ldloca_S &&
                code[i + 1].OpCode.Code == Code.Dup && code[i + 2].IsLdcI4() && code[i + 2].GetLdcI4Value() == 1 &&
                code[i + 3].OpCode.Code == Code.Stind_I4 && code[i + 4].OpCode.Code == Code.Ldind_I1)
                return true;
        return false;
    }
}


