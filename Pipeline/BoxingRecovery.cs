using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class BoxingRecovery
{
    internal static void Run(MethodDef method)
    {
        if (!method.HasBody || method.ReturnType is ByRefSig or PtrSig) return;
        var body = method.Body;
        body.SimplifyMacros(method.Parameters);
        var code = body.Instructions;
        var anchors = code.SelectMany(i => i.Operand is Instruction target ? [target] : i.Operand is IList<Instruction> targets ? targets : []).ToHashSet();
        foreach (var handler in body.ExceptionHandlers)
            foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart })
                if (boundary is not null) anchors.Add(boundary);
        foreach (var local in body.Variables.Where(v => v.Type.ElementType == ElementType.Object).ToArray())
        {
            var accesses = code.Select((instruction, index) => (instruction, index)).Where(p => p.instruction.Operand == local).ToArray();
            var stores = accesses.Where(p => p.instruction.IsStloc()).ToArray();
            if (stores.Length == 0 || stores.Any(p => p.index == 0 || anchors.Contains(p.instruction))) continue;
            var box = code[stores[0].index - 1];
            if (box.OpCode.Code != Code.Box || box.Operand is not ITypeDefOrRef type) continue;
            if (stores.Any(p => code[p.index - 1].OpCode.Code != Code.Box || code[p.index - 1].Operand is not ITypeDefOrRef other || !new SigComparer().Equals(type, other))) continue;
            var loads = accesses.Where(p => p.instruction.IsLdloc()).ToArray();
            if (accesses.Length != loads.Length + stores.Length || loads.Length == 0 || loads.Any(p => p.index + 1 >= code.Count ||
                    code[p.index + 1].OpCode.Code is not Code.Unbox and not Code.Unbox_Any || code[p.index + 1].Operand is not ITypeDefOrRef unboxed ||
                    !new SigComparer().Equals(type, unboxed) || anchors.Contains(code[p.index + 1]))) continue;
            var prefixDominates = stores.Length == 1 && !body.HasExceptionHandlers &&
                !code.Take(stores[0].index).Any(i => i.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw) && loads.All(p => p.index > stores[0].index);
            if (!prefixDominates)
            {
                var assigned = false; var valid = true;
                foreach (var instruction in code)
                {
                    if (anchors.Contains(instruction)) assigned = false;
                    if (instruction.Operand == local && instruction.IsStloc()) assigned = true;
                    if (instruction.Operand == local && instruction.IsLdloc() && !assigned) { valid = false; break; }
                    if (instruction.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch or FlowControl.Return or FlowControl.Throw) assigned = false;
                }
                if (!valid) continue;
            }
            local.Type = ValueType(type, method.Module);
            foreach (var (_, index) in stores) { code[index - 1].OpCode = OpCodes.Nop; code[index - 1].Operand = null; }
            foreach (var (instruction, index) in loads)
            {
                if (code[index + 1].OpCode.Code == Code.Unbox) instruction.OpCode = OpCodes.Ldloca;
                code[index + 1].OpCode = OpCodes.Nop; code[index + 1].Operand = null;
            }
        }
        for (var index = 0; index + 1 < code.Count; index++)
        {
            var box = code[index]; var unbox = code[index + 1];
            if (box.OpCode.Code != Code.Box || box.Operand is not ITypeDefOrRef type || unbox.OpCode.Code is not Code.Unbox and not Code.Unbox_Any ||
                unbox.Operand is not ITypeDefOrRef target || !new SigComparer().Equals(type, target) || anchors.Contains(unbox)) continue;
            if (unbox.OpCode.Code == Code.Unbox_Any)
            { box.OpCode = unbox.OpCode = OpCodes.Nop; box.Operand = unbox.Operand = null; continue; }
            var local = new Local(ValueType(type, method.Module)); body.Variables.Add(local);
            box.OpCode = OpCodes.Stloc; box.Operand = local;
            unbox.OpCode = OpCodes.Ldloca; unbox.Operand = local;
        }
        BodyCleanup.Run(method);
    }

    private static TypeSig ValueType(ITypeDefOrRef type, ModuleDef module) =>
        type is TypeSpec specification ? specification.TypeSig : (TypeSig?)module.CorLibTypes.GetCorLibTypeSig(type) ?? new ValueTypeSig(type);
}
