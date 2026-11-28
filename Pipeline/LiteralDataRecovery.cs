using System.Security.Cryptography;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Pipeline;

internal static class LiteralDataRecovery
{
    private sealed record Number(long Bits, bool Wide);

    internal static void Run(ModuleDefMD module, IEnumerable<MethodDef> methods)
    {
        var fields = new Dictionary<string, FieldDef>();
        TypeDef? container = null;
        var sizes = new Dictionary<int, TypeDef>();
        var initialize = new MemberRefUser(module, "InitializeArray", MethodSig.CreateStatic(module.CorLibTypes.Void, module.CorLibTypes.GetTypeRef("System", "Array").ToTypeSig(), new ValueTypeSig(module.CorLibTypes.GetTypeRef("System", "RuntimeFieldHandle"))), module.CorLibTypes.GetTypeRef("System.Runtime.CompilerServices", "RuntimeHelpers"));
        foreach (var method in methods.Where(m => m.DeclaringType?.Module == module && m.HasBody).ToArray())
        {
            method.Body.SimplifyMacros(method.Parameters);
            var code = method.Body.Instructions;
            var anchors = code.SelectMany(i => i.Operand is Instruction target ? new[] { target } : i.Operand is IList<Instruction> targets ? targets : []).ToHashSet();
            foreach (var handler in method.Body.ExceptionHandlers)
                foreach (var boundary in new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart }) if (boundary is not null) anchors.Add(boundary);
            var remove = new HashSet<Instruction>();
            var insert = new Dictionary<Instruction, Instruction[]>();
            for (var n = 1; n + 1 < code.Count; n++)
            {
                if (code[n].OpCode.Code != Code.Newarr || !code[n - 1].IsLdcI4() || !code[n + 1].IsStloc() || code[n].Operand is not ITypeDefOrRef element) continue;
                var type = module.CorLibTypes.GetCorLibTypeSig(element) ?? element.ToTypeSig(); var size = Size(type);
                var length = code[n - 1].GetLdcI4Value();
                if (size == 0 || length is < 4 or > 65536) continue;
                var data = new byte[length * size];
                var aliases = new HashSet<Local> { code[n + 1].GetLocal(method.Body.Variables) };
                var constants = new Dictionary<Local, Number>();
                var writes = new List<Instruction[]>();
                var cursor = n + 2;
                while (cursor < Math.Min(code.Count, n + 8192))
                {
                    if (anchors.Contains(code[cursor])) break;
                    if (code[cursor].OpCode.Code == Code.Nop) { cursor++; continue; }
                    if (code[cursor].IsLdloc() && aliases.Contains(code[cursor].GetLocal(method.Body.Variables)))
                    {
                        var start = cursor; var index = cursor + 1;
                        if (index < code.Count && code[index].IsStloc()) { aliases.Add(code[index].GetLocal(method.Body.Variables)); cursor = index + 1; continue; }
                        if (!Read(code, ref index, constants, out var subscript) || subscript.Bits < 0 || subscript.Bits >= length) break;
                        var address = index < code.Count && code[index].OpCode.Code == Code.Ldelema && code[index].Operand is ITypeDefOrRef pointed && pointed.FullName == type.FullName;
                        if (address) index++;
                        if (!Read(code, ref index, constants, out var value) || index >= code.Count) break;
                        var store = code[index];
                        if (!Store(store, size, address)) break;
                        var part = code.Skip(start).Take(index - start + 1).ToArray();
                        if (part.Skip(1).Any(anchors.Contains)) break;
                        var offset = (int)subscript.Bits * size;
                        for (var b = 0; b < size; b++) data[offset + b] = (byte)((ulong)value.Bits >> (b * 8));
                        writes.Add(part); cursor = index + 1; continue;
                    }
                    var end = cursor;
                    if (Read(code, ref end, constants, out var constant) && end < code.Count && code[end].IsStloc() && !aliases.Contains(code[end].GetLocal(method.Body.Variables)) && !code.Skip(cursor + 1).Take(end - cursor).Any(anchors.Contains))
                    { constants[code[end].GetLocal(method.Body.Variables)] = constant; cursor = end + 1; continue; }
                    break;
                }
                if (writes.Count < 4 || writes.Sum(w => w.Length) < 24) continue;
                var hash = Convert.ToHexString(SHA256.HashData(data));
                if (!fields.TryGetValue(hash, out var field))
                {
                    if (container is null)
                    {
                        container = module.Types.FirstOrDefault(t => t.Name == "<PrivateImplementationDetails>" && t.IsSealed && t.IsAbstract);
                        if (container is null)
                        {
                            container = new TypeDefUser("", "<PrivateImplementationDetails>", module.CorLibTypes.Object.TypeDefOrRef) { Attributes = TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.Abstract | TypeAttributes.BeforeFieldInit };
                            module.Types.Add(container);
                        }
                    }
                    if (!sizes.TryGetValue(data.Length, out var storage))
                    {
                        storage = container.NestedTypes.FirstOrDefault(t => t.IsExplicitLayout && t.ClassLayout?.ClassSize == data.Length);
                        if (storage is null)
                        {
                            storage = new TypeDefUser("", "__StaticArrayInitTypeSize=" + data.Length, module.CorLibTypes.GetTypeRef("System", "ValueType")) { Attributes = TypeAttributes.NestedPrivate | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout, ClassLayout = new ClassLayoutUser(1, (uint)data.Length) };
                            container.NestedTypes.Add(storage);
                        }
                        sizes[data.Length] = storage;
                    }
                    field = new FieldDefUser(hash, new FieldSig(new ValueTypeSig(storage)), FieldAttributes.Assembly | FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRVA) { InitialValue = data };
                    container.Fields.Add(field); fields[hash] = field;
                }
                insert[code[n]] = [Instruction.Create(OpCodes.Dup), Instruction.Create(OpCodes.Ldtoken, field), Instruction.Create(OpCodes.Call, initialize)];
                foreach (var write in writes) remove.UnionWith(write);
            }
            if (insert.Count == 0) continue;
            var original = code.ToArray(); code.Clear();
            foreach (var instruction in original)
            {
                if (remove.Contains(instruction)) continue;
                code.Add(instruction);
                if (insert.TryGetValue(instruction, out var extra)) foreach (var added in extra) code.Add(added);
            }
            BodyCleanup.Run(method);
        }
    }

    private static bool Read(IList<Instruction> code, ref int index, Dictionary<Local, Number> constants, out Number value)
    {
        value = new Number(0, false);
        if (index >= code.Count) return false;
        var instruction = code[index++];
        if (instruction.IsLdcI4()) value = new Number(instruction.GetLdcI4Value(), false);
        else if (instruction.OpCode.Code == Code.Ldc_I8) value = new Number((long)instruction.Operand, true);
        else if (instruction.IsLdloc() && instruction.Operand is Local local && constants.TryGetValue(local, out var known)) value = known;
        else return false;
        while (index < code.Count)
        {
            var next = code[index].OpCode.Code;
            if (next == Code.Conv_I8) value = new Number(value.Wide ? value.Bits : (int)value.Bits, true);
            else if (next == Code.Conv_U8) value = new Number(value.Wide ? value.Bits : (uint)value.Bits, true);
            else if (next is Code.Conv_I4 or Code.Conv_U4) value = new Number((int)value.Bits, false);
            else if (next is Code.Conv_I1 or Code.Conv_U1) value = new Number(next == Code.Conv_I1 ? (sbyte)value.Bits : (byte)value.Bits, false);
            else if (next is Code.Conv_I2 or Code.Conv_U2) value = new Number(next == Code.Conv_I2 ? (short)value.Bits : (ushort)value.Bits, false);
            else break;
            index++;
        }
        return true;
    }

    private static int Size(TypeSig type) => type.ElementType switch { ElementType.I1 or ElementType.U1 => 1, ElementType.I2 or ElementType.U2 or ElementType.Char => 2, ElementType.I4 or ElementType.U4 => 4, ElementType.I8 or ElementType.U8 => 8, _ => 0 };
    private static bool Store(Instruction instruction, int size, bool address) => (address, size) switch
    {
        (true, 1) => instruction.OpCode.Code == Code.Stind_I1,
        (true, 2) => instruction.OpCode.Code == Code.Stind_I2,
        (true, 4) => instruction.OpCode.Code == Code.Stind_I4,
        (true, 8) => instruction.OpCode.Code == Code.Stind_I8,
        (false, 1) => instruction.OpCode.Code == Code.Stelem_I1,
        (false, 2) => instruction.OpCode.Code == Code.Stelem_I2,
        (false, 4) => instruction.OpCode.Code == Code.Stelem_I4,
        (false, 8) => instruction.OpCode.Code == Code.Stelem_I8,
        _ => false
    };
}
