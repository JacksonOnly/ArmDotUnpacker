using System.Collections.Immutable;
using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal abstract record Value;
internal sealed record Number(long Data) : Value;
internal sealed record Real(double Data, bool Single) : Value;
internal sealed record Boxed(int Id, Value Content, TypeSig Type) : Value;
internal sealed record TypeHandle(ITypeDefOrRef Type) : Value;
internal sealed record KnownType(ITypeDefOrRef Type) : Value;
internal sealed record Carrier(TypeDef Type, ImmutableDictionary<FieldDef, Value> Fields) : Value;
internal sealed record Text(string Data) : Value;
internal sealed record Null : Value;
internal sealed record Runtime(Local Slot, bool Boolean = false) : Value;
internal sealed record Argument(Parameter Parameter) : Value;
internal sealed record Function(IMethod Method) : Value;
internal sealed record Buffer(int Id, TypeSig Element, int Length, byte[]? Data = null, bool Mutable = false, bool Virtual = false) : Value;
internal sealed record Pointer(Value Base, Value Offset) : Value;
internal sealed record LocalPointer(int Index) : Value;
internal sealed record LocalAddress(Local Slot) : Value;
internal sealed record Choice(Value Condition, Value Yes, Value No) : Value;
internal sealed record Deferred(OpCode Code, Value Left, Value Right) : Value;

internal sealed class MachineState
{
    internal int Position;
    internal Value[] Locals = [];
    internal List<Value> Stack = [];
    internal ImmutableDictionary<(int, long), Value> Memory = ImmutableDictionary<(int, long), Value>.Empty;
    internal ImmutableDictionary<int, Runtime> Materialized = ImmutableDictionary<int, Runtime>.Empty;
    internal ImmutableDictionary<int, Runtime> Boxes = ImmutableDictionary<int, Runtime>.Empty;
    internal bool Started;
    internal bool Entered;
    internal int NativeRegion;

    internal MachineState Clone() => new()
    {
        Position = Position,
        Locals = (Value[])Locals.Clone(),
        Stack = [.. Stack],
        Memory = Memory,
        Materialized = Materialized,
        Boxes = Boxes,
        Started = Started,
        Entered = Entered,
        NativeRegion = NativeRegion
    };

    internal Value Pop()
    {
        if (Stack.Count == 0) throw new InvalidDataException("求值栈为空");
        var value = Stack[^1];
        Stack.RemoveAt(Stack.Count - 1);
        return value;
    }
}

internal sealed class FragmentConfiguration
{
    internal Dictionary<int, Local> Physical = [];
    internal Dictionary<int, Value> Initial = [];
    internal HashSet<int> Controls = [];
    internal required Action<CilBody, MachineState, Value?> Complete;
    internal required IList<Local> Shared;
    internal Instruction? Entry;
    internal NativeLiveness? Liveness;
}

