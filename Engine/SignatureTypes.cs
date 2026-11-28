using dnlib.DotNet;

namespace ArmDot.Unpacker.Engine;

internal static class SignatureTypes
{
    internal static TypeSig Resolve(TypeSig signature, IMethod method)
    {
        var declaring = method.DeclaringType is TypeSpec { TypeSig: GenericInstSig generic } ? generic.GenericArguments : null;
        var arguments = (method as MethodSpec)?.GenericInstMethodSig.GenericArguments;
        TypeSig Visit(TypeSig type) => type switch
        {
            GenericVar variable when declaring is not null && variable.Number < declaring.Count => declaring[(int)variable.Number],
            GenericMVar variable when arguments is not null && variable.Number < arguments.Count => arguments[(int)variable.Number],
            GenericInstSig instance => new GenericInstSig(instance.GenericType, instance.GenericArguments.Select(Visit).ToArray()),
            ByRefSig reference => new ByRefSig(Visit(reference.Next)),
            PtrSig pointer => new PtrSig(Visit(pointer.Next)),
            SZArraySig array => new SZArraySig(Visit(array.Next)),
            PinnedSig pinned => new PinnedSig(Visit(pinned.Next)),
            _ => type
        };
        return Visit(signature);
    }
}
