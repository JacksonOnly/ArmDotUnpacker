using dnlib.DotNet;
using dnlib.DotNet.Emit;

namespace ArmDot.Unpacker.Engine;

internal static class ExceptionBodyLayout
{
    private sealed class Region
    {
        internal required HashSet<int> States;
        internal bool Try;
        internal RecoveredCatch? Handler;
        internal Region? Parent;
        internal List<Region> Children = [];
        internal Instruction Entry = Instruction.Create(OpCodes.Nop);
        internal Instruction Start = Instruction.Create(OpCodes.Nop);
        internal Instruction End = Instruction.Create(OpCodes.Nop);
        internal Dictionary<int, Instruction> Portals = [];
        internal Local? Route;
        internal int First => States.Min();
    }

    internal static void Assemble(MethodDef host, CilBody body, IList<Local> shared, Local? result, Local? exception, Dictionary<int, Instruction> labels, Dictionary<int, CilBody> fragments, List<RecoveredCatch> handlers, List<(int Source, int? Destination, Instruction Instruction)> edges, int first)
    {
        var root = new Region { States = fragments.Keys.ToHashSet() };
        var regions = new List<Region>();
        var clauses = new List<(Region Try, Region Handler, RecoveredCatch Clause)>();
        Region Get(HashSet<int> states, bool isTry, RecoveredCatch? handler)
        {
            if (states.Count == 0) throw new InvalidDataException("异常区没有可达代码");
            var found = regions.FirstOrDefault(r => r.Try == isTry && r.States.SetEquals(states));
            if (found is not null)
            {
                if (!isTry && (found.Handler!.Kind != handler!.Kind || found.Handler.Type?.FullName != handler.Type?.FullName)) throw new InvalidDataException("异常处理器重叠");
                return found;
            }
            var region = new Region { States = states, Try = isTry, Handler = handler };
            regions.Add(region); return region;
        }
        foreach (var group in handlers.GroupBy(h => (h.HandlerStart, h.HandlerEnd, h.Kind, Type: h.Type?.FullName)))
        {
            var clause = group.First();
            var tryStates = fragments.Keys.Where(s => group.Any(h => s >= h.TryStart && s < h.TryEnd)).ToHashSet();
            var handlerStates = fragments.Keys.Where(clause.Contains).ToHashSet();
            clauses.Add((Get(tryStates, true, null), Get(handlerStates, false, clause), clause));
        }
        foreach (var region in regions)
        {
            foreach (var other in regions.Where(r => r != region && r.States.Overlaps(region.States)))
                if (!region.States.IsSubsetOf(other.States) && !other.States.IsSubsetOf(region.States)) throw new NotSupportedException("异常区交叉重叠");
            region.Parent = regions.Where(r => r != region && region.States.IsSubsetOf(r.States) && (r.States.Count > region.States.Count || region.Try && !r.Try))
                .OrderBy(r => r.States.Count).ThenBy(r => r.Try ? 0 : 1).FirstOrDefault() ?? root;
            region.Parent.Children.Add(region);
        }
        var exit = Instruction.Create(OpCodes.Nop);
        var pendingPortals = new Queue<(Region Region, int Destination)>();
        Instruction Portal(Region region, int destination)
        {
            if (!region.Portals.TryGetValue(destination, out var portal))
            {
                region.Portals[destination] = portal = Instruction.Create(OpCodes.Nop);
                pendingPortals.Enqueue((region, destination));
            }
            return portal;
        }
        Instruction Within(Region region, int destination)
        {
            var child = region.Children.FirstOrDefault(c => c.States.Contains(destination));
            if (child is null) return labels[destination];
            if (!child.Try) throw new InvalidDataException("跳转非法进入异常处理器");
            return Portal(child, destination);
        }
        Instruction Destination(int? source, int destination)
        {
            var entered = regions.Where(r => r.States.Contains(destination) && (source is null || !r.States.Contains(source.Value))).OrderByDescending(r => r.States.Count).ThenBy(r => r.Try ? 1 : 0).ToArray();
            if (entered.Length == 0) return labels[destination];
            var outer = entered[0];
            if (!outer.Try) throw new InvalidDataException($"跳转非法进入异常区：{source?.ToString() ?? "入口"}->{destination}，区域 {outer.First}");
            return Portal(outer, destination);
        }
        var initial = Destination(null, first);
        foreach (var edge in edges) if (edge.Destination is int destination) edge.Instruction.Operand = Destination(edge.Source, destination);
        foreach (var region in regions.Where(r => !r.Try && r.Handler?.Entry is not null)) Within(region, region.Handler!.Entry!.Value);
        while (pendingPortals.TryDequeue(out var portal)) Within(portal.Region, portal.Destination);
        foreach (var region in regions.Where(r => r.Portals.Count > 1))
        { region.Route = new Local(host.Module.CorLibTypes.Int32); body.Variables.Add(region.Route); }
        body.Instructions.Add(Instruction.Create(OpCodes.Br, initial));
        void EmitState(int state)
        {
            body.Instructions.Add(labels[state]);
            var fragment = fragments[state];
            foreach (var local in fragment.Variables) if (!body.Variables.Contains(local)) body.Variables.Add(local);
            foreach (var instruction in fragment.Instructions)
            {
                if (instruction.Operand is Parameter parameter) instruction.Operand = host.Parameters[parameter.Index];
                body.Instructions.Add(instruction);
            }
        }
        void EmitRegion(Region region)
        {
            if (region != root)
            {
                if (region.Try)
                {
                    var index = 0;
                    foreach (var portal in region.Portals.OrderBy(p => p.Key))
                    {
                        body.Instructions.Add(portal.Value);
                        if (region.Route is not null)
                        { body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4, index)); body.Instructions.Add(Instruction.Create(OpCodes.Stloc, region.Route)); }
                        body.Instructions.Add(Instruction.Create(OpCodes.Br, region.Entry)); index++;
                    }
                    body.Instructions.Add(region.Entry);
                }
                body.Instructions.Add(region.Start);
                if (region.Try && region.Portals.Count > 0)
                {
                    if (region.Route is null) body.Instructions.Add(Instruction.Create(OpCodes.Br, Within(region, region.Portals.Single().Key)));
                    else
                    {
                        body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, region.Route));
                        body.Instructions.Add(Instruction.Create(OpCodes.Switch, region.Portals.OrderBy(p => p.Key).Select(p => Within(region, p.Key)).ToArray()));
                        body.Instructions.Add(Instruction.Create(OpCodes.Ldnull)); body.Instructions.Add(Instruction.Create(OpCodes.Throw));
                    }
                }
                if (region.Handler?.Kind == ExceptionHandlerType.Catch)
                {
                    if (exception is null) throw new InvalidDataException("异常对象局部变量缺失");
                    body.Instructions.Add(Instruction.Create(OpCodes.Stloc, shared[exception.Index]));
                }
                if (region.Handler?.Entry is int entry) body.Instructions.Add(Instruction.Create(OpCodes.Br, Within(region, entry)));
            }
            var items = region.Children.Select(child => (State: child.First, Child: (Region?)child))
                .Concat(region.States.Where(s => !region.Children.Any(child => child.States.Contains(s))).Select(s => (State: s, Child: (Region?)null))).OrderBy(item => item.State);
            foreach (var item in items) if (item.Child is not null) EmitRegion(item.Child); else EmitState(item.State);
            if (region != root) body.Instructions.Add(region.End);
        }
        EmitRegion(root);
        body.Instructions.Add(exit);
        if (result is not null) body.Instructions.Add(Instruction.Create(OpCodes.Ldloc, result));
        body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        var ends = regions.Select(r => r.End).ToHashSet();
        Instruction End(Region region)
        {
            var index = body.Instructions.IndexOf(region.End) + 1;
            while (ends.Contains(body.Instructions[index])) index++;
            return body.Instructions[index];
        }
        var boundaries = regions.ToDictionary(r => r, End);
        foreach (var end in ends) body.Instructions.Remove(end);
        foreach (var edge in edges)
        {
            var destination = edge.Destination;
            edge.Instruction.Operand = destination is int target ? Destination(edge.Source, target) : exit;
            if (regions.Any(r => r.States.Contains(edge.Source) && (destination is null || !r.States.Contains(destination.Value)))) edge.Instruction.OpCode = OpCodes.Leave;
        }
        foreach (var clause in clauses.OrderBy(c => c.Try.States.Count))
            body.ExceptionHandlers.Add(new ExceptionHandler(clause.Clause.Kind) { TryStart = clause.Try.Start, TryEnd = boundaries[clause.Try], HandlerStart = clause.Handler.Start, HandlerEnd = boundaries[clause.Handler], CatchType = clause.Clause.Type });
    }
}
