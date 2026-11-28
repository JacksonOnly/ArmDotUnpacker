using System.Security.Cryptography;
using dnlib.DotNet;

namespace ArmDot.Unpacker.IO;

internal sealed class OutputPublisher(string input, string output) : IDisposable
{
    private readonly List<(string Source, string Destination)> plan = [];
    private readonly List<string> created = [];
    private bool committed;

    internal void Prepare(ModuleDefMD module)
    {
        Add(input + ".config", output + ".config");
        foreach (var extension in new[] { ".runtimeconfig.json", ".deps.json" })
            Add(Path.ChangeExtension(input, extension), Path.ChangeExtension(output, extension));
        var directory = Path.GetDirectoryName(input)!;
        var visited = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { Path.GetFileName(input) };
        var queue = new Queue<string>(module.GetAssemblyRefs().Select(a => a.Name.String));
        while (queue.TryDequeue(out var name))
        {
            if (name != Path.GetFileName(name) || name.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0)
                throw new InvalidDataException("依赖名称无效");
            var source = new[] { ".dll", ".exe" }.Select(e => Path.Combine(directory, name + e)).FirstOrDefault(File.Exists);
            if (source is null || !visited.Add(Path.GetFileName(source))) continue;
            Add(source, Path.Combine(Path.GetDirectoryName(output)!, Path.GetFileName(source)));
            using var dependency = ModuleDefMD.Load(source);
            foreach (var reference in dependency.GetAssemblyRefs()) queue.Enqueue(reference.Name.String);
        }
    }

    private void Add(string source, string destination)
    {
        if (!File.Exists(source) || string.Equals(source, destination, StringComparison.OrdinalIgnoreCase)) return;
        if (string.Equals(destination, output, StringComparison.OrdinalIgnoreCase)) throw new IOException("输出路径与依赖冲突");
        if (File.Exists(destination))
        {
            using var left = File.OpenRead(source);
            using var right = File.OpenRead(destination);
            if (!SHA256.HashData(left).SequenceEqual(SHA256.HashData(right))) throw new IOException("输出目录存在不同版本的依赖");
            return;
        }
        plan.Add((source, destination));
    }

    internal void Publish(string temporary)
    {
        foreach (var pair in plan)
        {
            using var source = File.OpenRead(pair.Source);
            using var destination = new FileStream(pair.Destination, FileMode.CreateNew, FileAccess.Write, FileShare.None);
            created.Add(pair.Destination);
            source.CopyTo(destination);
            destination.Flush(true);
        }
        File.Move(temporary, output);
        committed = true;
    }

    public void Dispose()
    {
        if (committed) return;
        foreach (var path in created)
            try { File.Delete(path); }
            catch (IOException) { }
            catch (UnauthorizedAccessException) { }
    }
}
