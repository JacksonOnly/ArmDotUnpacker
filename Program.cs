using ArmDot.Unpacker.Pipeline;

namespace ArmDot.Unpacker;

internal static class Program
{
    private static int Main(string[] args)
    {
        if (args.Length is < 1 or > 2)
        {
            Console.Error.WriteLine("用法：ArmDot.Unpacker <input> [output]");
            return 2;
        }
        try
        {
            var input = Path.GetFullPath(args[0]);
            var output = args.Length == 2 ? Path.GetFullPath(args[1]) :
                Path.Combine(Path.GetDirectoryName(input)!, Path.GetFileNameWithoutExtension(input) + "_unpacked" + Path.GetExtension(input));
            if (!File.Exists(input)) throw new IOException("输入文件不存在");
            if (Path.GetExtension(input).ToLowerInvariant() is not ".exe" and not ".dll")
                throw new IOException("仅支持 exe 和 dll");
            if (string.Equals(input, output, StringComparison.OrdinalIgnoreCase)) throw new IOException("输出不能覆盖输入");
            if (File.Exists(output)) throw new IOException("输出文件已存在");
            var result = RecoveryPipeline.Run(input, output);
            Console.WriteLine($"完成：恢复 {result.Restored}，清理 {result.Removed}，重命名 {result.Renamed}");
            if (result.DelaySigned) Console.WriteLine("签名：延迟签名，需原密钥重签");
            Console.WriteLine(output);
            return 0;
        }
        catch (BadImageFormatException)
        {
            Console.Error.WriteLine("失败：不是有效的 .NET 程序集");
            return 1;
        }
        catch (Exception exception)
        {
            Console.Error.WriteLine("失败：" + exception.Message);
            return 1;
        }
    }
}
