// Swift file host for trusted OPERA Wasm modules on Apple Silicon.
// Only SATOR parses and compiles the source.
import Foundation
import JavaScriptCore

final class WasmCompiler {
    private let context: JSContext
    private let module: JSValue

    init(_ data: Data) throws {
        guard let ctx = JSContext() else { throw HostError("JavaScriptCore unavailable") }
        context = ctx
        let load = ctx.evaluateScript("""
        function invoke(module, name, words) {
            const instance = new WebAssembly.Instance(module, {});
            const data = new Uint32Array(instance.exports.memory.buffer);
            if (words.length >= 524288) throw Error("oversize request");
            data[0] = words.length;
            data.set(words, 1);
            const p = instance.exports[name](0) >>> 0;
            if (p % 4 || p < 2097152 || p >= data.byteLength) throw Error("bad OPERA pointer");
            const first = p / 4;
            const n = data[first];
            if (!n) throw Error("OPERA rejected the request");
            if (first + n >= data.length) throw Error("invalid OPERA output length");
            return data.slice(first + 1, first + 1 + n);
        }
        (bytes => new WebAssembly.Module(bytes))
        """)
        let bytes = try data.withUnsafeBytes { try Self.typedArray(ctx, $0, kJSTypedArrayTypeUint8Array, data.count) }
        guard let image = load?.call(withArguments: [bytes]), ctx.exception == nil else {
            throw HostError(ctx.exception?.toString() ?? "cannot create WebAssembly module")
        }
        module = image
    }

    private static func typedArray(_ ctx: JSContext, _ body: UnsafeRawBufferPointer,
                                  _ kind: JSTypedArrayType, _ count: Int) throws -> JSValue {
        guard let obj = JSObjectMakeTypedArray(ctx.jsGlobalContextRef, kind, count, nil),
              let value = JSValue(jsValueRef: obj, in: ctx) else { throw HostError("invalid input buffer") }
        if !body.isEmpty {
            guard let data = JSObjectGetTypedArrayBytesPtr(ctx.jsGlobalContextRef, obj, nil) else {
                throw HostError("JavaScriptCore allocation failed")
            }
            data.copyMemory(from: body.baseAddress!, byteCount: body.count)
        }
        return value
    }

    func call(_ words: [UInt32], name: String = "compile") throws -> [UInt32] {
        guard words.count < 524288 else { throw HostError("oversize request") }
        let input = try words.withUnsafeBytes {
            try Self.typedArray(context, $0, kJSTypedArrayTypeUint32Array, words.count)
        }
        let invoke = context.objectForKeyedSubscript("invoke")
        guard let result = invoke?.call(withArguments: [module, name, input]), context.exception == nil,
              let obj = JSValueToObject(context.jsGlobalContextRef, result.jsValueRef, nil) else {
            throw HostError(context.exception?.toString() ?? "invalid WebAssembly result")
        }
        let count = JSObjectGetTypedArrayLength(context.jsGlobalContextRef, obj, nil)
        guard count > 0, let base = JSObjectGetTypedArrayBytesPtr(context.jsGlobalContextRef, obj, nil) else {
            throw HostError("invalid WebAssembly output buffer")
        }
        return withExtendedLifetime(result) {
            Array(UnsafeBufferPointer(start: base.assumingMemoryBound(to: UInt32.self), count: count))
        }
    }
}

// Direct vector ABI for the small seed and its larger successor.
func seed(_ args: [String]) throws {
    guard args.count == 6 && args[4] == "-o" else {
        throw HostError("usage: apple MODULE EXPORT ENTRY SOURCE -o OUTPUT")
    }
    let compiler = try WasmCompiler(Data(contentsOf: URL(fileURLWithPath: args[0])))
    let name = Array(args[2].utf8)
    guard !name.isEmpty && name.count <= 128 else { throw HostError("invalid entry") }
    let src = try Data(contentsOf: URL(fileURLWithPath: args[3]))
    let words = [UInt32(name.count)] + name.map(UInt32.init) + src.map(UInt32.init)
    let result = try compiler.call(words, name: args[1])
    guard result.allSatisfy({ $0 <= 255 }) else { throw HostError("invalid byte returned") }
    try Data(result.map(UInt8.init)).write(to: URL(fileURLWithPath: args[5]), options: .withoutOverwriting)
}

@main
enum AppleHost {
    static func main() {
        do {
            let args = Array(CommandLine.arguments.dropFirst())
            if args.count >= 2 && args[1] == "--native" {
                let compiler = try WasmCompiler(Data(contentsOf: URL(fileURLWithPath: args[0])))
                try host(Array(args.dropFirst(2))) { try compiler.call($0) }
            } else {
                try seed(args)
            }
        } catch {
            FileHandle.standardError.write(Data("OPERA: \(error)\n".utf8))
            exit(1)
        }
    }
}
