import Foundation

struct HostError: Error, CustomStringConvertible {
    let description: String
    init(_ text: String) { description = text }
}

private func bytes(_ words: [UInt32]) throws -> Data {
    guard words.allSatisfy({ $0 <= 255 }) else { throw HostError("invalid result byte") }
    return Data(words.map(UInt8.init))
}

func host(_ args: [String], compile: ([UInt32]) throws -> [UInt32]) throws {
    var words: [UInt32] = [0]
    for arg in args {
        guard arg.utf8.count < 65536 - words.count else { throw HostError("argument list too long") }
        words.append(contentsOf: arg.utf8.map(UInt32.init))
        words.append(0)
    }
    words[0] = UInt32(words.count - 1)
    let plan = try compile(words)
    guard plan.count == 202, plan[137] <= 64 else { throw HostError("invalid file plan") }
    func path(_ index: UInt32) throws -> String {
        guard Int(index) < args.count else { throw HostError("invalid argv index") }
        return args[Int(index)]
    }
    for i in 0..<Int(plan[137]) {
        if plan[0] == 13 { words.append(256) } else if i != 0 { words.append(10) }
        guard words.count < 524288 else { throw HostError("source too large") }
        let url = try URL(fileURLWithPath: path(plan[138 + i]))
        let handle = try FileHandle(forReadingFrom: url)
        defer { try? handle.close() }
        while let data = try handle.read(upToCount: 16384), !data.isEmpty {
            guard data.count < 524288 - words.count else { throw HostError("source too large") }
            words.append(contentsOf: data.map(UInt32.init))
        }
    }
    if plan[137] == 0 { words.append(10) }
    guard words[0] + 1 < words.count else { throw HostError("empty source") }
    let result = try compile(words)
    if plan[0] == 3 || (plan[0] == 13 && result == [256]) { return }
    let data = try bytes(result)
    if plan[2] == 0 {
        FileHandle.standardOutput.write(data)
    } else {
        let output = try path(plan[2])
        try data.write(to: URL(fileURLWithPath: output), options: .withoutOverwriting)
        if plan[6] != 0 {
            try FileManager.default.setAttributes([.posixPermissions: 0o755], ofItemAtPath: output)
        }
    }
}
