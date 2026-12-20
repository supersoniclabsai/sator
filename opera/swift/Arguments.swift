private func arguments(_ count: Int) -> [UInt32] {
    guard CommandLine.arguments.count == count + 1 else { exit(2) }
    return CommandLine.arguments.dropFirst().map { arg in
        guard arg.utf8.allSatisfy({ (48...57).contains($0) }), let value = UInt32(arg) else { exit(2) }
        return value
    }
}
