do {
    try host(Array(CommandLine.arguments.dropFirst())) { request in
        let machine = Machine()
        let input = machine.alloc(UInt32(request.count), 0)
        let first = Int(input) + 1
        machine.memory.replaceSubrange(first..<(first + request.count), with: request)
        let start = Int(machine.entry(input))
        let n = Int(machine.memory[start])
        guard n > 0, start + n <= Int(machine.memory[1]) + 1 else {
            throw HostError("OPERA rejected the request")
        }
        return Array(machine.memory[(start + 1)...(start + n)])
    }
} catch {
    FileHandle.standardError.write(Data("OPERA: \(error)\n".utf8))
    exit(1)
}
