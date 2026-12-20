do {
    try host(Array(CommandLine.arguments.dropFirst())) { request in
        let machine = Machine()
        machine.memory = [UInt32(request.count)] + request
        let start = Int(machine.entry())
        let n = Int(machine.memory[start])
        guard n > 0, start + n < machine.memory.count else {
            throw HostError("OPERA rejected the request")
        }
        return Array(machine.memory[(start + 1)...(start + n)])
    }
} catch {
    FileHandle.standardError.write(Data("OPERA: \(error)\n".utf8))
    exit(1)
}
