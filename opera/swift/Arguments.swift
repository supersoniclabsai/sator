private func arguments(_ n: UInt32, _ lo: UInt32, _ hi: UInt32) -> [UInt32] {
    let argv = CommandLine.arguments.dropFirst()
    guard argv.count == Int(n) else { exit(2) }
    let m = Machine()
    let size = argv.reduce(0) { $0 + $1.utf8.count + 1 }
    guard size < 524288 else { exit(2) }
    let p = m.alloc(UInt32(size), 0)
    let first = Int(p) + 1
    var at = first
    for s in argv {
        for byte in s.utf8 {
            m.memory[at] = UInt32(byte)
            at += 1
        }
        at += 1
    }
    guard m.rt_args(p, n, lo, hi) != 0 else { exit(2) }
    return Array(m.memory[first..<(first + Int(n))])
}

private func show(_ x: UInt32) {
    let m = Machine()
    let p = m.alloc(11, 0)
    let n = Int(m.rt_show(x, p))
    let first = Int(p) + 1
    FileHandle.standardOutput.write(Data(m.memory[first..<(first+n)].map(UInt8.init)))
}
