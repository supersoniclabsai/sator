// Emitted by OPERA. Word zero of each vector holds its element count.
import Foundation

private final class Machine {
    var memory = [UInt32]()

    func index(_ ptr: UInt32, _ sub: UInt32) -> UInt32 {
        precondition(sub < memory[Int(ptr)], "SATOR array bounds")
        return ptr + 1 + sub
    }

    func alloc(_ n: UInt32, _ value: UInt32) -> UInt32 {
        let ptr = memory.count
        precondition(Int(n) < (1 << 25) - ptr, "SATOR heap exhausted")
        memory.append(n)
        memory.append(contentsOf: repeatElement(value, count: Int(n)))
        return UInt32(ptr)
    }
