// Emitted by OPERA. Word zero of each vector holds its element count.
import Foundation

private final class Machine {
    var memory: [UInt32] = [1, 0]

    func index(_ ptr: UInt32, _ sub: UInt32) -> UInt32 {
        precondition(sub < memory[Int(ptr)], "SATOR array bounds")
        return ptr + 1 + sub
    }

    func alloc(_ n: UInt32, _ value: UInt32) -> UInt32 {
        // The generated SATOR routine manages the words in this storage.
        let needed = Int(memory[1]) + Int(n) + 3
        let limit = (1 << 25) + 2
        if needed > memory.count && needed <= limit {
            let capacity = min(limit, max(needed, memory.count * 2))
            memory.append(contentsOf: repeatElement(0, count: capacity - memory.count))
            memory[0] = UInt32(capacity - 1)
        }
        let ptr = rt_alloc(n, value, 0)
        precondition(ptr != 0, "SATOR heap exhausted")
        return ptr
    }
