// Emitted by OPERA. F64 values cross the CLI as unsigned decimal bit patterns.
import Foundation

private func fpArguments(_ count: Int, _ words: UInt64) -> [UInt64] {
    guard CommandLine.arguments.count == count + 1 else { exit(2) }
    return CommandLine.arguments.dropFirst().enumerated().map { i, arg in
        guard arg.utf8.allSatisfy({ (48...57).contains($0) }), let n = UInt64(arg),
              (words >> i) & 1 == 0 || n <= 0xffffffff else { exit(2) }
        return n
    }
}

private func fp(_ bits: UInt64) -> Double { Double(bitPattern: bits) }
private func u32(_ bits: UInt64) -> UInt64 { bits & 0xffffffff }

private func saturate(_ bits: UInt64) -> UInt64 {
    let value = fp(bits)
    if value.isNaN || value <= 0 { return 0 }
    if value >= 4294967295 { return 0xffffffff }
    return UInt64(value)
}

private final class FP {
    var depth = 0
    var fuel = 2_000_000

    func enter() {
        tick()
        depth += 1
        guard depth <= 64 else { exit(2) }
    }

    func tick() {
        guard fuel > 0 else { exit(2) }
        fuel -= 1
    }
