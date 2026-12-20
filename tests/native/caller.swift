@_silgen_name("st_identity")
func identity(_ x: UInt32) -> UInt32

@_silgen_name("st_mix")
func mix(_ a: UInt32, _ b: UInt32, _ c: UInt32, _ d: UInt32, _ e: UInt32, _ f: UInt32,
         _ g: UInt32, _ h: UInt32, _ q: UInt32) -> UInt32

for x: UInt32 in [0, 1, 2, 128, 0x80000000, 0xffffffff] {
    precondition(identity(x) == (x == 0 ? 0 : 1))
    precondition(mix(x, 2, 3, 4, 5, 6, 7, x, x) == (x == 0 ? x : x &* 9 &+ 42))
}
