module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.x86_64

/-! The AVX-512 compression's assembly in each output mode, which `Argon2Avx512Bridge` proves. -/

opaque low.x86_64.argon2_avx512.set (x y : Std.Array U64 128#usize) : Result (Std.Array U64 128#usize)
opaque low.x86_64.argon2_avx512.xor (x y out : Std.Array U64 128#usize) : Result (Std.Array U64 128#usize)

end rind.x86_64
