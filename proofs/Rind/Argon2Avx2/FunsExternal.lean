module
public import Rind.Argon2Avx2.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-- Intel's SETR lists the least significant byte first. -/
def core.core_arch.x86.avx._mm256_setr_epi8
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
      e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 : Std.I8) :
    Result core.core_arch.x86.__m256i :=
  core.core_arch.x86.avx._mm256_set_epi8
    e31 e30 e29 e28 e27 e26 e25 e24 e23 e22 e21 e20 e19 e18 e17 e16
    e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0

/-- VPERMQ selects each 64-bit lane with two successive bits of the immediate. -/
def core.core_arch.x86.avx2._mm256_permute4x64_epi64 (imm : Std.I32)
    (a : core.core_arch.x86.__m256i) : Result core.core_arch.x86.__m256i :=
  ok (ofLanes64x4 fun i => lane64x4 a (imm.bv.toNat / 4 ^ i % 4))
