module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-- PMULUDQ multiplies the even 32-bit lanes to full 64-bit products. -/
def core.core_arch.x86.sse2._mm_mul_epu32 (x y : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i :=
  let product := fun i => (lane32 x i).setWidth 64 * (lane32 y i).setWidth 64
  ok (product 2 ++ product 0)

/-- PSRLQ shifts each unsigned lane right, yielding zero for counts past 63. -/
def core.core_arch.x86.sse2._mm_srli_epi64 (imm : Std.I32) (x : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i :=
  let n := imm.bv.toNat % 256
  ok ((lane64 x 1 >>> n) ++ (lane64 x 0 >>> n))
