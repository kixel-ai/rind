module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

namespace core.core_arch.x86.avx512f

/-- VPADDQ adds eight pairs of words with wrapping. -/
def _mm512_add_epi64 (x y : __m512i) : Result __m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i + lane64x8 y i)

/-- VPMULUDQ multiplies the low 32 bits of each 64-bit lane. -/
def _mm512_mul_epu32 (x y : __m512i) : Result __m512i :=
  let lo := fun (v : __m512i) i => ((lane64x8 v i).setWidth 32).setWidth 64
  ok (ofLanes64x8 fun i => lo x i * lo y i)

/-- VPSLLQ shifts within each word, zeroing it for shifts past 63. -/
def _mm512_slli_epi64 (imm : Std.U32) (x : __m512i) : Result __m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i <<< (imm.val % 256))

/-- VPSRLQ shifts within each unsigned word. -/
def _mm512_srli_epi64 (imm : Std.U32) (x : __m512i) : Result __m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i >>> (imm.val % 256))

/-- VPORQ is bitwise OR. -/
def _mm512_or_si512 (x y : __m512i) : Result __m512i := ok (x ||| y)

/-- Immediate VPERMQ applies the same four selectors to both 256-bit halves. -/
def _mm512_permutex_epi64 (imm : Std.I32) (x : __m512i) : Result __m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x (4 * (i / 4) + imm.bv.toNat / 4 ^ (i % 4) % 4))

/-- Variable VPERMQ uses the low three bits of each index across the whole register. -/
def _mm512_permutexvar_epi64 (idx x : __m512i) : Result __m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x ((lane64x8 idx i).toNat % 8))

end core.core_arch.x86.avx512f
