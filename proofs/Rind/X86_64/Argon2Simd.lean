module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Simd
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

/-- VPADDQ adds eight pairs of words with wrapping. -/
def core.core_arch.x86.avx512f._mm512_add_epi64 (x y : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i + lane64x8 y i)

/-- VPMULUDQ multiplies the low 32 bits of each 64-bit lane. -/
def core.core_arch.x86.avx512f._mm512_mul_epu32 (x y : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  let lo := fun (v : core.core_arch.x86.__m512i) i => ((lane64x8 v i).setWidth 32).setWidth 64
  ok (ofLanes64x8 fun i => lo x i * lo y i)

/-- VPSLLQ shifts within each word, zeroing it for shifts past 63. -/
def core.core_arch.x86.avx512f._mm512_slli_epi64 (imm : Std.U32) (x : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i <<< (imm.val % 256))

/-- VPSRLQ shifts within each unsigned word. -/
def core.core_arch.x86.avx512f._mm512_srli_epi64 (imm : Std.U32) (x : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x i >>> (imm.val % 256))

/-- VPORQ is bitwise OR. -/
def core.core_arch.x86.avx512f._mm512_or_si512 (x y : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i := ok (x ||| y)

/-- Immediate VPERMQ applies the same four selectors to both 256-bit halves. -/
def core.core_arch.x86.avx512f._mm512_permutex_epi64 (imm : Std.I32) (x : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x (4 * (i / 4) + imm.bv.toNat / 4 ^ (i % 4) % 4))

/-- Variable VPERMQ uses the low three bits of each index across the whole register. -/
def core.core_arch.x86.avx512f._mm512_permutexvar_epi64 (idx x : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i :=
  ok (ofLanes64x8 fun i => lane64x8 x ((lane64x8 idx i).toNat % 8))
