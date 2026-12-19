module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Funs
public import Rind.Argon2Avx2.Rotations
public import Rind.Argon2.MixingSpec
public import Rind.X86_64.Ed25519Avx2Vec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.x86_64.Avx2Vec

namespace Rind.Argon2
open rind.argon2avx2.low.x86_64.argon2_avx2_impl

private theorem low32 (x : BitVec 256) (i : Nat) (hi : i < 4) :
    lane32x8 x (2 * i) = (lane64x4 x i).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_lane64x4 _ hi]
  have := (lane32x8 x (2 * i)).isLt
  omega

private theorem lanes_eq (f g : Nat → BitVec 64) (h : ∀ i, i < 4 → f i = g i) :
    ofLanes64x4 f = ofLanes64x4 g := by
  simp only [ofLanes64x4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- AVX2 computes RFC 9106's BlaMka independently in each 64-bit lane. -/
theorem avx2_fbla_spec (x y : BitVec 256) :
    fbla x y = ok (ofLanes64x4 fun i => blaMka (lane64x4 x i) (lane64x4 y i)) := by
  simp only [fbla, mul_epu32_eq, add_epi64_eq, bind_ok, add64, mulu, ok.injEq]
  apply lanes_eq
  intro i hi
  simp only [lane64x4_ofLanes64x4 _ hi, low32 _ i hi, blaMka]
  rw [← BitVec.mul_two]
  rfl

open Avx2
local notation "V" => BitVec 256

def Avx2.plus (x y : V) := ofLanes64x4 fun i => blaMka (lane64x4 x i) (lane64x4 y i)
def Avx2.rot (x : V) (n : Nat) := ofLanes64x4 fun i => (lane64x4 x i).rotateRight n

/-- The four vector outputs of GB, using the RFC's rotations in each word. -/
theorem avx2_gb_spec (a b c d : V) :
    gb a b c d = (let a := plus a b
                  let d := rot (d ^^^ a) 32
                  let c := plus c d
                  let b := rot (b ^^^ c) 24
                  let a := plus a b
                  let d := rot (d ^^^ a) 16
                  let c := plus c d
                  ok (a, rot (b ^^^ c) 63, c, d)) := by
  have mask24 :
      core.core_arch.x86.avx._mm256_setr_epi8 3#i8 4#i8 5#i8 6#i8 7#i8 0#i8 1#i8
      2#i8 11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 10#i8 3#i8 4#i8 5#i8 6#i8
      7#i8 0#i8 1#i8 2#i8 11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 10#i8 =
      ok 0x0a09080f0e0d0c0b02010007060504030a09080f0e0d0c0b0201000706050403#256 := rfl
  have mask16 :
      core.core_arch.x86.avx._mm256_setr_epi8 2#i8 3#i8 4#i8 5#i8 6#i8 7#i8 0#i8
      1#i8 10#i8 11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 2#i8 3#i8 4#i8 5#i8
      6#i8 7#i8 0#i8 1#i8 10#i8 11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 =
      ok 0x09080f0e0d0c0b0a010007060504030209080f0e0d0c0b0a0100070605040302#256 := rfl
  have shr (x : V) : core.core_arch.x86.avx2._mm256_srli_epi64 63#i32 x =
      ok (ofLanes64x4 fun i => lane64x4 x i >>> 63) := rfl
  simp only [gb, mask24, mask16,
    avx2_fbla_spec, bind_ok, core.core_arch.x86.avx2._mm256_xor_si256, rotate32, rotate24,
    rotate16, shr, core.core_arch.x86.avx2._mm256_add_epi64, rotate63, plus, rot]

end Rind.Argon2
