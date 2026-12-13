module
public import Rind.HypothesisWitness
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemPortable
@[expose] public section

open Aeneas Aeneas.Std Result Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n
namespace rind.x86_64.witness
open rind.x86_64.mlkem

/-! ## x86_64 ML-KEM AVX2 routines and their fallbacks

Zero polynomials hold the zero polynomial in either layout and meet every
coefficient bound. -/

namespace mlKemAvx2

open MlKemRoutines MlKemCoding

private abbrev zero : low.generic.mlkem.MlkemPoly := Array.repeat 256#usize 0#i16

private abbrev zeroCache : low.generic.mlkem.MlkemMulCache := Array.repeat 128#usize 0#i16

private theorem zero_at (i : Nat) (hi : i < 256) : zero.val[i]! = 0#i16 := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show i < (256#usize).val from hi)]

private theorem zeroPoly_at (i : Nat) : (0 : Polynomial)[i]! = 0 := by
  by_cases hi : i < 256
  · simp [hi]
  · simp [hi]; rfl

private theorem holds (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) : Holds lo hi 256 zero.val 0 := by
  intro p hp
  rw [zero_at p hp, zeroPoly_at]
  simp [hlo, hhi]

private theorem lholds (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) : LHolds lo hi zero.val 0 := by
  intro p hp
  rw [zero_at p hp, zeroPoly_at]
  simp [hlo, hhi]

theorem reduceFallback (h : low.x86_64.cpu.HaveAvx2.check = ok none) :
    hypotheses_of% MlKemPortable.mlkem_reduce_fallback_spec :=
  ⟨zero, h, trivial⟩

theorem tomontFallback (h : low.x86_64.cpu.HaveAvx2.check = ok none) :
    hypotheses_of% MlKemPortable.mlkem_tomont_fallback_spec :=
  ⟨zero, h, trivial⟩

theorem qData : hypotheses_of% MlKemRoutines.q_data_eq := trivial

theorem ntt (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_ntt_spec :=
  ⟨hv, zero, 0, holds _ _ (by norm_num) (by norm_num), trivial⟩

theorem intt (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_intt_spec :=
  ⟨hv, zero, 0, fun p hp => by rw [zero_at p hp, zeroPoly_at]; simp, trivial⟩

theorem mulcacheCompute (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_mulcache_compute_spec :=
  ⟨hv, zeroCache, zero, 0, fun p hp => by rw [zero_at p hp, zeroPoly_at]; simp, trivial⟩

theorem reduce (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_reduce_spec := ⟨hv, zero, trivial⟩

theorem tomont (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_tomont_spec := ⟨hv, zero, trivial⟩

theorem unpack (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_unpack_spec :=
  ⟨hv, zero, 0, 0, 0, holds _ _ le_rfl le_rfl, trivial⟩

theorem frombytes (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_frombytes_spec :=
  ⟨hv, zero, Array.repeat 384#usize 0#u8, trivial⟩

theorem tobytes (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_tobytes_spec :=
  ⟨hv, Array.repeat 384#usize 0#u8, zero, 0, lholds _ _ le_rfl (by norm_num), trivial⟩

theorem compressD10 (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_compress_d10_spec :=
  ⟨hv, Array.repeat 320#usize 0#u8, zero, 0, holds _ _ le_rfl (by norm_num), trivial⟩

theorem compressD4 (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_compress_d4_spec :=
  ⟨hv, Array.repeat 128#usize 0#u8, zero, 0, holds _ _ le_rfl (by norm_num), trivial⟩

private abbrev zeros3 : Std.Array low.generic.mlkem.MlkemPoly 3#usize := Array.repeat 3#usize zero

private theorem zeros3_at (k : Nat) (hk : k < 3) : zeros3.val[k]! = zero := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show k < (3#usize).val from hk)]

private theorem avx2Holds (k : Nat) (hk : k < 3) : Avx2Holds (coeff (zeros3.val[k]!).val) 0 := by
  intro p hp
  rw [zeros3_at k hk, coeff, zero_at p hp, zeroPoly_at]
  simp

theorem basemulK3 (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_basemul_k3_spec :=
  ⟨hv, zero, zeros3, zeros3, Array.repeat 3#usize zeroCache, fun _ => 0, fun _ => 0,
    fun k hk i hi => by rw [zeros3_at k hk, zero_at i hi]; simp, avx2Holds, avx2Holds,
    fun k hk j hj i hi => by
      rw [Array.repeat_val, List.getElem!_replicate _ (show k < (3#usize).val from hk), Array.repeat_val,
        List.getElem!_replicate _ (show 16 * j + i < (128#usize).val by simp; omega), zeroPoly_at]
      simp,
    trivial⟩

end mlKemAvx2

end rind.x86_64.witness
