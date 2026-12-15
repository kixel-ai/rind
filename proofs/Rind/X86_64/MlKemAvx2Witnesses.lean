module
public import Rind.HypothesisWitness
public import Rind.X86_64.MlKemRoutines
public import Rind.X86_64.MlKemPortableBytes
public import Rind.X86_64.MlKemSample8x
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

theorem portableNtt : hypotheses_of% MlKemPortable.mlkem_ntt_spec :=
  ⟨zero, 0, holds _ _ (by norm_num) (by norm_num), trivial⟩

theorem portableIntt : hypotheses_of% MlKemPortable.mlkem_intt_spec :=
  ⟨zero, 0, fun p hp => by rw [zero_at p hp, zeroPoly_at]; simp, trivial⟩

theorem portableCache : hypotheses_of% MlKemPortable.mlkem_mulcache_compute_spec :=
  ⟨zeroCache, zero, 0, fun p hp => by rw [zero_at p hp, zeroPoly_at]; simp, trivial⟩

theorem portableBytes : hypotheses_of% MlKemPortable.mlkem_tobytes_spec :=
  ⟨Array.repeat 384#usize 0#u8, zero, 0, holds _ _ le_rfl (by norm_num), trivial⟩

theorem portableReject : hypotheses_of% MlKemPortable.mlkem_rej_uniform_vartime_spec :=
  ⟨zero, (Array.repeat 12#usize 0#u8).to_slice, by decide, by scalar_tac, trivial⟩

theorem reject (hv : HasAvx2) : hypotheses_of% MlKemRoutines.mlkem_rej_uniform_vartime_spec :=
  ⟨hv, zero, (Array.repeat 12#usize 0#u8).to_slice, by decide, trivial⟩

private theorem portableBound (n : Usize) (k : Nat) (hk : k < n.val) (p : Nat) (hp : p < 256) :
    |(((Array.repeat n zero).val[k]!).val[p]!).val| ≤ 4096 := by
  rw [Array.repeat_val, List.getElem!_replicate _ hk, zero_at p hp]
  simp

private theorem portableHolds (n : Usize) (k : Nat) (hk : k < n.val) (p : Nat) (hp : p < 256) :
    ((((Array.repeat n zero).val[k]!).val[p]!).val : Zq) = (0 : Polynomial)[p]! := by
  rw [Array.repeat_val, List.getElem!_replicate _ hk, zero_at p hp, zeroPoly_at]
  simp

private theorem portableCacheHolds (n : Usize) (k : Nat) (hk : k < n.val) :
    MlKemPortable.CacheHolds ((Array.repeat n zeroCache).val[k]!).val 0 := by
  intro i hi
  rw [Array.repeat_val, List.getElem!_replicate _ hk, Array.repeat_val,
    List.getElem!_replicate _ (show i < (128#usize).val from hi), zeroPoly_at]
  simp

theorem sample (h : RunsSha3) (h8 : MlKemSample8x.RunsMlKem8x) : hypotheses_of% MlKemSample8x.sample_ntt_fips := by
  let rho := Array.repeat 32#usize 0#u8
  exact ⟨h, h8, rho, toVec _ rho.val rho.property, (MlKemCbd.toVec_toList _ _ _).symm, false,
    (Array.repeat 16#usize zero).to_slice, by decide, trivial⟩

theorem portableBase2 : hypotheses_of% MlKemPortable.mlkem_basemul_k2_spec :=
  ⟨zero, Array.repeat 2#usize zero, Array.repeat 2#usize zero, Array.repeat 2#usize zeroCache, fun _ => 0, fun _ => 0,
    portableBound 2#usize, portableHolds 2#usize, portableHolds 2#usize, portableCacheHolds 2#usize, trivial⟩

theorem portableBase3 : hypotheses_of% MlKemPortable.mlkem_basemul_k3_spec :=
  ⟨zero, Array.repeat 3#usize zero, Array.repeat 3#usize zero, Array.repeat 3#usize zeroCache, fun _ => 0, fun _ => 0,
    portableBound 3#usize, portableHolds 3#usize, portableHolds 3#usize, portableCacheHolds 3#usize, trivial⟩

theorem portableBase4 : hypotheses_of% MlKemPortable.mlkem_basemul_k4_spec :=
  ⟨zero, Array.repeat 4#usize zero, Array.repeat 4#usize zero, Array.repeat 4#usize zeroCache, fun _ => 0, fun _ => 0,
    portableBound 4#usize, portableHolds 4#usize, portableHolds 4#usize, portableCacheHolds 4#usize, trivial⟩

end mlKemAvx2

end rind.x86_64.witness
