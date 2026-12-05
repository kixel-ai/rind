import Rind.HypothesisWitness
import Rind.Aarch64.MlKemDecapKey
import Rind.Aarch64.MlKemEncaps

open Aeneas Aeneas.Std Result Spec Spec.MLKEM rind.spec.mlkem
open rind.aarch64.MlKemCoding rind.aarch64.MlKemPoly rind.aarch64.MlKemRoutines rind.aarch64.MlKemLayout
namespace rind.aarch64.witness

private abbrev zeroCoeffs := Array.repeat 256#usize 0#i16

private theorem zeroCoeff (i : Nat) (hi : i < 256) : zeroCoeffs.val[i]! = 0#i16 := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show i < (256#usize).val from hi)]

private theorem holdsZero : Holds 0 3328 256 zeroCoeffs.val 0 := by
  intro i hi
  rw [zeroCoeff i hi]
  simp
  change 0 = (Vector.replicate 256 (0 : Zq))[i]!
  simp [getElem!_pos, hi]

theorem mlkemCompress4 : hypotheses_of% mlkem_compress_d4_spec :=
  ⟨Array.repeat 128#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

theorem mlkemCompress10 : hypotheses_of% mlkem_compress_d10_spec :=
  ⟨Array.repeat 320#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

private theorem zeroAt (k : Nat) : (0 : Polynomial)[k]! = 0 := by
  change (Vector.replicate 256 (0 : Zq))[k]! = 0
  by_cases hk : k < 256
  · simp [getElem!_pos, hk]
  · simp [getElem!_neg, hk]
    rfl

theorem mlkemToMont : hypotheses_of% mlkem_tomont_spec :=
  ⟨zeroCoeffs, 0, fun i hi => by rw [zeroCoeff i hi, zeroAt]; simp, trivial⟩

private theorem congrZero : Congr zeroCoeffs.val 0 := by
  intro i hi
  rw [zeroCoeff i hi, zeroAt]
  simp

private theorem nmontZero : NMont zeroCoeffs.val 0 := by
  intro i hi
  rw [zeroCoeff i hi, zeroAt]
  simp

private theorem nholdsZero : NHolds 0 3328 zeroCoeffs.val 0 := by
  intro i hi
  rw [zeroCoeff i hi, zeroAt]
  simp

theorem mlkemAdd : hypotheses_of% add1_spec :=
  ⟨zeroCoeffs, zeroCoeffs, fun i hi => by rw [zeroCoeff i hi]; decide, trivial⟩

private def fixedArray (α : Type) (n : Usize) : mid.mlkem.FixedArray (Array α n) α where
  corecloneCloneInst := { clone := ok }
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  coreconvertAsRefSelfSliceInst := Array.Insts.CoreConvertAsRefSlice α n
  coreconvertAsMutSelfSliceInst := Array.Insts.CoreConvertAsMutSlice α n
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  filled x := ok (Array.repeat n x)
  from_slice s := ok (if h : s.length = n.val then some (Array.from s.val h) else none)

private theorem fixedArrayIs (α : Type) (n : Usize) : IsArray (fixedArray α n) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ h => by simp [fixedArray, h]⟩

private abbrev vector : mid.mlkem.Vector (Array Poly 3#usize) (Array (Array I16 128#usize) 3#usize)
    (Array (Array U8 384#usize) 3#usize) :=
  ⟨fixedArray _ _, fixedArray _ _, fixedArray _ _⟩

private abbrev polys := Array.repeat 3#usize zeroCoeffs

private theorem zeroPoly (i : Nat) (hi : i < 3) : polys.val[i]! = zeroCoeffs := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show i < (3#usize).val from hi)]

theorem mlkemReduce : hypotheses_of% reduce_in_place_spec :=
  ⟨trivial, 3#usize, Unit, fixedArray _ _, fixedArrayIs _ _, ⟨⟩, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact congrZero, trivial⟩

theorem mlkemInverseNtt : hypotheses_of% inverse_ntt_spec :=
  ⟨trivial, 3#usize, _, _, vector, fixedArrayIs _ _, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact nmontZero, trivial⟩

theorem mlkemToBytes : hypotheses_of% to_bytes_spec :=
  ⟨trivial, 3#usize, _, vector, fixedArrayIs _ _, fixedArrayIs _ _, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact nholdsZero, trivial⟩

open MlKemPke

-- These ML-KEM-768 operations use the parameter constants and fixed arrays.
private def params : mid.mlkem.Params Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc where
  K := ok 3#usize
  ETA1 := ok 2#usize
  DU := ok 10#usize
  DV := ok 4#usize
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  VectorInst := vector
  FixedArraySelf_MatrixMlkemPolyInst := fixedArray _ _
  FixedArraySelf_EncapKeyBytesU8Inst := fixedArray _ _
  FixedArraySelf_CiphertextBytesU8Inst := fixedArray _ _
  FixedArraySelf_DecapKeyBytesU8Inst := fixedArray _ _
  keygen _ _ := fail .panic
  decaps _ _ _ := fail .panic
  parse _ _ := fail .panic
  parse_decap_key _ _ := fail .panic
  encaps _ _ _ := fail .panic

private theorem paramsAre768 : Is768 params :=
  ⟨rfl, rfl, rfl, rfl, fixedArrayIs _ _, fixedArrayIs _ _, fixedArrayIs _ _,
    fixedArrayIs _ _, fixedArrayIs _ _, fixedArrayIs _ _, fixedArrayIs _ _⟩

private abbrev ekBytes := Array.repeat 1184#usize 0#u8
private abbrev ctBytes := Array.repeat 1088#usize 0#u8
private abbrev bytes32 := Array.repeat 32#usize 0#u8

theorem mlkemDecrypt : hypotheses_of% kpke_decrypt_fips :=
  ⟨trivial, Unit, params, paramsAre768,
    ⟨⟨ekBytes, bytes32, false, none⟩, Array.repeat 3#usize (Array.repeat 384#usize 0#u8), bytes32⟩,
    ctBytes, trivial⟩

open MlKemSample MlKemKeygen MlKemEncrypt MlKemKem MlKemDecapKey
open scoped Spec.Notations

private abbrev ekVec : 𝔹 1184 := toVec 1184 ekBytes.val ekBytes.property
private abbrev dkZero := Array.repeat 2400#usize 0#u8
private abbrev seed := Array.repeat 64#usize 0#u8

private theorem zeros (n : Usize) :
    toVec n.val (Array.repeat n 0#u8).val (Array.repeat n 0#u8).property = Vector.replicate n.val (0 : Byte) := by
  apply Vector.ext
  intro i hi
  rw [toVec_getElem, Array.repeat_val, List.getElem!_replicate _ hi]
  simp

private theorem sliceZeros (n off len : ℕ) (h : off + len ≤ n) :
    slice (Vector.replicate n (0 : Byte)) off len h = Vector.replicate len 0 := by
  apply Vector.ext
  intro i hi
  simp [slice]

private theorem rhoZero : slice ekVec 1152 32 = Vector.replicate 32 0 := by
  have h : ekVec = Vector.replicate 1184 0 := zeros 1184#usize
  rw [h, sliceZeros]

-- Three SHAKE128 blocks suffice for each of the nine matrix entries.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem zeroMatrixHalts : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (slice ekVec 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList := by
  intro i hi j hj
  rw [rhoZero]
  interval_cases i <;> interval_cases j <;> exact ⟨168, by decide +kernel⟩

private theorem zeroDecapHalts : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (slice (dkEk (toVec 2400 dkZero.val dkZero.property)) 1152 32 ‖
      #v[(i : Byte)] ‖ #v[(j : Byte)]).toList := by
  intro i hi j hj
  have h := zeroMatrixHalts i hi j hj
  rw [rhoZero] at h
  have hz : toVec 2400 dkZero.val dkZero.property = Vector.replicate 2400 0 := zeros 2400#usize
  rw [dkEk, hz, sliceZeros, sliceZeros]
  exact h

private def rho : List Byte :=
  (rind.spec.sha3_512 (List.replicate 32 0 ++ [3])).take 32

private theorem slicePrefix (v : 𝔹 64) : (slice v 0 32).toList = v.toList.take 32 := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [slice]

private theorem rhoEq : (kgG (toVec 32 bytes32.val bytes32.property)).1.toList = rho := by
  change (slice (Spec.SHA3.sha3_512 (toVec 32 bytes32.val bytes32.property ‖ #v[(3 : Byte)])) 0 32).toList = rho
  rw [slicePrefix]
  have hh := sha3_512_congr (rind.spec.toB (List.replicate 32 0 ++ [3]))
    (toVec 32 bytes32.val bytes32.property ‖ #v[(3 : Byte)]) (by decide)
  rw [rho, rind.spec.sha3_512_eq, hh]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem zeroSeedHalts : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts ((kgG (toVec 32 bytes32.val bytes32.property)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  intro i hi j hj
  rw [vappend_toList, vappend_toList, rhoEq]
  interval_cases i <;> interval_cases j <;> exact ⟨168, by decide +kernel⟩

theorem mlkemDecoded (h : RunsSha3) : hypotheses_of% decoded_new_spec :=
  ⟨trivial, h, Unit, params, paramsAre768, ekBytes, zeroMatrixHalts, trivial⟩

theorem mlkemParse (h : RunsSha3) (hv : NoVgEncaps) : hypotheses_of% MlKemKem.parse_mitigated_fips :=
  ⟨trivial, h, hv, Unit, params, paramsAre768, ekBytes, zeroMatrixHalts, trivial⟩

theorem mlkemDecapLoad (h : RunsSha3) : hypotheses_of% from_bytes_mitigated_fips :=
  ⟨trivial, h, Unit, params, paramsAre768, dkZero, zeroDecapHalts, trivial⟩

theorem mlkemDecapParse (h : RunsSha3) : hypotheses_of% MlKemDecapKey.parse_mitigated_fips :=
  ⟨trivial, h, Unit, params, paramsAre768, dkZero, zeroDecapHalts, trivial⟩

theorem mlkemKpkeKeygen (h : RunsSha3) : hypotheses_of% kpke_keygen_fips :=
  ⟨trivial, h, Unit, params, paramsAre768, bytes32, zeroSeedHalts, trivial⟩

theorem mlkemKeygen (h : RunsSha3) : hypotheses_of% keygen_mitigated_fips :=
  ⟨trivial, h, Unit, params, paramsAre768,
    by simp [mid.mlkem.vg_key_pair, params, low.generic.mlkem768_vg.KeyPair.check], seed, zeroSeedHalts, trivial⟩

theorem mlkemEncap (h : RunsSha3) (hv : NoVgEncaps) : hypotheses_of% encaps_mitigated_fips := by
  let ek : mid.mlkem.EncapKey Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc := ⟨ekBytes, bytes32, false, none⟩
  exact ⟨trivial, h, hv, Unit, params, paramsAre768, ek, ekVec, rfl, (fun _ hd => by cases hd),
    (fun _ => zeroMatrixHalts), bytes32, trivial⟩

private theorem decodedZero (h : RunsSha3) : ∃ d : mid.mlkem.Decoded Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc,
    EkDecoded d ekVec :=
  WP.spec_exists (decoded_new_spec trivial h params paramsAre768 ekBytes zeroMatrixHalts)

theorem mlkemEncrypt (h : RunsSha3) : hypotheses_of% kpke_encrypt_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨trivial, h, Unit, params, paramsAre768, d, ekVec, hd, bytes32, bytes32, trivial⟩

private abbrev decapKey (d : mid.mlkem.Decoded Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc) :
    mid.mlkem.DecapKey Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc :=
  ⟨⟨ekBytes, bytes32, false, some d⟩, Array.repeat 3#usize (Array.repeat 384#usize 0#u8), bytes32⟩

theorem mlkemDecapsRind (h : RunsSha3) : hypotheses_of% decaps_rind_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨trivial, h, Unit, params, paramsAre768, decapKey d, d, rfl, hd, ctBytes, trivial⟩

theorem mlkemDecaps (h : RunsSha3) : hypotheses_of% decaps_mitigated_fips :=
  mlkemDecapsRind h

theorem mlkemEncapsRind (h : RunsSha3) : hypotheses_of% encaps_rind_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  obtain ⟨ek, _, hash, _, _⟩ := WP.spec_exists (encap_key_new_spec h params paramsAre768 ekBytes d)
  have hh : toVec 32 ek.h_ek.val ek.h_ek.property = H ekVec := by
    apply h_eq
    rw [MlKemCbd.toVec_toList]
    exact hash
  exact ⟨trivial, h, Unit, params, paramsAre768, ek, ekVec, hh, d, hd, bytes32, trivial⟩

theorem mlkemDecapsParsed (h : RunsSha3) : hypotheses_of% decaps_parsed_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  obtain ⟨ek, he, hash, hashed, decoded⟩ := WP.spec_exists (encap_key_new_spec h params paramsAre768 ekBytes d)
  let key := { decapKey d with ek_pke := ek }
  let D := dkBytes key.dk_pke ek.bytes ek.h_ek key.z
  have hf : (key.dk_pke.val.flatMap (·.val)).length = 1152 := by
    rw [flat_length, key.dk_pke.property]; rfl
  have hekl : ek.bytes.val.length = 1184 := ek.bytes.property
  have hhl : ek.h_ek.val.length = 32 := ek.h_ek.property
  have hE : dkEk D = toVec 1184 ek.bytes.val ek.bytes.property := by
    unfold dkEk D dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, hf, hekl]
  have hH : slice D 2336 32 = toVec 32 ek.h_ek.val ek.h_ek.property := by
    unfold D dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, List.drop_append, hf, hekl, hhl]
  have hh : toVec 32 ek.h_ek.val ek.h_ek.property = H (dkEk D) := by
    apply h_eq
    rw [hE, MlKemCbd.toVec_toList, he]
    exact hash
  refine ⟨trivial, h, Unit, params, paramsAre768, key, D, (decapsKeyCheck_iff D).2 ?_,
    ⟨rfl, hE.symm, hh, hashed, d, decoded, ?_⟩, ctBytes, trivial⟩
  · rw [hH, hh]
  · rw [hE, he]
    exact hd

end rind.aarch64.witness
