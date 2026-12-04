import Rind.HypothesisWitness
import Rind.Aarch64.MlKemPke

open Aeneas Aeneas.Std Result Spec Spec.MLKEM rind.spec.mlkem
open rind.aarch64.MlKemCoding rind.aarch64.MlKemPoly rind.aarch64.MlKemRoutines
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

private theorem montZero : Mont zeroCoeffs.val 0 := by
  intro i hi
  have h := (holdsZero i hi).2.2
  rw [zeroCoeff i hi] at h ⊢
  simpa using h

theorem mlkemToMont : hypotheses_of% mlkem_tomont_spec :=
  ⟨zeroCoeffs, 0, montZero, trivial⟩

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
  ⟨3#usize, Unit, fixedArray _ _, fixedArrayIs _ _, ⟨⟩, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact fun j hj => (holdsZero j hj).2.2, trivial⟩

theorem mlkemInverseNtt : hypotheses_of% inverse_ntt_spec :=
  ⟨3#usize, _, _, vector, fixedArrayIs _ _, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact montZero, trivial⟩

theorem mlkemToBytes : hypotheses_of% to_bytes_spec :=
  ⟨3#usize, _, vector, fixedArrayIs _ _, fixedArrayIs _ _, polys, fun _ => 0,
    fun i hi => by rw [zeroPoly i hi]; exact holdsZero, trivial⟩

open MlKemPke

-- K-PKE decryption only uses the constants and array operations.
private def params : mid.mlkem.Params Unit Vec Mat EkBytes CtBytes DkBytes Cache Enc where
  K := ok 3#usize
  ETA1 := ok 2#usize
  DU := ok 10#usize
  DV := ok 4#usize
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  VectorInst := vector
  FixedArraySelf_MatrixArrayI16256Inst := fixedArray _ _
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
  ⟨Unit, params, paramsAre768,
    ⟨⟨ekBytes, bytes32, false, none⟩, Array.repeat 3#usize (Array.repeat 384#usize 0#u8), bytes32⟩,
    ctBytes, trivial⟩

end rind.aarch64.witness
