module
public import Rind.HypothesisWitness
public import Rind.X86_64.MlKemCbd
public import Rind.X86_64.MlKemGeneric
@[expose] public section

open Aeneas Aeneas.Std Spec Spec.MLKEM rind.spec.mlkem

namespace rind.x86_64.witness
open rind.x86_64.mlkem

private abbrev zeroCoeffs := Array.repeat 256#usize 0#i16

private theorem holdsZero : MlKemCoding.Holds 0 3328 256 zeroCoeffs.val 0 := by
  intro i hi
  rw [Array.repeat_val, List.getElem!_replicate _ (show i < (256#usize).val from hi)]
  simp [hi]

theorem mlkemDecompress : hypotheses_of% MlKemCoding.decompress_spec :=
  ⟨4#usize, 128#usize, by decide, by decide, Array.repeat 128#usize 0#u8, zeroCoeffs, trivial⟩

theorem mlkemToMessage : hypotheses_of% MlKemCoding.to_message_bits_spec :=
  ⟨(zeroCoeffs, ()), 0, holdsZero, trivial⟩

theorem mlkemCbd2 : hypotheses_of% MlKemCoding.sample_cbd2_spec :=
  ⟨η₂, rfl, Array.repeat 128#usize 0#u8, zeroCoeffs, trivial⟩

theorem mlkemCbd3 : hypotheses_of% MlKemCoding.sample_cbd3_spec :=
  ⟨η₁ .ML_KEM_512, rfl, Array.repeat 192#usize 0#u8, zeroCoeffs, trivial⟩

theorem mlkemSample (h : RunsSha3) : hypotheses_of% MlKemCbd.sample_poly_cbd_spec :=
  ⟨h, 2#usize, η₂, 2, rfl, rfl, Array.repeat 32#usize 0#u8, 0#u8, (Array.repeat 1#usize zeroCoeffs).to_slice,
    (Array.repeat 0#usize zeroCoeffs).to_slice, (Array.repeat 0#usize zeroCoeffs).to_slice, by decide, trivial⟩

-- COPY-BEGIN x86_64
theorem mlkemCompress : hypotheses_of% MlKemGeneric.compress_spec :=
  ⟨4#usize, Or.inl rfl, 128#usize, rfl, Array.repeat 128#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

theorem mlkemCompress4 : hypotheses_of% MlKemGeneric.mlkem_compress_d4_spec :=
  ⟨Array.repeat 128#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

theorem mlkemCompress5 : hypotheses_of% MlKemGeneric.mlkem_compress_d5_spec :=
  ⟨Array.repeat 160#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

theorem mlkemCompress10 : hypotheses_of% MlKemGeneric.mlkem_compress_d10_spec :=
  ⟨Array.repeat 320#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩

theorem mlkemCompress11 : hypotheses_of% MlKemGeneric.mlkem_compress_d11_spec :=
  ⟨Array.repeat 352#usize 0#u8, zeroCoeffs, 0, holdsZero, trivial⟩
-- COPY-END x86_64

theorem mlkemFromBytes : hypotheses_of% MlKemGeneric.mlkem_frombytes_spec :=
  ⟨zeroCoeffs, Array.repeat 384#usize 0#u8, trivial⟩

end rind.x86_64.witness
