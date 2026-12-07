module
public import Rind.HypothesisWitness
public import Rind.X86_64.OprfP384
public import Rind.X86_64.FrostWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

/-! ## OPRF server keys and public keys

Each suite's server key holds the scalar 1. Derivation and public-key parsing
take empty inputs, which every return path covers. -/

namespace oprf

open frost (emptyBytes)

/-- `l` followed by zeros in an OPRF byte buffer. -/
def bytesOf (N len : Usize) (l : List U8) (hl : l.length = len.val) (hN : len.val ≤ N.val) :
    high.oprf.Bytes N :=
  ⟨Array.from (l ++ List.replicate (N.val - l.length) 0#u8) (by simp; omega), len⟩

theorem bytesOf_holds (N len : Usize) (l : List U8) (hl : l.length = len.val) (hN : len.val ≤ N.val) :
    Oprf.Holds (bytesOf N len l hl hN) l :=
  ⟨hN, by simp [bytesOf, ← hl], hl⟩

/-! ### P-256 -/

section
open OprfP256

/-- The P-256 scalar 1. -/
private abbrev one256 : mid.p256.Scalar := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

private theorem key256 : KeyHolds (.P256 ⟨one256⟩) 1 :=
  ⟨_, rfl, by decide +kernel, by simp [rind.spec.n256]⟩

theorem p256ServerDerive (h : Runs) (sha : Sha256Checks) : hypotheses_of% OprfP256.server_derive :=
  ⟨h, sha256Blocks sha, ⟨.P256Sha256⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

theorem p256ServerBlindEvaluate (h : Runs) (sha : Sha256Checks) :
    hypotheses_of% OprfP256.server_blind_evaluate :=
  ⟨h, sha256Blocks sha, _, 1, key256, emptyBytes, trivial⟩

theorem p256ServerEvaluate (h : Runs) (sha : Sha256Checks) : hypotheses_of% OprfP256.server_evaluate :=
  ⟨h, sha256Blocks sha, _, 1, key256, emptyBytes, trivial⟩

theorem p256VoprfServerDerive (h : Runs) (sha : Sha256Checks) :
    hypotheses_of% OprfP256.voprf_server_derive :=
  ⟨h, sha256Blocks sha, ⟨.P256Sha256⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

/-- The P-256 generator in Montgomery form. -/
private abbrev gen256 : mid.p256.Point :=
  ⟨Array.make 8#usize [0x79e730d418a9143c#u64, 0x75ba95fc5fedb601#u64, 0x79fb732b77622510#u64,
    0x18905f76a53755c6#u64, 0xddf25357ce95560a#u64, 0x8b4ab8e4ba19e45c#u64, 0xd2e88688dd21f325#u64,
    0x8571ff1825885d85#u64]⟩

private theorem serialize_gen256 : p256Sha256.serialize (1 • p256Sha256.generator) =
    compress (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
      0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5) := by
  rw [one_nsmul]
  show compress ((nist.fromM (toM p256G)).getD (0, 0)) = _
  rw [fromM_toM p256OnCurve_G]
  rfl

private theorem len256 : (p256Sha256.serialize (1 • p256Sha256.generator)).length = (33#usize : Usize).val := by
  rw [serialize_gen256]; rfl

/-- The VOPRF server key 1, whose public key is the generator. -/
private noncomputable abbrev vkey256 : high.oprf.voprf.ServerKey :=
  ⟨.P256 ⟨one256⟩, .P256 ⟨gen256, bytesOf 67#usize 33#usize (p256Sha256.serialize (1 • p256Sha256.generator))
    len256 (by simp)⟩⟩

private theorem vkey256Holds : VKeyHolds vkey256 1 := by
  refine ⟨_, _, rfl, ⟨by decide +kernel, by simp [rind.spec.n256]⟩, one_ne_zero, ?_,
    bytesOf_holds 67#usize 33#usize _ len256 (by simp)⟩
  rw [one_nsmul]
  show _ ∧ _ ∧ _ = (nist.fromM (toM p256G)).getD (0, 0)
  rw [fromM_toM p256OnCurve_G]
  decide +kernel

theorem p256VoprfServerEvaluate (h : Runs) (sha : Sha256Checks) :
    hypotheses_of% OprfP256.voprf_server_evaluate :=
  ⟨h, sha256Blocks sha, _, 1, vkey256Holds, emptyBytes, trivial⟩

theorem p256PublicKeyNew (h : Runs) (sha : Sha256Checks) : hypotheses_of% OprfP256.public_key_new :=
  ⟨h, sha256Blocks sha, ⟨.P256Sha256⟩, rfl, emptyBytes, trivial⟩
end

/-! ### P-384 -/

section
open OprfP384

/-- The P-384 scalar 1. -/
private abbrev one384 : mid.p384.Scalar :=
  Array.make 6#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]

private theorem key384 : KeyHolds (.P384 ⟨one384⟩) 1 :=
  ⟨_, rfl, by decide +kernel, by simp [n384]⟩

theorem p384ServerDerive (h : Runs) (sha : RunsSha512) : hypotheses_of% OprfP384.server_derive :=
  ⟨h, sha, ⟨.P384Sha384⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

theorem p384ServerBlindEvaluate (h : Runs) (sha : RunsSha512) :
    hypotheses_of% OprfP384.server_blind_evaluate :=
  ⟨h, sha, _, 1, key384, emptyBytes, trivial⟩

theorem p384ServerEvaluate (h : Runs) (sha : RunsSha512) : hypotheses_of% OprfP384.server_evaluate :=
  ⟨h, sha, _, 1, key384, emptyBytes, trivial⟩

theorem p384VoprfServerDerive (h : Runs) (sha : RunsSha512) :
    hypotheses_of% OprfP384.voprf_server_derive :=
  ⟨h, sha, ⟨.P384Sha384⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

/-- The P-384 generator in Montgomery form. -/
private abbrev gen384 : mid.p384.Point :=
  ⟨Array.make 12#usize [0x3dd0756649c0b528#u64, 0x20e378e2a0d6ce38#u64, 0x879c3afc541b4d6e#u64,
    0x6454868459a30eff#u64, 0x812ff723614ede2b#u64, 0x4d3aadc2299e1513#u64, 0x23043dad4b03a4fe#u64,
    0xa1bfa8bf7bb4a9ac#u64, 0x8bade7562e83b050#u64, 0xc6c3521968f4ffd9#u64, 0xdd8002263969a840#u64,
    0x2b78abc25a15c5e9#u64]⟩

private theorem serialize_gen384 : p384Sha384.serialize (1 • p384Sha384.generator) =
    compress (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
      0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f) := by
  rw [one_nsmul]
  show compress ((nist.fromM (toM p384G)).getD (0, 0)) = _
  rw [fromM_toM p384OnCurve_G]
  rfl

private theorem len384 : (p384Sha384.serialize (1 • p384Sha384.generator)).length = (49#usize : Usize).val := by
  rw [serialize_gen384]; rfl

/-- The VOPRF server key 1, whose public key is the generator. -/
private noncomputable abbrev vkey384 : high.oprf.voprf.ServerKey :=
  ⟨.P384 ⟨one384⟩, .P384 ⟨gen384, bytesOf 67#usize 49#usize (p384Sha384.serialize (1 • p384Sha384.generator))
    len384 (by simp)⟩⟩

private theorem vkey384Holds : VKeyHolds vkey384 1 := by
  refine ⟨_, _, rfl, ⟨by decide +kernel, by simp [n384]⟩, one_ne_zero, ?_,
    bytesOf_holds 67#usize 49#usize _ len384 (by simp)⟩
  rw [one_nsmul]
  show _ ∧ _ ∧ _ = (nist.fromM (toM p384G)).getD (0, 0)
  rw [fromM_toM p384OnCurve_G]
  decide +kernel

theorem p384VoprfServerEvaluate (h : Runs) (sha : RunsSha512) :
    hypotheses_of% OprfP384.voprf_server_evaluate :=
  ⟨h, sha, _, 1, vkey384Holds, emptyBytes, trivial⟩

theorem p384PublicKeyNew (h : Runs) (sha : RunsSha512) : hypotheses_of% OprfP384.public_key_new :=
  ⟨h, sha, ⟨.P384Sha384⟩, rfl, emptyBytes, trivial⟩
end

/-! ### ristretto255

The x86_64 suite takes the same checks as FROST's Ed25519 suite. -/

section
open OprfRistretto frostEdwards

/-- The edwards25519 scalar 1. -/
private abbrev one25519 : mid.edwards25519.Scalar := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

private theorem key25519 : KeyHolds (.Ristretto255 ⟨one25519⟩) 1 :=
  ⟨_, rfl, by decide +kernel, by simp [n25519]⟩

-- BEGIN x86_64
/-- The checks after SHA-512 that the x86_64 suite takes. -/
private abbrev curve (c : EdChecks) : Msm.MsmS2n ∧ Edwards25519.MulAvx2 := ⟨c.1.2.2, mulAvx2 c⟩
-- END x86_64

theorem ristrettoServerDerive (c : EdChecks) : hypotheses_of% OprfRistretto.server_derive := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨(curve c).1, (curve c).2, ?_⟩
  -- END x86_64
  exact ⟨⟨.Ristretto255Sha512⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

theorem ristrettoServerBlindEvaluate (c : EdChecks) :
    hypotheses_of% OprfRistretto.server_blind_evaluate := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨(curve c).1, (curve c).2, ?_⟩
  -- END x86_64
  exact ⟨_, 1, key25519, emptyBytes, trivial⟩

theorem ristrettoServerEvaluate (c : EdChecks) : hypotheses_of% OprfRistretto.server_evaluate := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨(curve c).1, (curve c).2, ?_⟩
  -- END x86_64
  exact ⟨_, 1, key25519, emptyBytes, trivial⟩

theorem ristrettoVoprfServerDerive (c : EdChecks) :
    hypotheses_of% OprfRistretto.voprf_server_derive := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨(curve c).1, (curve c).2, ?_⟩
  -- END x86_64
  exact ⟨⟨.Ristretto255Sha512⟩, rfl, emptyBytes, emptyBytes, by simp, trivial⟩

theorem ristrettoPublicKeyNew (c : EdChecks) : hypotheses_of% OprfRistretto.public_key_new := by
  refine ⟨edRuns c, edSha c, ?_⟩
  -- BEGIN x86_64
  refine ⟨(curve c).1, (curve c).2, ?_⟩
  -- END x86_64
  exact ⟨⟨.Ristretto255Sha512⟩, rfl, emptyBytes, trivial⟩
end

end oprf

end rind.x86_64.witness
