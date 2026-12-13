module
public import Rind.HypothesisWitness
public import Rind.X86_64.OprfP384
public import Rind.X86_64.VrfP256
public import Rind.X86_64.VrfEdwards
public import Rind.X86_64.FrostWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.curves rind.x86_64.nist rind.x86_64.curve25519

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
abbrev one256 : mid.p256.Scalar := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

theorem one256Rep : SRep 1 one256 := ⟨by decide +kernel, by simp [rind.spec.n256]⟩

/-- The P-256 generator in Montgomery form. -/
abbrev gen256 : mid.p256.Point :=
  ⟨Array.make 8#usize [0x79e730d418a9143c#u64, 0x75ba95fc5fedb601#u64, 0x79fb732b77622510#u64,
    0x18905f76a53755c6#u64, 0xddf25357ce95560a#u64, 0x8b4ab8e4ba19e45c#u64, 0xd2e88688dd21f325#u64,
    0x8571ff1825885d85#u64]⟩

theorem gen256Rep : ERep (1 • gen) gen256 := by
  rw [one_nsmul]
  show _ ∧ _ ∧ _ = (nist.fromM (toM p256G)).getD (0, 0)
  rw [fromM_toM p256OnCurve_G]
  decide +kernel

theorem serialize_gen256 : p256Sha256.serialize (1 • p256Sha256.generator) =
    compress (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
      0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5) := by
  rw [one_nsmul]
  show compress ((nist.fromM (toM p256G)).getD (0, 0)) = _
  rw [fromM_toM p256OnCurve_G]
  rfl

theorem len256 : (p256Sha256.serialize (1 • p256Sha256.generator)).length = (33#usize : Usize).val := by
  rw [serialize_gen256]; rfl

private theorem key256 : KeyHolds (.P256 ⟨one256⟩) 1 := ⟨_, rfl, one256Rep⟩

/-- The VOPRF server key 1, whose public key is the generator. -/
private noncomputable abbrev vkey256 : high.oprf.voprf.ServerKey :=
  ⟨.P256 ⟨one256⟩, .P256 ⟨gen256, bytesOf 67#usize 33#usize (p256Sha256.serialize (1 • p256Sha256.generator))
    len256 (by simp)⟩⟩

private theorem vkey256Holds : VKeyHolds vkey256 1 :=
  ⟨_, _, rfl, one256Rep, one_ne_zero, gen256Rep, bytesOf_holds 67#usize 33#usize _ len256 (by simp)⟩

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
private abbrev curve (c : EdChecks) : Msm.MsmRuns ∧ Edwards25519.MulAvx2 := ⟨c.1.2.2, mulAvx2 c⟩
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

/-! ## VRF over P-256

The key pair holding 1 reuses the OPRF generator fixture. Loading and hashing
take empty or zero inputs. -/

namespace vrfP256

open frost (emptyBytes)
open oprf OprfP256 VrfP256

/-- The generator's compressed encoding. -/
private noncomputable abbrev genBytes : Std.Array U8 33#usize := Array.from _ len256

private abbrev zeros : Std.Array U8 33#usize := Array.repeat 33#usize 0#u8

theorem encodeToCurve (h : Runs) (sha : Sha256Checks) : hypotheses_of% VrfP256.encode_to_curve_spec :=
  ⟨h, sha256Blocks sha, zeros, emptyBytes, by simp, trivial⟩

theorem proofToHash (sha : Sha256Checks) : hypotheses_of% VrfP256.proof_to_hash_spec :=
  ⟨sha256Blocks sha, zeros, trivial⟩

theorem fromSeed (h : Runs) : hypotheses_of% VrfP256.from_seed_spec :=
  ⟨h, ⟨.P256Sha256Tai⟩, rfl, emptyBytes, trivial⟩

theorem publicKeyNew (h : Runs) : hypotheses_of% VrfP256.public_key_new_spec :=
  ⟨h, ⟨.P256Sha256Tai⟩, rfl, emptyBytes, trivial⟩

theorem prove (h : Runs) (sha : Sha256Checks) : hypotheses_of% VrfP256.prove_spec :=
  ⟨h, sha256Blocks sha, ⟨.P256 one256, .P256 genBytes gen256⟩, 1,
    ⟨_, _, _, rfl, one256Rep, Nat.one_pos, Array.from_val _ _, gen256Rep⟩, emptyBytes, by simp, trivial⟩

theorem verify (h : Runs) (sha : Sha256Checks) : hypotheses_of% VrfP256.verify_spec :=
  ⟨h, sha256Blocks sha, .P256 genBytes gen256, genBytes.val,
    ⟨_, _, _, rfl, rfl, by rw [Array.from_val]; exact decompress_compress _ (by rw [one_nsmul]; exact generator_ne),
      gen256Rep⟩,
    emptyBytes, emptyBytes, by simp, trivial⟩

end vrfP256

/-! ## VRF over Edwards25519

Hashing and loading take empty or zero inputs, and `proof_to_hash` the
identity point in extended coordinates. -/

namespace vrfEdwards

open frost (emptyBytes)
open rind.x86_64.curve25519

private noncomputable abbrev point : curve25519.edwards.Point := 0

private abbrev one : ZMod curve25519.p := 1

/-- The identity in extended coordinates with `Z = 1`. -/
private noncomputable abbrev identity : mid.edwards25519.Point :=
  Fe25519.pack (Fe25519.repr (point.x * one)) (Fe25519.repr (point.y * one)) (Fe25519.repr one)
    (Fe25519.repr (point.x * point.y * one))

private noncomputable abbrev group : EdG := ⟨ofDalek point, edOnCurve_ofDalek point⟩

private theorem identityRep : Msm.Rep group identity.val := exProjective_pack point one one_ne_zero

theorem encodeToCurve (h : Runs) (hs : RunsSha512) : hypotheses_of% Edwards25519.encode_to_curve_spec :=
  ⟨h, hs, Array.repeat 32#usize 0#u8, emptyBytes, by simp, trivial⟩

theorem proofToHash (h : Runs) (hs : RunsSha512) : hypotheses_of% Edwards25519.proof_to_hash_spec :=
  ⟨h, hs, identity, group, identityRep, trivial⟩

theorem fromSeed (h : Runs) (hs : RunsSha512) : hypotheses_of% Edwards25519.from_seed_spec :=
  ⟨h, hs, ⟨.Edwards25519Sha512Tai⟩, rfl, emptyBytes, trivial⟩

theorem publicKeyNew (h : Runs) : hypotheses_of% Edwards25519.public_key_new_spec :=
  ⟨h, ⟨.Edwards25519Sha512Tai⟩, rfl, emptyBytes, trivial⟩

end vrfEdwards

end rind.x86_64.witness
