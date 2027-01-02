module
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P384Agreement
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-384 PKCS#8 and SEC 1 keys, over the curve proof. -/

set_option exponentiation.threshold 400

namespace rind.x86_64

namespace P384

/-- A key and its public key, as `impl Algorithm for EcdhP384` loads them, for
the scalar `d`. -/
def AgreeLoaded (kp : mid.p384.PrivateKey × high.agreement.Point mid.p384.PublicKey 97#usize) (d : Nat) : Prop :=
  wordsNat kp.1.scalar.val = d ∧ p384Peer (p384Pow p384G d) kp.2

/-- What a load makes of a decoded SEC 1 key. -/
theorem decoded_spec (h : Runs) (hvg : RunsP384) (d : high.sec1.Decoded) :
    high.agreement.p384_decoded d ⦃ r =>
      ecLoad n384 p384PublicKey x962Compress384 AgreeLoaded d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  unfold high.agreement.p384_decoded
  step with from_bytes_spec d.private_key as ⟨r1, hr1⟩
  unfold ecLoad
  split_ifs at hr1 ⊢ with hrange
  · obtain ⟨k, rfl, hk⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hlt : wordsNat k.scalar.val < n384 := hk ▸ hrange.2
    obtain ⟨x, y, hq, hc⟩ := p384_g_mult (wordsNat k.scalar.val) (hk ▸ hrange.1) hlt
    step with public_key_spec h hvg k x y hlt hq hc as ⟨pt, hpt⟩
    step with point_spec h pt _ hc hpt as ⟨pk, hpk⟩
    rw [← hq, hk] at hpk
    have hs := hpk.encoded
    rcases hpub' : d.public_key with _ | enc
    · simp only [WP.spec_ok, Option.map_none]
      refine ⟨pk.encoded.val, hs, ?_⟩
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, hk, hpk⟩
    · simp only [Option.map_some, lift, bind_ok]
      step with is_own_public_key_spec pk.encoded.to_slice enc _ (by rwa [Array.val_to_slice]) as ⟨b, hb⟩
      rw [Array.val_to_slice] at hb
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨pk.encoded.val, hs, ?_⟩
        rw [ite_eq_left (by simpa using hb.mp hbt)]
        exact ⟨_, rfl, hk, hpk⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨pk.encoded.val, hs, ?_⟩
        rw [ite_eq_right (by simpa using fun h => hbf (hb.mpr h))]
        trivial
  · subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_pkcs8_spec (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    p384Algorithm.from_pkcs8 () der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 AgreeLoaded
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val r ⦄ := by
  simp only [high.agreement.EcdhP384.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey97ArrayU848ArrayU848.from_pkcs8]
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_sec1_spec (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    p384NistCurve.from_sec1 () der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 AgreeLoaded
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val r ⦄ := by
  simp only [high.agreement.EcdhP384.Insts.RindHighAgreementNistCurvePrivateKeyPointPublicKey97ArrayU848ArrayU848.from_sec1]
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end P384

/-- A P-384 agreement key loaded from PKCS#8: refused unless its DER decodes,
as `decodeSec1Pkcs8` states, to a key on P-384 whose private key, read
big-endian, is in [1, n), with no public key or its own, and otherwise that
key. -/
theorem p384_from_pkcs8
    (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.agreement.PrivateKey.from_pkcs8 p384Algorithm der ⦃ key =>
      ecLoadDer n384 p384PublicKey x962Compress384 (fun key d => p384Key d key)
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.PrivateKey.from_pair
  step with P384.load_pkcs8_spec h hvg der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ecLoadDer_ok_map (fun _ hd => hd) hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- A P-384 agreement key loaded from SEC 1: as `p384_from_pkcs8`, decoded as
`decodeSec1` states. -/
theorem p384_from_sec1
    (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.agreement.PrivateKey.from_sec1 p384NistCurve der ⦃ key =>
      ecLoadDer n384 p384PublicKey x962Compress384 (fun key d => p384Key d key)
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val key ⦄ := by
  unfold high.agreement.PrivateKey.from_sec1 high.agreement.PrivateKey.from_pair
  step with P384.load_sec1_spec h hvg der as ⟨r, hr⟩
  rcases r with ⟨k, pk⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ecLoadDer_ok_map (fun _ hd => hd) hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      WP.spec_ok]
    exact ecLoadDer_err_map hr

end rind.x86_64
