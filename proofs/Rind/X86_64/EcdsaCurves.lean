module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Buffer
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.nist

/-!
# The signature API's ECDSA on one curve

The translated `ecdsa::PublicKey` and `KeyPair` match on their algorithm's
curve, hash, and encoding. These names for each curve's and hash's impls, and
these equations, which say what the matches run for a known algorithm, let
each curve's proofs start below them. `admin/prove` writes the other targets'
copies by renaming this one.
-/

/- P-521's `Curve` impl reaches its comb table, one 27 by 288 literal which
Lean's compiler leaves uncompiled, so what names it is noncomputable. Nothing
here is run. -/
noncomputable section

namespace rind.x86_64

/-- P-256's `Curve` impl. -/
abbrev P256C : high.curve.Curve high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey
    mid.p256.Scalar :=
  high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-256's `SignatureHash` impl. -/
abbrev Sha256Sig := high.hash.Sha256.Insts.RindHighHashSignatureHashSha256ContextSha256State

/-- P-384's `Curve` impl. -/
abbrev P384C : high.curve.Curve high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey
    mid.p384.Scalar :=
  high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-384's `SignatureHash` impl. -/
abbrev Sha384Sig := high.hash.Sha384.Insts.RindHighHashSignatureHashSha384ContextSha384State

/-- P-521's `Curve` impl. -/
abbrev P521C : high.curve.Curve high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey
    mid.p521.Scalar :=
  high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-512's `SignatureHash` impl. -/
abbrev Sha512Sig := high.hash.Sha512.Insts.RindHighHashSignatureHashSha512ContextSha512State

/-- An ECDSA signing key on P-256. -/
abbrev P256SigningKey :=
  high.ecdsa.SigningKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar

/-- An ECDSA verifying key on P-256. -/
abbrev P256VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar

/-- An ECDSA signing key on P-384. -/
abbrev P384SigningKey :=
  high.ecdsa.SigningKey high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey mid.p384.Scalar

/-- An ECDSA verifying key on P-384. -/
abbrev P384VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey mid.p384.Scalar

/-- An ECDSA signing key on P-521. -/
abbrev P521SigningKey :=
  high.ecdsa.SigningKey high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey mid.p521.Scalar

/-- An ECDSA verifying key on P-521. -/
abbrev P521VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey mid.p521.Scalar

/-- P-256's `EcdsaCurve` impl. -/
abbrev P256E : high.signature.ecdsa.EcdsaCurve high.curve.P256 mid.p256.StaticPrivateKey
    mid.p256.VerifyingKey mid.p256.Scalar :=
  high.curve.P256.Insts.RindHighSignatureEcdsaEcdsaCurveStaticPrivateKeyVerifyingKeyScalar

/-- P-384's `EcdsaCurve` impl. -/
abbrev P384E : high.signature.ecdsa.EcdsaCurve high.curve.P384 mid.p384.StaticPrivateKey
    mid.p384.VerifyingKey mid.p384.Scalar :=
  high.curve.P384.Insts.RindHighSignatureEcdsaEcdsaCurveStaticPrivateKeyVerifyingKeyScalar

/-- P-521's `EcdsaCurve` impl. -/
abbrev P521E : high.signature.ecdsa.EcdsaCurve high.curve.P521 mid.p521.StaticPrivateKey
    mid.p521.VerifyingKey mid.p521.Scalar :=
  high.curve.P521.Insts.RindHighSignatureEcdsaEcdsaCurveStaticPrivateKeyVerifyingKeyScalar

namespace high.signature.ecdsa
open rind.x86_64.nist.high.signature.ecdsa

/-- `ZeroableRef::get` of a reference no drop has wiped. -/
theorem zeroable_get {T : Type} (x : T) : nist.low.generic.zeroise.ZeroableRef.get (some x) = ok x := rfl

/-- What `KeyPair::load_curve` loads `source`'s private key with. -/
def signing {C Priv Pub S : Type} (curve : high.curve.Curve C Priv Pub S) :
    EcdsaSource → Result (core.result.Result (high.ecdsa.SigningKey C Priv Pub S) error.Error)
  | .Generate => high.ecdsa.SigningKey.generate curve
  | .Pkcs8 der => high.ecdsa.SigningKey.from_pkcs8_der curve der
  | .Sec1 der => high.ecdsa.SigningKey.from_sec1_der curve der
  | .Scalar scalar public_key =>
    high.ecdsa.SigningKey.from_private_key_and_public_key curve scalar public_key

/-- What `KeyPair::load_curve` makes of a loaded private key: its public key,
parsed as its own point, and both bound to `alg`. -/
def attach {C Priv Pub S : Type} (E : EcdsaCurve C Priv Pub S) (alg : SigningAlgorithm)
    (signing : high.ecdsa.SigningKey C Priv Pub S) : Result (core.result.Result KeyPair error.Error) := do
  let point ← high.ecdsa.SigningKey.public_key_uncompressed E.curveCurveInst signing
  let s ← high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref point
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed E.curveCurveInst s
  match r with
  | .Err e => ok (.Err e)
  | .Ok vk =>
    let key ← E.key vk
    let pair ← E.pair signing
    let pk : PublicKey := { key := key, algorithm := some alg.verification, point := point }
    ok (.Ok { key := pair, algorithm := some alg, «public» := pk })

theorem load_curve_eq {C Priv Pub S : Type} (E : EcdsaCurve C Priv Pub S) (alg : SigningAlgorithm)
    (source : EcdsaSource) :
    KeyPair.load_curve E alg source = (do
      let r ← signing E.curveCurveInst source
      match r with
      | .Err e => ok (.Err e)
      | .Ok signing => attach E alg signing) := by
  unfold KeyPair.load_curve
  cases source <;> simp only [signing]
  all_goals
    congr 1
    funext r
    rcases r with signing | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, attach]
      congr 1; funext point
      congr 1; funext s
      congr 1; funext r
      rcases r with vk | e <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, nist.low.generic.zeroise.ZeroableRef.new]
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem load_p256 (alg : SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P256) (source : EcdsaSource) :
    KeyPair.load alg source = (do
      let r ← signing P256C source
      match r with
      | .Err e => ok (.Err e)
      | .Ok signing => attach P256E alg signing) := by
  unfold KeyPair.load
  rw [hc]
  change KeyPair.load_curve P256E alg source = _
  rw [load_curve_eq]
  congr 1
  funext r
  cases r <;> rfl

theorem load_p384 (alg : SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P384) (source : EcdsaSource) :
    KeyPair.load alg source = (do
      let r ← signing P384C source
      match r with
      | .Err e => ok (.Err e)
      | .Ok signing => attach P384E alg signing) := by
  unfold KeyPair.load
  rw [hc]
  change KeyPair.load_curve P384E alg source = _
  rw [load_curve_eq]
  congr 1
  funext r
  cases r <;> rfl

theorem load_p521 (alg : SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P521) (source : EcdsaSource) :
    KeyPair.load alg source = (do
      let r ← signing P521C source
      match r with
      | .Err e => ok (.Err e)
      | .Ok signing => attach P521E alg signing) := by
  unfold KeyPair.load
  rw [hc]
  change KeyPair.load_curve P521E alg source = _
  rw [load_curve_eq]
  congr 1
  funext r
  cases r <;> rfl

/-- A fixed-length signature, in the `Buffer` that holds it. -/
theorem sign_with_fixed {C H Priv Pub S Ctx St : Type} (curve : high.curve.Curve C Priv Pub S)
    (hash : high.hash.SignatureHash H Ctx St) (key : high.ecdsa.SigningKey C Priv Pub S) (message : Slice U8) :
    sign_with curve hash key .Fixed message = (do
      let (r, _) ← high.ecdsa.SigningKey.sign curve hash key message (Array.repeat 141#usize 0#u8).to_slice
      match r with
      | .Err e => ok (.Err e)
      | .Ok signature =>
        let buffer ← high.signature.Buffer.from_slice 141#usize signature
        ok (.Ok buffer)) := by
  unfold sign_with
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  congr 1
  funext ⟨r, _⟩
  rcases r with s | e <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end high.signature.ecdsa

end rind.x86_64

end
