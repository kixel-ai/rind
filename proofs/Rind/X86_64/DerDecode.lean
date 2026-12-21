module
public import Rind.X86_64.DerLink
public import Rind.Der.Keys
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64

/-! ## `Rind.Der`'s decoders, here -/

theorem oidToDer_oidOfDer (o : rind.der.high.asn1.ObjectId) : oidToDer (oidOfDer o) = o := rfl

theorem p256_oid_spec :
    high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      oidToDer o = rind.der.prime256v1Oid ⦄ := by
  unfold high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.id_prime256v1_spec as ⟨o, ho⟩
  simp [oidToDer_oidOfDer, ho]

theorem p384_oid_spec :
    high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      oidToDer o = rind.der.secp384r1Oid ⦄ := by
  unfold high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.secp384r1_spec as ⟨o, ho⟩
  simp [oidToDer_oidOfDer, ho]

theorem sec1_decode_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode der curve ⦃ r => match r with
      | .Ok d => rind.der.decodeSec1 (oidToDer curve) der.val =
          some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => rind.der.decodeSec1 (oidToDer curve) der.val = none ⦄ := by
  unfold high.sec1.decode
  step with rind.der.sec1_decode_spec der (oidToDer curve) as ⟨r, hr⟩
  rcases r with d | e <;> simpa [decodedOfDer] using hr

theorem sec1_decode_pkcs8_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode_pkcs8 der curve ⦃ r => match r with
      | .Ok d => rind.der.decodeSec1Pkcs8 (oidToDer curve) der.val =
          some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => rind.der.decodeSec1Pkcs8 (oidToDer curve) der.val = none ⦄ := by
  unfold high.sec1.decode_pkcs8
  step with rind.der.sec1_decode_pkcs8_spec der (oidToDer curve) as ⟨r, hr⟩
  rcases r with d | e <;> simpa [decodedOfDer] using hr

end rind.x86_64
