module
public import Rind.X86_64.Nist.Funs
public import Rind.Der.Keys
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

namespace rind.x86_64

theorem p256_oid_spec :
    high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      o = rind.der.prime256v1Oid ⦄ := by
  unfold high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.id_prime256v1_spec as ⟨o, ho⟩
  rw [ho]
  exact rind.der.oid_clone_spec _

theorem p384_oid_spec :
    high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid ⦃ o =>
      o = rind.der.secp384r1Oid ⦄ := by
  unfold high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  step with rind.der.secp384r1_spec as ⟨o, ho⟩
  rw [ho]
  exact rind.der.oid_clone_spec _

export rind.der (sec1_decode_spec sec1_decode_pkcs8_spec)

end rind.x86_64
