module
public import Rind.X86_64.Curves.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.nist rind.x86_64.curves

/-!
# The agreement API's NIST dispatch

Each `PrivateKey` function matches on its algorithm or its key, and calls the
curve's own code.
-/

namespace rind.x86_64

private theorem bind_eq_self {T : Type} (m : Result T) (f : T → Result T)
    (hf : ∀ r, f r = ok r) : (do let r ← m; f r) = m := by
  simp [hf]

namespace P256

theorem generate_dispatch :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P256 =
      high.agreement.PrivateKey.generate_on high.curve.P256.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P256 := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P256
  rfl

theorem load_dispatch (source : high.agreement.Source) :
    high.agreement.PrivateKey.load high.agreement.ECDH_P256 source =
      high.agreement.PrivateKey.load_on high.curve.P256.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P256 source := by
  unfold high.agreement.PrivateKey.load high.agreement.ECDH_P256
  rfl

theorem agree_dispatch {key : high.agreement.PrivateKey} {k : mid.p256.PrivateKey}
    (hk : key.«private» = .P256 k) (peer : high.agreement.PublicKey) :
    high.agreement.PrivateKey.agree key peer =
      high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree k peer := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  refine bind_eq_self _ _ fun r => ?_
  -- `?` on a result whose error is already an `Error`, then `Ok`, is the result.
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_public_dispatch (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes =
      high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P256 bytes := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P256
  rfl

end P256

namespace P384

theorem generate_dispatch :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P384 =
      high.agreement.PrivateKey.generate_on high.curve.P384.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P384 := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P384
  rfl

theorem load_dispatch (source : high.agreement.Source) :
    high.agreement.PrivateKey.load high.agreement.ECDH_P384 source =
      high.agreement.PrivateKey.load_on high.curve.P384.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P384 source := by
  unfold high.agreement.PrivateKey.load high.agreement.ECDH_P384
  rfl

theorem agree_dispatch {key : high.agreement.PrivateKey} {k : mid.p384.PrivateKey}
    (hk : key.«private» = .P384 k) (peer : high.agreement.PublicKey) :
    high.agreement.PrivateKey.agree key peer =
      high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree k peer := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  refine bind_eq_self _ _ fun r => ?_
  -- `?` on a result whose error is already an `Error`, then `Ok`, is the result.
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_public_dispatch (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes =
      high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P384 bytes := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P384
  rfl

end P384

namespace P521

theorem generate_dispatch :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P521 =
      high.agreement.PrivateKey.generate_on high.curve.P521.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P521 := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P521
  rfl

theorem load_dispatch (source : high.agreement.Source) :
    high.agreement.PrivateKey.load high.agreement.ECDH_P521 source =
      high.agreement.PrivateKey.load_on high.curve.P521.Insts.RindHighAgreementAgreePrivateKey
        high.agreement.ECDH_P521 source := by
  unfold high.agreement.PrivateKey.load high.agreement.ECDH_P521
  rfl

theorem agree_dispatch {key : high.agreement.PrivateKey} {k : mid.p521.PrivateKey}
    (hk : key.«private» = .P521 k) (peer : high.agreement.PublicKey) :
    high.agreement.PrivateKey.agree key peer =
      high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree k peer := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  refine bind_eq_self _ _ fun r => ?_
  -- `?` on a result whose error is already an `Error`, then `Ok`, is the result.
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_public_dispatch (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes =
      high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P521 bytes := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P521
  rfl

end P521

end rind.x86_64
