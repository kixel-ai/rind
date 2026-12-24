module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Wide9
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P384Joint
import VerifiedGarbage.Proof.Weierstrass.AArch64.P384Literals
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P384Joint
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P384Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.PrepTiming
public import VerifiedGarbage.Proof.Weierstrass.FastNaf
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.PrepTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNaf9
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafArith
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FastNafExec
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.BytesLen
meta import VerifiedGarbage.Proof.Mont.AArch64.Blocks
meta import VerifiedGarbage.Proof.Mont.AArch64.Chain
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AddrArith

/-! Concrete timing certificates for the joint P-384 verifier. -/
@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P384.Joint
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64

/-- Constant time for the registers `rs`, by taint tracking. -/
local macro "reg_ct" rs:term : tactic => `(tactic|
  exact VG.Taint.constantTime (A := taint) (Taint.ofRegs $rs) (fun _ _ _ _ h => h) (by taint_decide))

theorem prep9_checks : PubNafWide.Prep9Checks P384Joint.KG (p384.sl U) where
  init := by reg_ct [.x0]
  step := by reg_ct (PubNaf.prepPublic P384Joint.KG.M.n)

theorem prep5_checks : PubNaf.PrepChecks P384Joint.K (p384.sl V) where
  init := by reg_ct [.x0]
  step := by reg_ct (PubNaf.prepPublic P384Joint.K.M.n)

/-! The code before the joint loop, as a literal: its check (`taint_decide`) reads the literals
of the field's functions (`P384Literals`) only through it, since those are literals of
applications (`mul p384.MP'`), which a check finds only where its goal names them. -/
private def beforeCode : Prog isa := jointPrefix p384

materialize_code beforeCode

theorem before_ct : ConstantTime isa (fun _=>True)
    (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x1,.x2,.x3])) (jointPrefix p384) :=
  LaneTaint.constantTime (Taint.ofRegs [.x0,.x1,.x2,.x3]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem tail_ct : FieldCT (VG.Impl.Ecdsa.Verify.AArch64.Cfg.tail p384) := by reg_ct [.x0]

end VG.Proof.Ecdsa.Verify.AArch64.P384.Joint
