module
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint

/-!
# ECDSA verification over P-256 on x86-64, the joint verifier: the ABI's checks of every instruction, on the code without its displacements

`InlineOk`, and no instruction writing `rsp` or loading MXCSR, checked on the
code with its displacements erased, as a literal of shared blocks
(`materialize_shared`; `EraseChecks`), where the field arithmetic is the same
few blocks again and again, each evaluated once.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.Verify.X86_64

/-- `jointVerifyP256` without its displacements, as a literal of shared blocks. -/
def jointVerifyP256Erased : Prog isa := Code.erase jointVerifyP256

materialize_shared jointVerifyP256Erased

/-- `InlineOkN`, calls nested two deep (the end of the additions calls the products of its doubling). -/
theorem jointVerifyP256_inlineOk : jointVerifyP256.InlineOkN 2 = true :=
  Code.inlineOkN_of_erase (show jointVerifyP256Erased.InlineOkN 2 = true by lit_decide)

/-- The code the proofs run, with the additions' end inline. -/
abbrev jointVerifyP256F : Prog isa :=
  Cfg.jointVerify Impl.P256.X86_64.p256v Impl.P256.X86_64.publicJoint
    (Impl.P256.X86_64.jointDouble Impl.P256.X86_64.publicJoint.K)

theorem jointVerifyP256_inlineAll : jointVerifyP256.inlineAll = jointVerifyP256F.inline := by kernel_rfl

theorem jointVerifyP256_rspMxcsr :
    jointVerifyP256.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i) = true :=
  Code.rspMxcsr_of_erase (show jointVerifyP256Erased.allInstrs _ = true by lit_decide)

/-- `jointVerifyP256Adx` without its displacements, as a literal of shared blocks. -/
def jointVerifyP256AdxErased : Prog isa := Code.erase jointVerifyP256Adx

materialize_shared jointVerifyP256AdxErased

/-- `InlineOkN`, calls nested three deep (the loop over the digits, `vg_p256_joint_adx`, calls the end of
its additions, which calls the products of its doubling). -/
theorem jointVerifyP256Adx_inlineOk : jointVerifyP256Adx.InlineOkN 3 = true :=
  Code.inlineOkN_of_erase (show jointVerifyP256AdxErased.InlineOkN 3 = true by lit_decide)

/-- The code the proofs run, with the loop over the digits inline. -/
abbrev jointVerifyP256AdxF : Prog isa :=
  Cfg.jointVerifyU Impl.P256.X86_64.p256vx (Cfg.jointPoints Impl.P256.X86_64.p256vx Impl.P256.X86_64.publicJointAdx
    (Impl.P256.X86_64.jointDouble Impl.P256.X86_64.publicJointAdx.K))

theorem jointVerifyP256Adx_inlineAll : jointVerifyP256Adx.inlineAll = jointVerifyP256AdxF.inline := by kernel_rfl

theorem jointVerifyP256Adx_rspMxcsr :
    jointVerifyP256Adx.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i) = true :=
  Code.rspMxcsr_of_erase (show jointVerifyP256AdxErased.allInstrs _ = true by lit_decide)

end VG.Proof.Ecdsa.Verify.X86_64
