module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
import all Rind.VgAudit.Artifacts.MlKem.AArch64
import all VerifiedGarbage.Artifacts.MlKem.AArch64
import all Init.Data.Repr
public section

/-!
VG's emitted encapsulations, including cleanup. Besides the stack pointer,
DIT, argument pointers and addresses of constant tables and the Keccak
callee, both contracts expose only ρ, the final 32 bytes of the public
encapsulation key. The cached hash must equal H(ek). Neither contract
exposes the message. Rind.VgAudit binds these programs to vg-print.
-/

namespace rind.aarch64

open VG VG.Spec.MlKem VG.Impl.Sha3.AArch64

/-- The public tables and single-state Keccak function used by encapsulation. -/
@[expose] def encapsAbi (c : Callee) : Abi AArch64.isa :=
  (AArch64.abi.withConsts VG.Proof.MlKem.AArch64.Optimized.constants).withFns [c.name]

theorem vg_mlkem768_encaps_x2_sha3_ct :
    ConstantTime AArch64.isa (encapsContract (encapsAbi Scalar.callee) 176).pre
      (encapsContract (encapsAbi Scalar.callee) 176).pub
      (VG.Impl.MlKem.AArch64.Fn.encaps "_x2_sha3" "_x2_sha3" true Scalar.callee) :=
  rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3.ct

theorem vg_mlkem768_encaps_x2_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_x2_sha3_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct :
    ConstantTime AArch64.isa (encapsContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 176).pre
      (encapsContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 176).pub
      (VG.Impl.MlKem.AArch64.Fn.encaps "_x2_sha3_keccak_sha3" "_x2_sha3" true VG.Impl.Sha3.AArch64.Sha3.Vector.callee) :=
  rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3.ct

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_x2_sha3_ct :
    ConstantTime AArch64.isa (encapsHContract (encapsAbi Scalar.callee) 176).pre
      (encapsHContract (encapsAbi Scalar.callee) 176).pub
      (VG.Impl.MlKem.AArch64.Fn.encapsH "_x2_sha3" "_x2_sha3" true Scalar.callee) :=
  rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3.ct

theorem vg_mlkem768_encaps_h_x2_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_h_x2_sha3_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct :
    ConstantTime AArch64.isa (encapsHContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 176).pre
      (encapsHContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 176).pub
      (VG.Impl.MlKem.AArch64.Fn.encapsH "_x2_sha3_keccak_sha3" "_x2_sha3" true VG.Impl.Sha3.AArch64.Sha3.Vector.callee) :=
  rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.ct

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness :
    hypotheses_of% vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact
    (fun _ => ⟨⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_mlkem768_check_ek_ct :
    ConstantTime AArch64.isa (checkEkContract AArch64.abi).pre
      (checkEkContract AArch64.abi).pub
      Impl.MlKem.AArch64.Fn.checkEk :=
  rind.vg.aarch64.vg_mlkem768_check_ek.ct

theorem vg_mlkem768_check_ek_ct.witness : hypotheses_of% vg_mlkem768_check_ek_ct :=
  rind.vg.paired rind.vg.aarch64.vg_mlkem768_check_ek.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
