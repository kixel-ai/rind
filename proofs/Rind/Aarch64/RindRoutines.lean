module
public import Rind.Aarch64.RindSail
public import RindIsa.Proven
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.Sha256ScalarAsm
import all ArmPilot.Scope

/-!
# Proven AArch64 routines in Sail

Every call-free function in rind's AArch64 registry (`Rind.AArch64.proven`),
and every inline block (`provenBlocks`) but four, uses only instructions
refined against Sail. A placement certificate (`Layout`) for its image then
lifts each model run to Sail (`proven_returned`, `provenBlocks_lifted`), and
`.constant` lifts any model constant-time theorem about it to identical Sail
fetches and data addresses. Functions continue through the RET they end in.
`sha256Scalar` and `mlDsaPointwise` show the composition.

Still open: the VPAES functions that call helpers need per-stream runs, and
four bignum blocks use forms awaiting their Sail refinement.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Every call-free registered function uses only supported words. -/
theorem proven_supported : proven.all (fun x => !callFree x.prog || supportedCode x.prog) := by
  decide +kernel

/-- The functions still outside the lift are exactly VPAES's callers. -/
example : (proven.filter (!callFree ·.prog)).map (·.path) =
    ["rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_schedule_core",
     "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks",
     "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_decrypt"] := by
  decide +kernel

/-- Every registered block is call-free. -/
theorem provenBlocks_callFree : provenBlocks.all (callFree ·.2) := by decide +kernel

/-- The blocks still outside the lift: `movZero` and register-offset loads. -/
example : (provenBlocks.filter (!supportedCode ·.2)).map (·.1) =
    ["rind::low::aarch64::bignum_eq::bignum_eq",
     "rind::low::aarch64::bignum_cmp_lt::bignum_cmp_lt",
     "rind::low::aarch64::bignum_modadd::bignum_modadd_unchecked",
     "rind::low::aarch64::bignum_modsub::bignum_modsub_unchecked"] := by
  decide +kernel

variable {im : Image} {p r : Addr}

/-- The RET a lifted function ends in. -/
abbrev Ret (im : Image) (r : Addr) : Prop := im.fetch r = some (.ofNat 32 AArch64.retWord)

theorem proven_returned {Pre : State → Prop} {x : Proven} (hx : x ∈ proven) (flat : callFree x.prog)
    (layout : Layout im x.prog p r) (preserve : PreservesX30 x.prog Pre)
    (ret : Ret im r) :
    Returned im x.prog p Pre := by
  have ok := List.all_eq_true.mp proven_supported x hx
  simp only [flat, Bool.not_true, Bool.false_or] at ok
  exact (layout.lifted ok flat).returned preserve ret

theorem provenBlocks_lifted {x : String × Prog isa} (hx : x ∈ provenBlocks)
    (ok : supportedCode x.2) (layout : Layout im x.2 p r) : Lifted im x.2 p r :=
  layout.lifted ok (List.all_eq_true.mp provenBlocks_callFree x hx)

private theorem sha256Scalar_preservesX30 :
    PreservesX30 Sha256Scalar.prog rind.aarch64.sha256Scalar.Pre := by
    intro s t u pre run
    obtain ⟨v, correct, post⟩ := rind.aarch64.sha256Scalar.correct s pre
    rw [(run.det correct).2]
    exact post.abi.1 .x30 (by decide)

theorem sha256Scalar_returned (layout : Layout im Sha256Scalar.prog p r) (ret : Ret im r) :
    Returned im Sha256Scalar.prog p rind.aarch64.sha256Scalar.Pre :=
  (layout.lifted (by decide +kernel) (by decide +kernel)).returned sha256Scalar_preservesX30 ret

theorem sha256Scalar (layout : Layout im Sha256Scalar.prog p r) (ret : Ret im r) :
    ReturnedConstant im Sha256Scalar.prog p rind.aarch64.sha256Scalar.Pre rind.aarch64.sha256hw.Pub :=
  (sha256Scalar_returned layout ret).constant rind.aarch64.sha256Scalar.constant_time

theorem mlDsaPointwise (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 7) (layout : Layout im (MlDsa.pointwiseAcc n) p r) :
    LiftedConstant im (MlDsa.pointwiseAcc n) p r (fun _ => True) rind.aarch64.MlDsaCt.PointwisePublic := by
  rcases h with rfl | rfl | rfl
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l4_ct
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l5_ct
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l7_ct

end ArmPilot.Routine
