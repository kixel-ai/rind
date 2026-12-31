module
public import Rind.Aarch64.Release.VgMlKem
public import Rind.Aarch64.VgListing
public import Rind.Aarch64.VgRelease
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
import VerifiedGarbage.Proof.Framework.KernelRfl
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Data.Repr
import all Init.Util
@[expose] public section

/-! `Rind.Aarch64.VgReleased` for ML-KEM-768, whose tables VG lists with its proofs. -/

open ArmPilot.Routine
namespace rind.aarch64
open aapcs64 (OneBody Released Tables)

/-- VG's program for one encapsulation, `h` whether it takes the key's hash. -/
def mlkem768EncapsCode (h : Bool) : VG.Prog VG.AArch64.isa :=
  (if h then VG.Impl.MlKem.AArch64.Fn.encapsH else VG.Impl.MlKem.AArch64.Fn.encaps) "_x2_sha3_keccak_sha3" true
    VG.Impl.Sha3.AArch64.Sha3.Vector.callee

theorem mlkem768_check_ek_released : Released release.vg.vg_mlkem768_check_ek VG.Impl.MlKem.AArch64.Fn.checkEk :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem mlkem768_check_ek_tables : Tables [] ([] ++ vgTables VG.Impl.MlKem.AArch64.Fn.checkEk) :=
  .of [] rfl (by decide +kernel)
theorem mlkem768_check_ek_ready : vgReady VG.Impl.MlKem.AArch64.Fn.checkEk 0 := by decide +kernel

theorem mlkem768_encaps_released : Released release.vg.vg_mlkem768_encaps_x2_sha3_keccak_sha3 (mlkem768EncapsCode false) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem mlkem768_encaps_h_released :
    Released release.vg.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 (mlkem768EncapsCode true) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)

theorem mlkem768_encaps_tables : Tables release.vg.vg_mlkem768_encaps_x2_sha3_keccak_sha3.statics
    (VG.Proof.MlKem.AArch64.Optimized.constants ++ vgTables (mlkem768EncapsCode false)) :=
  .of [("VG_KECCAK_RC_PAIRS", release.vg.VG_KECCAK_RC_PAIRS), ("VG_KECCAK_RC", release.vg.VG_KECCAK_RC),
    ("VG_MLKEM_REJ_SHUFFLE", release.vg.VG_MLKEM_REJ_SHUFFLE), ("VG_MLKEM_GAMMA", release.vg.VG_MLKEM_GAMMA),
    ("VG_MLKEM16_NTT_ZETAS", release.vg.VG_MLKEM16_NTT_ZETAS),
    ("VG_MLKEM16_INTT_ZETAS", release.vg.VG_MLKEM16_INTT_ZETAS)] rfl (by decide +kernel)
theorem mlkem768_encaps_h_tables : Tables release.vg.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.statics
    (VG.Proof.MlKem.AArch64.Optimized.constants ++ vgTables (mlkem768EncapsCode true)) :=
  .of [("VG_KECCAK_RC_PAIRS", release.vg.VG_KECCAK_RC_PAIRS), ("VG_KECCAK_RC", release.vg.VG_KECCAK_RC),
    ("VG_MLKEM_REJ_SHUFFLE", release.vg.VG_MLKEM_REJ_SHUFFLE), ("VG_MLKEM_GAMMA", release.vg.VG_MLKEM_GAMMA),
    ("VG_MLKEM16_NTT_ZETAS", release.vg.VG_MLKEM16_NTT_ZETAS),
    ("VG_MLKEM16_INTT_ZETAS", release.vg.VG_MLKEM16_INTT_ZETAS)] rfl (by decide +kernel)

theorem mlkem768_encaps_ready (h : Bool) : vgReady (mlkem768EncapsCode h) 192 := by cases h <;> decide +kernel

end rind.aarch64
