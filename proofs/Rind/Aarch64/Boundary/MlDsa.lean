module
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import Rind.Aarch64.Boundary
import all Rind.Aarch64.MlDsaAccSail

theorem rind.aarch64.mldsa_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.MlDsaLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sailBlock_possible _).imp_right fun h s u _ _ => h s u

namespace rind.aarch64
open VG
theorem acc.pointers {n p} (h : ArmPilot.Routine.SailBlockCT p (Pre n) Pub) :
    ArmPilot.Routine.SailBlockCT p (Pre n) (pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp⟩
theorem acc.l4_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4") (Pre 4) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l4_sail.2.1
theorem acc.l5_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5") (Pre 5) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l5_sail.2.1
theorem acc.l7_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7") (Pre 7) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  acc.pointers l7_sail.2.1
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
  timed [rind.aarch64.acc.l4_constant_time, rind.aarch64.acc.l5_constant_time, rind.aarch64.acc.l7_constant_time]

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
/-- error: rind.aarch64.l7Call has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
  timed [rind.aarch64.acc.l4_constant_time, rind.aarch64.acc.l5_constant_time, rind.aarch64.MlDsaCt.pointwise_acc_l7_ct]

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.aarch64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``aapcs64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``gcm8x192.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
