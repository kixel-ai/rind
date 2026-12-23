import Rind.SpecBoundary
import Rind.Aarch64.MlDsaCt
import Rind.Aarch64.PointSelectSail
import Rind.Aarch64.Generated.AssemblyLinked
import Rind.Aarch64.Generated.S2nSha3
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

-- The permutation applies only with the specified round constants.
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

set_option linter.unusedVariables false in
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize) : True := by
  fail_if_success
    have : low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
        r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ := by
      apply sha3_keccak_f1600_spec_generated
      assumption
  trivial

/-! No `CallDesc` describes a call that cannot happen, or whose Sail runs would
hold vacuously because no machine can hold its code (kixel-ai/rind#2552).
`test-hol-axioms.lean` checks that both targets refuse arguments memory has no
room for. -/

section
open abi aapcs64

-- The rule does not say what a caller promises about the stack, so no call may use it.
example {α} [Layout α] (d : CallDesc α) : d.stack ≠ 16 := by simp [d.noStack]

-- The linker must resolve a symbol's address and a call.
example : ¬ Loads (.block [.vg (.adrSym .x0 "TABLE")]) := by decide +kernel
example : ¬ Loads (.call "helper" (.block [])) := by decide +kernel
example : Loads (.block []) := by decide +kernel

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
open Lean Elab Command in
/-- error: rind.aarch64.pointSelectCall has no constant-time theorem -/
#guard_msgs in
run_cmd
  liftTermElabM <| rind.checkTimed `Rind.Aarch64.Generated.AssemblyLinked
    [(``CallDesc.call, ``VG.ConstantTime, 3), (``CallDesc.sail, ``ArmPilot.Routine.SailCT, 0)]
    [``MlDsaCt.pointwise_acc_l4_ct, ``MlDsaCt.pointwise_acc_l5_ct, ``MlDsaCt.pointwise_acc_l7_ct, ``pointSelect.constant_time]

end

end rind.aarch64
