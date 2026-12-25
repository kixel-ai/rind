module
public import Trial.Vector
@[expose] public section

/-! An element moved to another place: the one form whose two fields need every pair of values. -/

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem insertElementExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hi : (i + 1) * w ≤ 128)
    (hj : (j + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_insert d (i : Nat) w I n (j : Nat))
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_insert d i w I n j) := by
  body; widths
  simp only [Nat.mul_comm w]
  have : 0 < w := by omega
  go

theorem insE : Form (.insE Rd Rn imm4 imm5) := by
  form fields imm5 imm4 by [insertElementExec]
