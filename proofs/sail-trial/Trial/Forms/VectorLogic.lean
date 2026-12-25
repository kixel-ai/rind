module
public import Trial.Vector
@[expose] public section

/-! Bitwise operations on whole registers. -/

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000
set_option autoImplicit true

@[reducible] def vBitOp : VBitOp → ArmPilot.VBitOp
  | .VBitOp_VBIF => .VBitOp_VBIF | .VBitOp_VBIT => .VBitOp_VBIT | .VBitOp_VBSL => .VBitOp_VBSL | .VBitOp_VEOR => .VBitOp_VEOR

theorem bitwiseExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hD : D ∈ [8, 16, 32, 64, 128]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor d D m n o)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor d D m n (vBitOp o)) := by
  body; widths
  cases o <;> go

theorem andExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hD : D ∈ [8, 16, 32, 64, 128]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d D i m n .LogicalOp_AND)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d D i m n .VectorOp_AND) := by
  body; widths
  cases i <;> go
theorem orrExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hD : D ∈ [8, 16, 32, 64, 128]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d D i m n .LogicalOp_ORR)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d D i m n .VectorOp_ORR) := by
  body; widths
  cases i <;> go

theorem eor3Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (ha : a ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3_eor3 a d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3_eor3 a d m n) := by
  body; widths
  go
theorem bcaxExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (ha : a ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3_bcax a d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3_bcax a d m n) := by
  body; widths
  go
theorem xarExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3_xar d i m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3_xar d i m n) := by
  body; widths
  go
theorem rax1Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3_rax1 d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3_rax1 d m n) := by
  body; widths
  go
theorem sched0Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 d m n) := by
  body; widths
  go

/-- Bitwise operations and rotations. -/
def isLogic : ArmPilot.Fields → Bool
  | .vand .. | .vbic .. | .vorn .. | .vorr .. | .vbif .. | .vbit .. | .vbsl .. | .veor .. | .eor3 .. | .bcax .. | .xarD ..
  | .rax1 .. | .sha1su0 .. => true
  | _ => false

theorem logic : ∀ f, isLogic f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields Q by [andExec, orrExec, bitwiseExec, eor3Exec, bcaxExec, xarExec, rax1Exec, sched0Exec]
    | form skip by [andExec, orrExec, bitwiseExec, eor3Exec, bcaxExec, xarExec, rax1Exec, sched0Exec]
