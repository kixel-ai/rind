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
import all Rind.Aarch64.Argon2Sail
import Rind.Aarch64.Boundary

theorem rind.aarch64.argon2_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.Argon2Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u

namespace rind.aarch64
open VG
open rind.argon2.low.generic.argon2 in
abbrev argon2.Blocks := Argon2Block × Argon2Block × Option Argon2Block
theorem argon2.sha3_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::argon2::sha3") (fun s => ∃ b : Blocks, Layout true b.1 b.2.1 b.2.2 s)
    (pointers [.x0, .x1, .x2, .x3]) := aesBlock.timing _ [.x0, .x1, .x2, .x3] (argon2.sail true)
theorem argon2.neon_constant_time : ArmPilot.Routine.SailCT
    (registered_sail_program% "rind::low::aarch64::argon2::neon") (fun s => ∃ b : Blocks, Layout false b.1 b.2.1 b.2.2 s)
    (pointers [.x0, .x1, .x2, .x3]) := aesBlock.timing _ [.x0, .x1, .x2, .x3] (argon2.sail false)
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.argon2 using rind.aarch64.argon2_possible
  timed [rind.aarch64.argon2.sha3_constant_time, rind.aarch64.argon2.neon_constant_time]
#check_spec_boundary rind.aarch64.argon2.sail
