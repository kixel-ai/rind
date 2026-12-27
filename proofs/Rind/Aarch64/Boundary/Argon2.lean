module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.Argon2
import all Rind.Aarch64.Argon2Sail
import Rind.Aarch64.Boundary

theorem rind.aarch64.argon2_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Argon2Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
open rind.argon2.low.generic.argon2 in
abbrev argon2.Blocks := Argon2Block × Argon2Block × Option Argon2Block
theorem argon2.sha3_constant_time : release.argon2.sha3.ConstantTime
    (Described fun s => ∃ b : Blocks, Layout true b.1 b.2.1 b.2.2 s) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ (argon2.sail true)
theorem argon2.neon_constant_time : release.argon2.neon.ConstantTime
    (Described fun s => ∃ b : Blocks, Layout false b.1 b.2.1 b.2.2 s) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ (argon2.sail false)
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.argon2 using rind.aarch64.argon2_possible
  timed [rind.aarch64.argon2.sha3_constant_time, rind.aarch64.argon2.neon_constant_time]
#check_spec_boundary rind.aarch64.argon2.sail
