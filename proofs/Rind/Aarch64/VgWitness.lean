module
public import Rind.Aarch64.Generated.VgChaCha20Linked
public import Rind.Aarch64.Generated.VgChaCha20Poly1305Linked
public import Rind.Aarch64.Generated.VgP256Linked
public import Rind.Aarch64.Generated.VgP384Linked
public import Rind.Aarch64.Generated.VgPbkdf2Linked
public import Rind.Aarch64.Generated.VgMlKemLinked
public import Rind.Aarch64.Generated.VgRsaLinked
public import Rind.Aarch64.Generated.VgSha512Linked
public import Rind.Aarch64.Aapcs64ResultProof
@[expose] public section

/-!
# Every VG call the ABI rules admit is possible

Each `aapcs64_call.vg*` rule transfers a postcondition shown of every ArmPilot run
that enters the call and of every result, so a call without either would
transfer any. `#check_spec_boundary` in `Boundary/` asks for one
theorem here per rule. They cover every call the generated relations admit, so
loosening a bound there breaks the proof here.
-/

namespace rind.aarch64

variable {α : Type}

theorem VgSha512Linked.possible {c : aapcs64.Call α} (h : VgSha512Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgRsaLinked.possible {c : aapcs64.Call α} (h : VgRsaLinked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgP384Linked.possible {c : aapcs64.Call α} (h : VgP384Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgP256Linked.possible {c : aapcs64.Call α} (h : VgP256Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgChaCha20Linked.possible {c : aapcs64.Call α} (h : VgChaCha20Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgChaCha20Poly1305Linked.possible {c : aapcs64.Call α} (h : VgChaCha20Poly1305Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgPbkdf2Linked.possible {c : aapcs64.Call α} (h : VgPbkdf2Linked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

theorem VgMlKemLinked.possible {c : aapcs64.Call α} (h : VgMlKemLinked c) : rind.abi.Possible c := by
  cases h <;> exact aapcs64.CallDesc.possible_with

end rind.aarch64
