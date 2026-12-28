module
public import Rind.Aarch64.Generated.VgChaCha20Linked
public import Rind.Aarch64.Generated.VgChaCha20Poly1305Linked
public import Rind.Aarch64.Generated.VgP256Linked
public import Rind.Aarch64.Generated.VgP384Linked
public import Rind.Aarch64.Generated.VgPbkdf2Linked
public import Rind.Aarch64.Generated.VgRsaLinked
public import Rind.Aarch64.Generated.VgSha512Linked
public import Rind.Aarch64.VgLinks
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.VgReady
@[expose] public section

/-!
# Every VG call the ABI rules admit is possible

Each `aapcs64_call.vg*` rule transfers a postcondition shown of every Sail run
that enters the call and of every result, so a call without either would
transfer any. `#check_spec_boundary` in `Boundary/` asks for one
theorem here per rule. They cover every call the generated relations admit, so
loosening a bound there breaks the proof here.
-/

open Aeneas Aeneas.Std ArmPilot.Routine
open rind.abi (Arg.room)
namespace rind.aarch64

variable {α : Type} {c : VgCall α}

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

theorem VgPbkdf2Linked.possible (h : VgPbkdf2Linked c) : rind.abi.Possible c := by
  cases h with
  | derive h password salt c out hp hs hc hl =>
    exact vgCall_possible (pbkdf2_ready h) (pbkdf2_links h).1 (pbkdf2_links h).2
      (by cases h <;> simp [pbkdf2Operands, pbkdf2Stack])
      (by cases h <;> simp [pbkdf2Operands, pbkdf2Stack])
      (by cases h <;> simp [pbkdf2Operands, Arg.room, pbkdf2Digest] at hp hs hl ⊢ <;> omega)

end rind.aarch64
