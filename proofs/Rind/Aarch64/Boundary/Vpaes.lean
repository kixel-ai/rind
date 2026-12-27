module
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi.Vpaes
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VpaesBlock
import all Rind.Aarch64.VpaesCallsSail
import all Rind.Aarch64.VpaesCt
import all Rind.Aarch64.VpaesModes
import all Rind.Aarch64.VpaesSetKey
import Rind.Aarch64.VpaesFfi

theorem rind.aarch64.vpaes_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.VpaesLinked c) :
    rind.abi.Possible c := by
  cases h <;> first
    | exact rind.aarch64.aapcs64.CallDesc.possible _
    | exact rind.aarch64.aapcs64.CallDesc.possible_with

namespace rind.aarch64
open VG aapcs64
-- VPAES's keys, blocks and IV may differ, but not the round count that each key stores, or how many blocks there are.
namespace vpaes
open ArmPilot ArmPilot.Routine Rind.AArch64.Vpaes rind.vale
theorem key_timing {code : Code} {dec : Bool} (built : Built code (setKey dec) = true) (fn : code.inline = false) :
    code.ConstantTime (Described fun s => ∃ a kw, KeyPre a kw s) (aapcs64.Public [0, 1, 2]) := by
  refine calls_constant_time built (fun loaded pc ⟨a, kw, pre⟩ ⟨a', kw', pre'⟩ rel rel' sym sym' same => ?_) fn
  obtain rfl : a = a' := by
    have : keyBits a = keyBits a' :=
      pre.bits.symm.trans ((congrArg (·.setWidth 32) (same.gpr rel rel')).trans pre'.bits)
    revert this; cases a <;> cases a' <;> decide
  exact ⟨_, _, vpaesSetKeyDirect _ loaded pc pre pre' ⟨fun r hr => same.gpr rel rel' (by revert hr; cases r <;> decide),
    nofun, same.sp rel rel', by simp [sym, sym']⟩ rel rel' sym sym'⟩

/-- As `aapcs64.Public`, with the round count of the key at `key`. -/
def Rounds (key : Fin 31) (rs : List (Fin 31)) (a b : Machine) : Prop :=
  aapcs64.Public (key :: rs) a b ∧ Mem.read a.mem (a.x key + 240) 4 = Mem.read b.mem (b.x key + 240) 4

theorem same_alg {a a' : Algorithm} (h : BitVec.ofNat 32 (nr a - 1) = BitVec.ofNat 32 (nr a' - 1)) : a = a' := by
  revert h; cases a <;> cases a' <;> decide

theorem block_timing {code : Code} {dec : Bool} (built : Built code (blockCode dec) = true) (fn : code.inline = false) :
    code.ConstantTime (Described fun s => ∃ a ks, BlockPre dec a ks s) (Rounds 2 [0, 1]) := by
  refine calls_constant_time built (fun {_ x y s u} loaded pc ⟨a, ks, pre⟩ ⟨a', ks', pre'⟩ rel rel' sym sym'
    ⟨same, count⟩ => ?_) fn
  have count : s.vg.mem.read (s.vg.gpr .x2 + 240) 4 = u.vg.mem.read (u.vg.gpr .x2 + 240) 4 := by
    rw [← rel.mem, ← rel'.mem, ← rel.gpr, ← rel'.gpr]; exact count
  obtain rfl : a = a' := same_alg (pre.schedule.rounds.symm.trans (count.trans pre'.schedule.rounds))
  exact ⟨_, _, block_direct loaded pc pre pre' ⟨⟨same.gpr rel rel', count, by rw [sym, sym'], same.sp rel rel'⟩,
    same.gpr rel rel', same.gpr rel rel'⟩ rel rel' sym sym'⟩

/-- What a mode's entry state may be, with blocks or without. -/
def Entered (m : Mode) (s : asm.S) : Prop := EmptyPre m s ∨ ∃ j : Job, j.start = s ∧ j.mode = m ∧ ModePre j

theorem mode_timing {code : Code} {m : Mode} (built : Built code (modeCode m) = true) (fn : code.inline = false) :
    code.ConstantTime (Described (Entered m)) (Rounds 3 [0, 2, 4]) := by
  have some {j : Job} (pre : ModePre j) : j.start.vg.gpr .x2 ≠ 0 := by
    rw [pre.len, Layout.left]
    have := pre.pos
    have := pre.bound
    unfold Mode.scale
    split <;> bv_omega
  refine calls_constant_time built (fun {_ x y s u} loaded pc pre pre' rel rel' sym sym' ⟨same, count⟩ => ?_) fn
  have size : s.vg.gpr .x2 = u.vg.gpr .x2 := same.gpr rel rel'
  rcases pre with pre | ⟨⟨l, ks, _⟩, rfl, rfl, pre⟩ <;> rcases pre' with pre' | ⟨⟨l', ks', _⟩, rfl, hm, pre'⟩
  · exact ⟨_, _, vpaesEmptyDirect loaded pc pre pre' (fun _ => same.sp rel rel') rel rel' sym sym'⟩
  · exact absurd (size.symm.trans pre.1) (some pre')
  · exact absurd (size.trans pre'.1) (some pre)
  · obtain rfl : l = l' := by
      have key : l.key = l'.key := pre.schedule.symm.trans ((same.gpr rel rel').trans pre'.schedule)
      have alg : l.alg = l'.alg := same_alg (pre.rounds.symm.trans (Eq.trans (by
        rw [← pre.schedule, ← pre'.schedule, ← rel.mem, ← rel'.mem, ← rel.gpr, ← rel'.gpr]; exact count) pre'.rounds))
      have data : l.data = l'.data := pre.src.symm.trans ((same.gpr rel rel').trans pre'.src)
      have iv : l.iv = l'.iv := pre.iv.symm.trans ((same.gpr rel rel').trans pre'.iv)
      have table : l.table = l'.table := pre.syms.symm.trans ((congrFun (sym.trans sym'.symm) _).trans pre'.syms)
      have sp : l.sp = l'.sp := pre.sp.symm.trans (Eq.trans (by
        rw [bottom, bottom, same.sp rel rel']
        exact congrArg (fun m => _ - BitVec.ofNat 64 (Mode.depth m)) hm.symm) pre'.sp)
      have n : l.n = l'.n := by
        have := pre.len.symm.trans (size.trans pre'.len)
        have := pre.bound
        have := pre'.bound
        simp only [Layout.left, show l'.mode = l.mode from hm, Mode.scale] at *
        split at * <;> bv_omega
      cases l; cases l'
      simp only at key alg data iv table sp n hm
      subst key alg data iv table sp n hm
      rfl
    exact ⟨_, _, vpaesModeDirect loaded pc pre pre' rel rel' sym sym'⟩

open release.vpaes_armv8
theorem setEncryptKey : vpaes_set_encrypt_key.ConstantTime (Described fun s => ∃ a kw, KeyPre a kw s)
    (aapcs64.Public [0, 1, 2]) := key_timing (dec := false) (by decide +kernel) rfl
theorem setDecryptKey : vpaes_set_decrypt_key.ConstantTime (Described fun s => ∃ a kw, KeyPre a kw s)
    (aapcs64.Public [0, 1, 2]) := key_timing (dec := true) (by decide +kernel) rfl
theorem encryptBlock : vpaes_encrypt.ConstantTime (Described fun s => ∃ a ks, BlockPre false a ks s)
    (Rounds 2 [0, 1]) := block_timing (by decide +kernel) rfl
theorem decryptBlock : vpaes_decrypt.ConstantTime (Described fun s => ∃ a ks, BlockPre true a ks s)
    (Rounds 2 [0, 1]) := block_timing (by decide +kernel) rfl
theorem ctr32 : vpaes_ctr32_encrypt_blocks.ConstantTime (Described (Entered .ctr)) (Rounds 3 [0, 2, 4]) :=
  mode_timing (by decide +kernel) rfl
theorem cbcEncrypt : vpaes_cbc_encrypt.ConstantTime (Described (Entered .enc)) (Rounds 3 [0, 2, 4]) :=
  mode_timing (by decide +kernel) rfl
theorem cbcDecrypt : vpaes_cbc_encrypt.ConstantTime (Described (Entered .dec)) (Rounds 3 [0, 2, 4]) :=
  mode_timing (by decide +kernel) rfl
end vpaes
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.vpaes using rind.aarch64.vpaes_possible
  timed [rind.aarch64.vpaes.setEncryptKey, rind.aarch64.vpaes.setDecryptKey, rind.aarch64.vpaes.encryptBlock,
    rind.aarch64.vpaes.decryptBlock, rind.aarch64.vpaes.ctr32, rind.aarch64.vpaes.cbcEncrypt, rind.aarch64.vpaes.cbcDecrypt]
#check_spec_boundary rind.aarch64.vpaes.block_correct
#check_spec_boundary rind.aarch64.vpaes.setKey_constant_time
#check_spec_boundary rind.aarch64.vpaes.core_constant_time
#check_spec_boundary rind.aarch64.vpaes.encrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.decrypt_constant_time
#check_spec_boundary rind.aarch64.vpaes.mode_constant_time
#check_spec_boundary rind.aarch64.vpaes.empty_constant_time
#check_spec_boundary rind.aarch64.vpaes.setKey_correct
#check_spec_boundary rind.aarch64.vpaes.ModePre.run
#check_spec_boundary rind.aarch64.vpaes.empty_run
#check_spec_boundary rind.aarch64.vpaes.block_direct
#check_spec_boundary ArmPilot.Routine.vpaesSetKeyDirect
#check_spec_boundary ArmPilot.Routine.vpaesModeDirect
#check_spec_boundary ArmPilot.Routine.vpaesEmptyDirect
