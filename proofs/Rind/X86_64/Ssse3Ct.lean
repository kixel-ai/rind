module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.GhashSsse3
public import RindIsa.X86_64.Vpaes
@[expose] public section

/-!
# SSSE3 GHASH and vpaes key setup

The public inputs are addresses, lengths, the key size, direction and
ShiftRows index. Only the cipher cores require agreement on the round-count
word in memory. The key, table and every vector register may differ. The helpers use the caller's private register convention.
-/

namespace rind.x86_64.ssse3
open VG Rind.X86_64 Rind.X86_64.Vpaes taint

/-- The sixteen table rows are read in order regardless of the nibbles. -/
theorem ghash_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [GhashSsse3.reverseName, GhashSsse3.maskName] (taint.entry [.rdi, .rsi, .rdx, .rcx])) GhashSsse3.prog :=
  constantTime_of_regs (by decide +kernel)

/-- Only the address of the static tables is public. -/
theorem preheat_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [])) preheat :=
  constantTime_of_regs (by decide +kernel)

/-- The two tables start at R11. -/
theorem transform_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [] (taint.entry [.r11])) scheduleTransform :=
  constantTime_of_regs (by decide +kernel)

/-- The AES-192 tail stays in registers. -/
theorem smear_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [] (taint.entry [])) schedule192Smear :=
  constantTime_of_regs (by decide +kernel)

/-- The low round uses only a fixed table address. -/
theorem low_round_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [])) scheduleLowRound :=
  constantTime_of_regs (by decide +kernel)

/-- The round constant is consumed in registers. -/
theorem round_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [])) scheduleRound :=
  constantTime_of_regs (by decide +kernel)

/-- RCX chooses the direction and R8 indexes the table at R10. -/
theorem mangle_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [.rdx, .rcx, .r8, .r10])) scheduleMangle :=
  constantTime_of_regs (by decide +kernel)

/-- The key size in RSI selects the loop, RCX the direction. -/
theorem schedule_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [.rsp, .rdi, .rsi, .rdx, .rcx, .r8])) scheduleCore :=
  constantTime_of_regs (by decide +kernel)

/-- Encryption setup needs only the stack, pointers and key size. -/
theorem set_encrypt_key_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [.rsp, .rdi, .rsi, .rdx])) setEncryptKey :=
  constantTime_of_regs (by decide +kernel)

/-- Decryption setup derives the reverse traversal from the key size. -/
theorem set_decrypt_key_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True)
      (Agree [constsName] (taint.entry [.rsp, .rdi, .rsi, .rdx])) setDecryptKey :=
  constantTime_of_regs (by decide +kernel)

/-- The schedule address and the one public word of the schedule suffice
for the round kernels. No agreement is required on any round key. -/
def CorePublic (s t : State) : Prop :=
  Agree [constsName] (taint.entry [.rdx]) s t ∧
  s.vg.mem.readW (s.vg.gpr .rdx + 240) 32 = t.vg.mem.readW (t.vg.gpr .rdx + 240) 32

private theorem rounds_loaded {enc : Bool} {s t : State} {tr : List Leak}
    (h : Exec isa (loadRounds enc) s tr t) :
    t.vg.gpr .rax = (s.vg.mem.readW (s.vg.gpr .rdx + 240) 32).setWidth 64 := by
  cases enc <;> cases h with
  | block hb =>
    by_cases hm : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx + 240#64) 4
    all_goals simp [hm, execBlock, isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.readSrc, VG.X86_64.readSrc32,
      VG.X86_64.State.setReg, VG.X86_64.State.setReg32, VG.X86_64.State.load32, VG.X86_64.State.ea,
      Vpaes.m] at hb
    obtain ⟨rfl, -⟩ := hb
    rfl

private def loaded (enc : Bool) : Taint :=
  taint.entry (if enc then [.rdx, .r9, .r11] else [.rdx, .r9])

private theorem core_ct (enc : Bool) (body : Prog isa)
    (ok : (check [constsName] body ((loaded enc).set .rax true)).isSome) :
    ConstantTime isa (fun _ => True) CorePublic (.seq (loadRounds enc) body) := by
  intro s t _ _ _ _ _ _ hp h₁ h₂
  cases h₁ with | seq l₁ b₁ => cases h₂ with | seq l₂ b₂ =>
  have hl : check [constsName] (loadRounds enc) (taint.entry [.rdx]) = some (loaded enc) := by
    cases enc <;> decide +kernel
  obtain ⟨he, ha⟩ := check_sound hl hp.1 l₁ l₂
  have hr := (rounds_loaded l₁).trans ((congrArg (BitVec.setWidth 64) hp.2).trans (rounds_loaded l₂).symm)
  obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp ok
  rw [he]
  exact congrArg (List.append _) (constantTime_of_check hc _ _ _ _ _ _ trivial trivial (by
    refine Agree.of_agreeV ⟨fun r h => ?_, by simpa using ha.1.2⟩ (by cases enc <;> decide +kernel)
    rw [Taint.pub_set] at h
    split at h
    · subst r; exact hr
    · exact ha.1.gpr h) b₁ b₂)

/-- Single-block forward rounds. -/
theorem encrypt_core_ct : ConstantTime isa (fun _ => True) CorePublic encryptCore :=
  core_ct true _ (by decide +kernel)

/-- Paired forward rounds used by CTR. -/
theorem encrypt_core_2x_ct : ConstantTime isa (fun _ => True) CorePublic encryptCore2x :=
  core_ct true _ (by decide +kernel)

/-- Single-block inverse rounds. -/
theorem decrypt_core_ct : ConstantTime isa (fun _ => True) CorePublic decryptCore :=
  core_ct false _ (by decide +kernel)

end rind.x86_64.ssse3
