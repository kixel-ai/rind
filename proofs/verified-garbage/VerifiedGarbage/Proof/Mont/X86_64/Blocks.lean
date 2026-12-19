module

public import VerifiedGarbage.Proof.Mont.X86_64.Row
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# Montgomery arithmetic on x86-64: the small blocks of a round

Each run symbolically once, for any registers: loading a word into `rcx`,
a row with its carry word cleared first (`mulRow`), the carry of a row into
the two top words (`carryUp`), and the computation of `u = t₀ m' mod 2⁶⁴`.
-/

@[expose] public section

namespace VG.Proof.Mont.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono se0 add_carry adc_carry toNat_ofBool)

theorem movRcx_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rcx (.mem (sc d))]) s fun s' =>
      s'.gpr .rcx = word s.mem base d ∧ Keeps [.rcx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_sc hs hd, Option.map_some,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

/-- What `xor r32, r32` does: the register zero, with the flags of a zero result. -/
theorem _root_.VG.X86_64.execAlu32_xor_self (s : State) (t : Reg) :
    execAlu32 .xor t (.reg t) s = some ((arithFlags s (0 : BitVec 32) false false).setReg t 0) := by
  simp only [execAlu32, readSrc32, Option.bind_some, BitVec.xor_self, State.setReg32]
  rfl

/-- `xor r32, r32`. -/
theorem xorzero_ok (s : State) (t : Reg) :
    WP isa (.block [.alu32 .xor t (.reg t)]) s fun s' => s'.gpr t = 0 ∧ Keeps [t] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, readSrc32, Option.bind_some,
    State.setReg32, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_setReg_self, BitVec.xor_self]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]

/-- A row, with the carry word cleared first. -/
theorem mulRow_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ts : List Reg}
    {d : Nat} (hd : d + 8 * ts.length ≤ size) (hf : Fresh ts) :
    WP isa (.block (mulRow ts d)) s fun s' =>
      regsVal s' ts + 2 ^ (64 * ts.length) * (s'.gpr .rbp).toNat =
        regsVal s ts + (s.gpr .rcx).toNat * wordsVal s.mem base d ts.length ∧
      Keeps (.rbp :: .rax :: .rdx :: ts) s s' := by
  rw [mulRow, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (xorzero_ok s .rbp) fun s₁ ⟨b₁, k₁⟩ => ?_
  refine WP.mono (mulSteps_ok ts (hs.of_keeps k₁ (by decide)) hd hf) fun s₂ ⟨e₂, k₂⟩ => ?_
  have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact (hf.2 q hq).2.2.2.1)
  rw [b₁, hR, k₁.2.1, k₁.1 .rcx (by decide)] at e₂
  refine ⟨by simpa using e₂, (k₁.mono (by sub_regs)).trans k₂⟩

/-- `mulRow_ok` for `mulRowL`. -/
theorem mulRowL_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ts : List Reg}
    {d : Nat} (hd : d + 8 * ts.length ≤ size) (hf : Fresh ts) :
    WP isa (.block (mulRowL ts d)) s fun s' =>
      regsVal s' ts + 2 ^ (64 * ts.length) * (s'.gpr .rbp).toNat =
        regsVal s ts + (s.gpr .rcx).toNat * wordsVal s.mem base d ts.length ∧
      Keeps (.rbp :: .rax :: .rdx :: ts) s s' := by
  match ts, hd, hf with
  | [], _, _ =>
    apply WP.of_runBlock
    simp only [mulRowL, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
      State.setReg32, Option.some.injEq, exists_eq_left']
    refine ⟨by simp [regsVal, wordsVal, RegUpd.gpr_setReg], fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.1, ite_false]
  | t :: ts, hd, hf =>
    obtain ⟨htn, hta, htc, htd, htb, hti⟩ := hf.head
    rw [mulRowL, WP.block_append_iff]
    refine WP.mono (mulStepL0_ok s (readSrc_sc hs (d := d) (by simp at hd; omega_arith)) hta htd
      (by decide) (by decide) htb) fun s₁ ⟨e₁, k₁⟩ => ?_
    refine WP.mono (mulStepsL_ok ts (hs.of_keeps k₁ (by simp [Ne.symm hti])) (d := d + 8) (by simp at hd; omega_arith)
      hf.tail) fun s₂ ⟨e₂, k₂⟩ => ⟨?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
    have ht₂ : s₂.gpr t = s₁.gpr t := k₂.1 t (by simp [htn, htb, hta, htd])
    have hR₁ : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
      have := hf.tail.2 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => htn (h ▸ hq), this.2.2.2.1, this.1, this.2.2.1⟩)
    rw [k₁.2.1, hR₁, k₁.1 .rcx (by simp [Ne.symm htc])] at e₂
    simp only [regsVal, wordsVal, List.length_cons, pow64_succ, ht₂]
    rw [show (s.gpr .rcx).toNat * ((word s.mem base d).toNat + 2 ^ 64 * wordsVal s.mem base (d + 8) ts.length) =
        (s.gpr .rcx).toNat * (word s.mem base d).toNat +
          2 ^ 64 * ((s.gpr .rcx).toNat * wordsVal s.mem base (d + 8) ts.length) by
      rw [Nat.mul_add, Nat.mul_left_comm], show 2 ^ 64 * 2 ^ (64 * ts.length) * (s₂.gpr .rbp).toNat =
        2 ^ 64 * (2 ^ (64 * ts.length) * (s₂.gpr .rbp).toNat) from Nat.mul_assoc _ _ _]
    omega_arith

/-- A row, by `mulRowL` or `mulRow`. -/
theorem mulRowB_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ts : List Reg}
    {d : Nat} (late : Bool) (hd : d + 8 * ts.length ≤ size) (hf : Fresh ts) :
    WP isa (.block (mulRowB late ts d)) s fun s' =>
      regsVal s' ts + 2 ^ (64 * ts.length) * (s'.gpr .rbp).toNat =
        regsVal s ts + (s.gpr .rcx).toNat * wordsVal s.mem base d ts.length ∧
      Keeps (.rbp :: .rax :: .rdx :: ts) s s' := by
  cases late
  · exact mulRow_ok hs hd hf
  · exact mulRowL_ok hs hd hf

/-- The carry word `rbp` into `tn` and its carry into `tn1`, if that does not
overflow. -/
theorem carryUp_ok (s : State) {tn tn1 : Reg} (h1 : tn ≠ tn1)
    (hb : (s.gpr tn).toNat + 2 ^ 64 * (s.gpr tn1).toNat + (s.gpr .rbp).toNat < 2 ^ 128) :
    WP isa (.block (carryUp tn tn1)) s fun s' =>
      (s'.gpr tn).toNat + 2 ^ 64 * (s'.gpr tn1).toNat =
        (s.gpr tn).toNat + 2 ^ 64 * (s.gpr tn1).toNat + (s.gpr .rbp).toNat ∧
      Keeps [tn, tn1] s s' := by
  apply WP.of_runBlock
  simp only [carryUp, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.cf_arithFlags, RegUpd.cf_setReg, ite_true, ite_false, h1, Ne.symm h1,
    Option.some.injEq, exists_eq_left', se0]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have e0 := add_carry (s.gpr tn) (s.gpr .rbp)
    have e1 := adc_carry (s.gpr tn1) 0 (decide (2 ^ 64 ≤ (s.gpr tn).toNat + (s.gpr .rbp).toNat))
    have hz : (0 : BitVec 64).toNat = 0 := rfl
    rw [hz, Nat.add_zero] at e1
    have := (s.gpr tn1 + 0 + (BitVec.ofBool (decide (2 ^ 64 ≤ (s.gpr tn).toNat +
      (s.gpr .rbp).toNat))).setWidth 64).isLt
    have := Bool.toNat_le (decide (2 ^ 64 ≤ (s.gpr tn1).toNat +
      (decide (2 ^ 64 ≤ (s.gpr tn).toNat + (s.gpr .rbp).toNat)).toNat))
    have hc : (decide (2 ^ 64 ≤ (s.gpr tn1).toNat +
      (decide (2 ^ 64 ≤ (s.gpr tn).toNat + (s.gpr .rbp).toNat)).toNat)).toNat = 0 := by
      have := Bool.toNat_le (decide (2 ^ 64 ≤ (s.gpr tn).toNat + (s.gpr .rbp).toNat))
      omega_using [hb, e0, e1]
    omega_using [hb, e0, e1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- `rcx = t₀ m' mod 2⁶⁴`. -/
theorem uBlock_ok (s : State) {t0 : Reg} (ht : t0 ≠ .rcx) (minv : BitVec 64) :
    WP isa (.block [.movImm64 .rcx minv, .imul .rcx t0]) s
      fun s' => (s'.gpr .rcx).toNat = (s.gpr t0).toNat * minv.toNat % 2 ^ 64 ∧
        Keeps [.rax, .rcx, .rdx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execImul, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    ite_true, ht, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨redImul_toNat _ _, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.2.1, ite_false]

end VG.Proof.Mont.X86_64
