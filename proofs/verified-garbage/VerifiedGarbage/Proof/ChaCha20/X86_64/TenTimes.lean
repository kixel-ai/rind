module

public import VerifiedGarbage.Impl.ChaCha20.X86_64
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# ChaCha20 on x86-64: the ten double rounds, counted in `rax`

`tenTimes c` runs `c` ten times (`tenTimes_ok`), for an invariant that writes
of `rax` and the flags alone keep. What it leaves in `rax` is unknown to the
proofs: they compare the state after it with the one before, but for `rax`
(`s.setReg .rax x`, `gprRax`).
-/

@[expose] public section

namespace VG.Proof.ChaCha20.X86_64

open VG VG.X86_64
open VG.Impl.ChaCha20.X86_64 (tenTimes)

/-- `s` with `x` in `rax` and other flags. -/
abbrev raxFlags (s : State) (x : BitVec 64) (cf of zf sf : Option Bool) : State :=
  (s.setReg .rax x).setFlags cf of zf sf

/-- Registers that agree but for `rax`, with one value in `rax`. -/
theorem gprRax {s s' : State} {x : BitVec 64} (h : s'.gpr = (s.setReg .rax x).gpr) (y : BitVec 64) :
    (s'.setReg .rax y).gpr = (s.setReg .rax y).gpr := by
  funext r
  by_cases hr : r = .rax
  · subst hr; rw [RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_self]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_setReg_of_ne _ _ hr, h, RegUpd.gpr_setReg_of_ne _ _ hr]

theorem gprRax' {s s' : State} (h : s'.gpr = s.gpr) (y : BitVec 64) :
    (s'.setReg .rax y).gpr = (s.setReg .rax y).gpr := by
  funext r
  by_cases hr : r = .rax
  · subst hr; rw [RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_self]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_setReg_of_ne _ _ hr, h]

theorem gprRax_self (s : State) : s.gpr = (s.setReg .rax (s.gpr .rax)).gpr := by
  funext r
  by_cases hr : r = .rax
  · subst hr; rw [RegUpd.gpr_setReg_self]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr]

set_option simprocs false in
theorem movTen_ok (s : State) : WP isa (.block [.mov32 .rax (.imm 10)]) s fun s' => s' = s.setReg .rax 10 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, State.setReg32, Option.map_some,
    Option.some.injEq, exists_eq_left']
  rfl

set_option simprocs false in
theorem subOne_ok (s : State) :
    WP isa (.block [.alu32 .sub .rax (.imm 1)]) s fun s' =>
      ∃ cf of sf, s' = raxFlags s (((s.gpr .rax).setWidth 32 - 1).setWidth 64) cf of
        (some ((s.gpr .rax).setWidth 32 - 1 == 0)) sf := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, execAlu32, arithFlags, State.setReg32,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨_, _, _, rfl⟩

/-- `tenTimes c`, for an invariant `I n` after `n` runs of `c`, each keeping
`rax`, that holds through writes of `rax` and the flags. -/
theorem tenTimes_ok {c : Prog isa} (I : Nat → State → Prop)
    (hkeep : ∀ n s x cf of zf sf, I n s → I n (raxFlags s x cf of zf sf))
    (hstep : ∀ n s, I n s → WP isa c s fun s' => I (n + 1) s' ∧ s'.gpr .rax = s.gpr .rax)
    {s : State} (h : I 0 s) : WP isa (tenTimes c) s (I 10) := by
  unfold tenTimes
  refine WP.seq (WP.mono (movTen_ok s) fun s₁ e₁ => ?_)
  have h₁ : I 0 s₁ := by rw [e₁]; exact hkeep 0 s 10 s.cf s.of s.zf s.sf h
  have r₁ : s₁.gpr .rax = BitVec.ofNat 64 10 := by rw [e₁, RegUpd.gpr_setReg_self]; rfl
  let J : Nat → State → Prop := fun k s => 1 ≤ k ∧ k ≤ 10 ∧ I (10 - k) s ∧ s.gpr .rax = BitVec.ofNat 64 k
  refine WP.loop (M := isa) J (fun k s ⟨hk1, hk, hI, hr⟩ => ?_) 10 s₁ ⟨by decide, by decide, h₁, r₁⟩
  refine WP.seq (WP.mono (hstep _ s hI) fun t ⟨hI', hr'⟩ => ?_)
  refine WP.mono (subOne_ok t) fun u ⟨cf, of, sf, e⟩ => ?_
  have e32 : ∀ k < 11, 1 ≤ k → (BitVec.ofNat 64 k).setWidth 32 - 1 = BitVec.ofNat 32 (k - 1) := by decide
  have e64 : ∀ k < 11, (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := by decide
  have ez : ∀ k < 11, (BitVec.ofNat 32 k == 0) = decide (k = 0) := by decide
  rw [hr', hr, e32 k (by omega) hk1, e64 _ (by omega), ez _ (by omega)] at e
  have hu : I (10 - (k - 1)) u := by
    rw [e, show 10 - (k - 1) = 10 - k + 1 by omega]; exact hkeep _ _ _ _ _ _ _ hI'
  have zu : u.zf = some (decide (k - 1 = 0)) := by rw [e]; rfl
  have ru : u.gpr .rax = BitVec.ofNat 64 (k - 1) := by rw [e, RegUpd.gpr_setFlags, RegUpd.gpr_setReg_self]
  by_cases hl : k = 1
  · exact .inl ⟨by simp [eval, zu, hl], by subst hl; exact hu⟩
  · exact .inr ⟨by simp only [eval, zu, show k - 1 ≠ 0 by omega, decide_false]; rfl,
      k - 1, by omega, by omega, by omega, hu, ru⟩

end VG.Proof.ChaCha20.X86_64
