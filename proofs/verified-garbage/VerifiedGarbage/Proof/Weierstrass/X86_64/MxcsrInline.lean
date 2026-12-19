module

public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified

/-!
# x86-64: code that restores MXCSR, with its calls inlined

`ctlOk` (`Mxcsr.lean`) of a code is `ctlOk` of the code with its calls
inlined (`Code.inline`), which the proofs of the functions that call others
run.
-/

@[expose] public section

namespace VG.X86_64

theorem restores_inline {a b : Prog isa} (h : restores a b = true) : restores a.inline b.inline = true := by
  unfold restores at h
  split at h
  · simp only [Code.inline]
    unfold restores
    simpa only [Code.allInstrs_inline] using h
  · cases h

/-- Code that restores MXCSR around every load of it does so with its calls inlined. -/
theorem ctlOk_inline : ∀ {c : Prog isa}, ctlOk c = true → ctlOk c.inline = true
  | .block _, h => h
  | .seq a b, h => by
    simp only [ctlOk, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Code.inline, ctlOk, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨ha, hb⟩
    · exact .inl (restores_inline h)
    · exact .inr ⟨ctlOk_inline ha, ctlOk_inline hb⟩
  | .ite _ t e, h => by
    simp only [ctlOk, Bool.and_eq_true] at h
    simp only [Code.inline, ctlOk, Bool.and_eq_true]
    exact ⟨ctlOk_inline h.1, ctlOk_inline h.2⟩
  | .loop b _, h => ctlOk_inline (c := b) h
  | .call _ b, h => h
  | .frame i b j, h => by
    simp only [ctlOk, Bool.and_eq_true] at h
    simp only [Code.inline, ctlOk, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ctlOk_inline h.1.2⟩, h.2⟩
  | .icall .., h => h

/-! ## Contracts with 16 bytes of stack

The calls use 8, for their return address; clearing the vector registers at the level `evex`
(`Impl.Scrub.X86_64.scrubAll`) needs 16. -/

/-- A contract with stack asks more than the same with none. -/
theorem Sig.pre_stack0_of {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {n : Nat} {s : State} (h : (sig.contract abi pre post wa n leak).pre s) :
    (sig.contract abi pre post wa 0 leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨hw, hrd, hwr, hpw, hres, hb, hp⟩ := h
    have hsub : ∀ r ∈ abi.reserved 0 s, r ∈ abi.reserved n s := by
      intro r hr
      simp only [abi, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
      exact List.mem_cons.mpr (.inl hr)
    refine ⟨?_, hrd, hwr, hpw, fun r hr => hres r (hsub r hr), hb, hp⟩
    simp only [abi] at hw ⊢
    split at hw
    · rename_i hl; simp only [hl, ite_true]
    · rename_i hl; simp only [hl, ite_false]; exact ⟨trivial, hw.2⟩

/-- The calls' return address is within 16 bytes of stack. -/
theorem hole_sub16 (sp : Addr) : Region.Sub (hole sp) ⟨sp - 16, 16⟩ := fun a ha => by
  simp only [hole, Region.Contains] at ha ⊢
  bv_omega

/-- No buffer is on the calls' return address, for a contract with 16 bytes of stack. -/
theorem Sig.clear_of_pre16 {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract abi pre post wa 16 leak).pre s) : Clear (hole (s.gpr .rsp)) s := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · obtain ⟨_, hrd, hwr, _, hres, _⟩ := h
    intro r hr
    have hh : (⟨s.gpr .rsp - 16, 16⟩ : Region) ∈ abi.reserved 16 s := by
      simp [abi, stackBelow]
    rcases List.mem_append.mp hr with hr | hr
    · rw [show s.rd = abi.rd s from rfl, hrd] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact (hres _ hh a (List.mem_filter.mp ha).1).symm.sub_right (hole_sub16 _)
    · rw [show s.wr = abi.wr s from rfl, hwr] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact (hres _ hh a (List.mem_filter.mp ha).1).symm.sub_right (hole_sub16 _)

/-- `Contract.Implies.stack8_abi`, for any stack. -/
theorem _root_.VG.Contract.Implies.stack_abi {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {n : Nat}
    {k₀ : Contract isa} (h : k₀.Implies (sig.contract abi pre post wa 0 leak))
    (hsat : ∃ s, (sig.contract abi pre post wa n leak).pre s) :
    k₀.Implies (sig.contract abi pre post wa n leak) :=
  ⟨fun s hs => h.pre s (Sig.pre_stack0_of hs), fun s s' hs hp => h.post s s' (Sig.pre_stack0_of hs) hp,
    fun s₁ s₂ h₁ h₂ hp => h.pub s₁ s₂ (Sig.pre_stack0_of h₁) (Sig.pre_stack0_of h₂) hp, hsat⟩

end VG.X86_64
