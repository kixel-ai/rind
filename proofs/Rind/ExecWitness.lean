module
public import Rind.ExecProgram

open VG

namespace rind.witness

private theorem finish_exec {M : ISA} {n : Nat} {c : Prog M} {s u : M.State}
    (h : finish M n c s = some u) : ∃ t, Exec M c s t u := by
  induction n generalizing c s u with
  | zero => simp [finish] at h
  | succ n ih =>
    cases c <;> simp only [finish, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      reduceCtorEq] at h
    case block =>
      obtain ⟨⟨_, t⟩, e, rfl⟩ := h
      exact ⟨t, .block e⟩
    case seq =>
      obtain ⟨_, e, e'⟩ := h
      obtain ⟨_, ha⟩ := ih e
      obtain ⟨_, hb⟩ := ih e'
      exact ⟨_, .seq ha hb⟩
    case ite =>
      obtain ⟨b, hb, h⟩ := h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, he⟩ := ih h
        exact ⟨_, .iteF hb he⟩
      · simp only [↓reduceIte] at h
        obtain ⟨_, he⟩ := ih h
        exact ⟨_, .iteT hb he⟩
    case call =>
      obtain ⟨_, hc, _, e, hr⟩ := h
      obtain ⟨_, he⟩ := ih e
      exact ⟨_, .call hc he hr⟩
    case loop =>
      obtain ⟨_, e, b, hb, h⟩ := h
      obtain ⟨_, ha⟩ := ih e
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst u
        exact ⟨_, .loopExit ha hb⟩
      · obtain ⟨_, ht⟩ := ih h
        exact ⟨_, .loopNext ha hb ht⟩

/-- One non-faulting execution paired with itself instantiates both runs
of the constant-time theorem, including its agreement premise. -/
public theorem pairedRun {M : ISA} {c : Prog M} {Pre : M.State → Prop}
    {Pub : M.State → M.State → Prop} (s : M.State) (n : Nat)
    (hp : Pre s) (ha : Pub s s) (h : (finish M n c s).isSome) :
    ∃ s₁ s₂ t₁ t₂ u₁ u₂, ∃ _ : Pre s₁, ∃ _ : Pre s₂, ∃ _ : Pub s₁ s₂,
      ∃ _ : Exec M c s₁ t₁ u₁, ∃ _ : Exec M c s₂ t₂ u₂, True := by
  obtain ⟨u, he⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t, ht⟩ := finish_exec he
  exact ⟨s, s, t, t, u, u, hp, hp, ha, ht, ht, trivial⟩

end rind.witness
