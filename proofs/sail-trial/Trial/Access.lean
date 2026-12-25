module
public import Trial.Refines
@[expose] public section

/-! Accesses that EL0 may make. `El0` says nothing of the others, so a memory form is proven only for
runs that make none. A run's trace tells: `checked`, put after the slice's program, refuses the rest.
As `Refines` asks nothing where the slice's program fails, its rules then need no new hypothesis. -/

namespace Trial
open Armv9
set_option autoImplicit true

/-- `q` forgets no access. -/
class Keeps (q : ArmPilot.SailM β) : Prop where
  keeps {m b m'} : q m = some (b, m') → m.trace <+: m'.trace

theorem run_bind {q : ArmPilot.SailM β} {g : β → ArmPilot.SailM γ} (h : (q >>= g) m = some r) : ∃ b m', q m = some (b, m') ∧ g b m' = some r := by
  cases e : q m with
  | none => simp [Bind.bind, StateT.bind, e] at h
  | some s => exact ⟨s.1, s.2, rfl, by simpa [Bind.bind, StateT.bind, e] using h⟩

theorem Keeps.of {q : ArmPilot.SailM β} (h : ∀ m r, q m = some r → r.2.trace = m.trace) : Keeps q where
  keeps e := by rw [← h _ _ e]; exact List.prefix_refl _
instance {q : ArmPilot.SailM β} {g : β → ArmPilot.SailM γ} [Keeps q] [∀ b, Keeps (g b)] : Keeps (q >>= g) where
  keeps h := let ⟨_, _, a, b⟩ := run_bind h; (Keeps.keeps a).trans (Keeps.keeps b)
instance {c : Prop} [Decidable c] {p q : ArmPilot.SailM β} [Keeps p] [Keeps q] : Keeps (if c then p else q) where
  keeps h := by split at h <;> exact Keeps.keeps h
instance : Keeps (Pure.pure b : ArmPilot.SailM β) := .of fun _ _ h => by cases h; rfl
instance : Keeps (ArmPilot.reject : ArmPilot.SailM β) := .of fun _ _ h => by cases h
instance : Keeps (ArmPilot.X_read r w) := .of fun _ _ h => by
  unfold ArmPilot.X_read at h; split at h <;> cases h <;> rfl
instance : Keeps (ArmPilot.SP_read ()) := .of fun _ _ h => by cases h; rfl
instance : Keeps (ArmPilot.V_read r w) := .of fun _ _ h => by cases h; rfl
instance : Keeps (ArmPilot.CheckSPAlignment ()) := .of fun _ _ h => by
  unfold ArmPilot.CheckSPAlignment at h; split at h <;> cases h; rfl
instance : Keeps (ArmPilot.X_set r w v) := .of fun _ _ h => by
  unfold ArmPilot.X_set at h; split at h <;> cases h <;> rfl
instance : Keeps (ArmPilot.SP_set v) := .of fun _ _ h => by cases h; rfl
instance : Keeps (ArmPilot.V_set r w v) := .of fun _ _ h => by cases h; rfl
instance : Keeps (ArmPilot.Mem_read a n) where keeps h := by cases h; exact List.prefix_append _ _
instance : Keeps (ArmPilot.Mem_set a n v) where keeps h := by cases h; exact List.prefix_append _ _
instance : Keeps (ArmPilot.readGroup a n b k) where keeps h := by cases h; exact List.prefix_append _ _
instance : Keeps (ArmPilot.writeGroup a n b k v) where keeps h := by cases h; exact List.prefix_append _ _

section
variable [Hooks] [Cpu]

/-- Where EL0 may store, or load. -/
def may (store : Bool) : BitVec 64 → Prop := if store then Cpu.stores else Cpu.loads

/-- From the `k`th access on, all are `n` bytes that EL0 may store to, or load from. -/
def Fits (k n : Nat) (store : Bool) (trace : List (BitVec 64)) : Prop := ∀ a ∈ trace.drop k, Within (may store) a n

open Classical in
/-- Refuse a run whose accesses do not fit. -/
noncomputable def checked (k n : Nat) (store : Bool) (b : β) : ArmPilot.SailM β :=
  fun m => if Fits k n store m.trace then some (b, m) else none

/-- The trace so far has `k` accesses or more. -/
class Later (k : Nat) : Prop where
  later {s mem trace} : Cpu.Holds s mem trace → k ≤ trace.length

/-- `q` succeeds only if the accesses before it fit. -/
class Checks (q : ArmPilot.SailM β) (k n : outParam Nat) (store : outParam Bool) : Prop where
  fits {m r} : q m = some r → Fits k n store m.trace

theorem Fits.before {l l' : List (BitVec 64)} (h : Fits k n st l') (p : l <+: l') : Fits k n st l := by
  obtain ⟨r, rfl⟩ := p
  intro a i
  refine h a ?_
  rw [List.drop_append]
  exact List.mem_append_left _ i

instance : Checks (checked k n st b : ArmPilot.SailM β) k n st where
  fits h := by
    unfold checked at h
    split at h
    · assumption
    · cases h
instance {q : ArmPilot.SailM β} {g : β → ArmPilot.SailM γ} [Keeps q] [∀ b, Checks (g b) k n st] : Checks (q >>= g) k n st where
  fits h := let ⟨_, _, a, b⟩ := run_bind h; (Checks.fits b).before (Keeps.keeps a)
instance {c : Prop} [Decidable c] {p q : ArmPilot.SailM β} [Checks p k n st] [Checks q k n st] : Checks (if c then p else q) k n st where
  fits h := by split at h <;> exact Checks.fits h

/-- The last step, if it makes no access. -/
theorem Refines.last {R : α → β → Prop} (h : Refines R p q) : Refines R p (q >>= checked k n st) := by
  intro σ m b m' rel ok
  obtain ⟨b₁, m₁, e, c⟩ := run_bind ok
  unfold checked at c
  split at c
  · cases c; exact h σ m b m' rel e
  · cases c

theorem Refines.done {R : α → β → Prop} (h : Refines R p (Pure.pure b)) : Refines R p (checked k n st b) := by
  have := h.last (k := k) (n := n) (st := st)
  rwa [pure_bind] at this

/-- A step that makes accesses, if whatever follows checks them. -/
theorem Refines.within {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Armv9.SailM γ} {g : β → ArmPilot.SailM δ}
    (h : Refines R p (q >>= checked k n st)) [∀ b, Checks (g b) k n st] (rest : ∀ a b, R a b → Refines R' (f a) (g b)) :
    Refines R' (p >>= f) (q >>= g) := by
  intro σ m c m' rel ok
  obtain ⟨b, m₁, e, t⟩ := run_bind ok
  obtain ⟨a, σ₁, run, r, rel₁⟩ := h σ m b m₁ rel (by
    simp only [Bind.bind, StateT.bind, e, Option.bind, checked, Checks.fits t, ite_true])
  obtain ⟨c', σ₂, run₂, r₂, rel₂⟩ := rest a b r σ₁ m₁ c m' rel₁ t
  exact ⟨c', σ₂, by simp [Bind.bind, EStateM.bind, run, run₂], r₂, rel₂⟩

/-- The accesses `q` makes, `n` bytes each, are what `h` needs. -/
theorem Refines.access [Later k] {R : α → β → Prop} {q : ArmPilot.SailM β} (h : Within (may st) a size → Refines R p q)
    (asks : ∀ {m b m'}, q m = some (b, m') → ∃ l, m'.trace = m.trace ++ l ∧ ((∀ x ∈ l, Within (may st) x n) → Within (may st) a size)) :
    Refines R p (q >>= checked k n st) := by
  intro σ m b m' rel ok
  obtain ⟨b₁, m₁, e, c⟩ := run_bind ok
  have fits := Checks.fits c
  obtain ⟨l, t, need⟩ := asks e
  unfold checked at c
  rw [ite_eq_left fits] at c
  cases c
  refine h (need fun x i => fits x ?_) σ m b m' rel e
  rw [t, List.drop_append_of_le_length (Later.later rel.memory)]
  exact List.mem_append_right _ i
end

end Trial
