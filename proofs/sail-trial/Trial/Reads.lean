module
public import Trial.Relation
public import Trial.Marks
@[expose] public section

/-! What Arm's text says of the CPU's settings. These functions only read registers, so each answers
one value, found here as a function of the registers' values. -/

namespace Trial
open Armv9 Register
set_option autoImplicit true
variable [Hooks]

/-- The registers' values. -/
abbrev Values := (r : Register) → RegisterType r
def Held (v : Values) (σ : State) : Prop := ∀ r, σ.regs.get? r = some (v r)

/-- With these values in the registers, `p` succeeds with a result that has `P`, and changes nothing
but how many undefined values were drawn. -/
def Reads (v : Values) (p : Armv9.SailM α) (P : α → Prop) : Prop :=
  ∀ σ : State, Held v σ → ∃ a c, p σ = .ok a { σ with choiceState := c } ∧ P a

theorem Reads.pure (h : P a) : Reads v (Pure.pure a) P := fun σ _ => ⟨a, σ.choiceState, rfl, h⟩
theorem Reads.bind {p : Armv9.SailM α} {f : α → Armv9.SailM β} (h : Reads v p Q) (k : ∀ a, Q a → Reads v (f a) P) : Reads v (p >>= f) P := by
  intro σ hold
  obtain ⟨a, c, run, q⟩ := h σ hold
  obtain ⟨b, c', run', r⟩ := k a q { σ with choiceState := c } hold
  exact ⟨b, c', by simp only [Bind.bind, EStateM.bind, run, run'], r⟩
theorem Reads.mono (h : Reads v p Q) (k : ∀ a, Q a → P a) : Reads v p P := fun σ hold =>
  let ⟨a, c, run, q⟩ := h σ hold; ⟨a, c, run, k a q⟩
theorem Reads.reg (r : Register) : Reads v (readReg r) (· = v r) := by
  intro σ hold
  refine ⟨v r, σ.choiceState, ?_, rfl⟩
  simp [readReg, Sail.PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hold r, Pure.pure, EStateM.pure]
theorem Reads.choose (p : Sail.Primitive) : Reads v (Sail.PreSail.choose (ue := exception) p) fun _ => True := fun _ _ => ⟨_, _, rfl, trivial⟩
theorem Reads.assert (h : c = true) : Reads v (sail_assert c s) fun _ => True := by subst h; exact .pure trivial

/-- One answer: what `p` says from any state with these values. -/
theorem Reads.answers {p : Armv9.SailM α} (h : Reads v p (· = b)) (hold : Held v σ) : Answers σ p a ↔ a = b := by
  obtain ⟨_, c, run, rfl⟩ := h σ hold
  constructor
  · rintro ⟨σ', run'⟩; rw [run] at run'; cases run'; rfl
  · rintro rfl; exact ⟨_, run⟩

/-- The same for a program that may return early. -/
def ReadsE (v : Values) (p : Armv9.SailME ε α) (E : ε → Prop) (P : α → Prop) : Prop := Reads v (ExceptT.run p) fun | Except.ok a => P a | Except.error e => E e
theorem Reads.run {p : Armv9.SailME α α} (h : ReadsE v p P P) : Reads v (SailME.run p) P := by
  unfold SailME.run Sail.PreSail.PreSailME.run
  exact Reads.bind h fun a q => by cases a <;> exact .pure q
theorem ReadsE.pure {E : ε → Prop} (h : P a) : ReadsE v (Pure.pure a) E P := Reads.pure h
theorem ReadsE.throw {E : ε → Prop} {P : α → Prop} (h : E e) : ReadsE v (SailME.throw e) E P := Reads.pure (a := Except.error e) h
theorem ReadsE.bind {E : ε → Prop} {p : Armv9.SailME ε α} {f : α → Armv9.SailME ε β} (h : ReadsE v p E Q) (k : ∀ a, Q a → ReadsE v (f a) E P) :
    ReadsE v (p >>= f) E P := by
  unfold ReadsE at *
  exact Reads.bind h fun a q => by
    cases a with
    | ok a => exact k a q
    | error e => exact Reads.pure q
theorem ReadsE.lift {E : ε → Prop} {p : Armv9.SailM α} (h : Reads v p P) : ReadsE v (liftM p) E P :=
  Reads.bind (Q := P) h fun a q => Reads.pure (a := Except.ok a) q

/-! ## Loops -/

section
open Lean.Order
omit [Hooks] in
theorem errors {ε τ β : Type} [Nonempty ε] : ∀ _ : τ, Nonempty (EStateM.Result ε τ β) := fun s => ⟨.error Classical.ofNonempty s⟩
/-- `while` loops of Sail's programs unfold. The order on programs that this asks for is not used for anything else. -/
@[implicit_reducible] noncomputable def flat (ε τ β : Type) [Nonempty ε] : CCPO (EStateM ε τ β) :=
  inferInstanceAs (CCPO ((s : τ) → FlatOrder (@Classical.ofNonempty _ (errors (ε := ε) (β := β) s))))
noncomputable instance [Nonempty ε] : MonadTail (EStateM ε τ) where
  instCCPO β := flat ε τ β
  bind_mono_right {_ _ a f g} _ h := by
    intro s
    change FlatOrder.rel (EStateM.bind a f s) (EStateM.bind a g s)
    unfold EStateM.bind
    cases a s with
    | ok x s' => exact (show FlatOrder.rel (f x s') (g x s') from h x s')
    | error => exact FlatOrder.rel.refl
end
instance : Nonempty (Sail.Error exception) := ⟨.Unreachable⟩

/-- A loop goes on. -/
theorem loop_eq [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {f : Unit → β → m (ForInStep β)} :
    forIn Lean.Loop.mk b f = f () b >>= fun | .done s => pure s | .yield s => forIn Lean.Loop.mk s f :=
  Lean.Loop.forIn_eq_of_monadTail

end Trial
