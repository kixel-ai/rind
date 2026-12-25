module
public import Trial.Forms.IntegerForms
public import Trial.Forms.IntegerLoops
public import Trial.Forms.Branch
public import Trial.Forms.MemorySingle
public import Trial.Forms.MemoryPair
public import Trial.Forms.MemoryVector
public import Trial.Forms.MemoryElementForms
public import Trial.Forms.MemoryMultipleForms
public import Trial.Forms.Vector
@[expose] public section

/-! The result, for any instruction word, and for any run of them. -/
namespace Trial
open Armv9 Register

/-- What `w` loads and stores from `m` to `m'` is in `loads` and `stores`. -/
def Stays (loads stores : BitVec 64 → Prop) (w : BitVec 32) (m m' : ArmPilot.Machine) : Prop := ∀ f, ArmPilot.dispatch w = some f →
  ∀ a ∈ m'.trace.drop m.trace.length, Within (if (accesses f).2 then stores else loads) a (accesses f).1

/-- The same of `n` instructions. -/
def StaysFor (loads stores : BitVec 64 → Prop) (fetch : BitVec 64 → Option (BitVec 32)) : Nat → ArmPilot.Machine → Prop
  | 0, _ => True
  | n + 1, m => ∀ w m', fetch m.pc = some w → step w m = some m' → Stays loads stores w m m' ∧ StaysFor loads stores fetch n m'

theorem Stays.mono (h : Stays loads stores w m m') (l : ∀ p, loads p → loads' p) (s : ∀ p, stores p → stores' p) : Stays loads' stores' w m m' := by
  intro f d a i b hb
  have := h f d a i b hb
  cases e : (accesses f).2 <;> simp only [e, Bool.false_eq_true, ite_true, ite_false] at this ⊢
  · exact l _ this
  · exact s _ this
theorem StaysFor.mono (l : ∀ p, loads p → loads' p) (s : ∀ p, stores p → stores' p) : ∀ {n m}, StaysFor loads stores fetch n m → StaysFor loads' stores' fetch n m
  | 0, _, _ => trivial
  | _ + 1, _, h => fun w m' f r => ⟨(h w m' f r).1.mono l s, StaysFor.mono l s (h w m' f r).2⟩

variable [Hooks]

omit [Hooks] in
/-- The slice's step is its decoding and then `stepRun`. -/
theorem step_eq (d : ArmPilot.dispatch w = some f) (run : step w m = some m') (low : m'.pc.toNat < 2 ^ 55) : stepRun f m = some ((), m') := by
  simp only [step, d, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at run
  obtain ⟨m₁, run, done⟩ := run
  obtain ⟨⟨⟨⟩, _⟩, run', rfl⟩ := Option.map_eq_some_iff.mp run
  unfold stepRun
  refine Option.bind_eq_some_iff.mpr ⟨_, run', ?_⟩
  cases h : branches f <;> simp only [h, ite_true, Bool.false_eq_true, ite_false, Option.pure_def, Option.some.injEq] at done ⊢ <;> subst done
  · rfl
  · exact ite_eq_left low

omit [Hooks] in
theorem bind_ok {ε τ α β : Type} {s s' : τ} {b : β} {p : EStateM ε τ α} {f : α → EStateM ε τ β} (h : (p >>= f) s = .ok b s') : ∃ a s₁, p s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [Bind.bind, EStateM.bind] at h
  cases e : p s with
  | ok a s₁ => rw [e] at h; exact ⟨a, s₁, rfl, h⟩
  | error => rw [e] at h; cases h

/-- The end of Arm's step does what `finish` does, but keeps the note of whether it branched. -/
theorem finish_eq [Cpu] {σ σ' : State} (h : finish σ = .ok () σ') (r : Related σ' m) : ∃ σ'' t,
    (do if ← readReg .__BranchTaken then pure () else writeReg ._PC ((← readReg ._PC) + 4) : Armv9.SailM Unit) σ = .ok () σ'' ∧ Related σ'' m t := by
  have back {t} (τ : State) (hb : τ.regs.get? .__BranchTaken = some t) (e : σ' = { τ with regs := τ.regs.insert .__BranchTaken false }) : Related τ m t := by
    have same : ({ τ with regs := (τ.regs.insert .__BranchTaken false).insert .__BranchTaken t } : State) = τ := by
      obtain ⟨regs, c, o⟩ := τ
      congr 1
      apply Std.ExtDHashMap.ext_get?
      intro q
      simp only [Std.ExtDHashMap.get?_insert]
      by_cases e : Register.__BranchTaken = q
      · subst e; simpa using hb.symm
      · simp [e]
    have := r.mark t
    subst e
    rwa [same] at this
  cases held : σ.regs.get? .__BranchTaken with
  | none => simp only [finish, bind, EStateM.bind, readReg_eq, held] at h; cases h
  | some t =>
    cases t with
    | true =>
      rw [finish_taken held] at h
      refine ⟨σ, true, ?_, back σ held (by cases h; rfl)⟩
      simp only [bind, EStateM.bind, readReg_eq, held]; rfl
    | false =>
      cases pc : σ.regs.get? ._PC with
      | none =>
        simp only [finish, bind, EStateM.bind, readReg_eq, held] at h
        rw [ite_eq_right (by decide)] at h
        simp only [EStateM.bind, readReg_eq, pc] at h; cases h
      | some a =>
        rw [finish_not held pc] at h
        refine ⟨{ σ with regs := σ.regs.insert ._PC (a + 4#64) }, false, ?_, back _ ?_ (by cases h; rfl)⟩
        · simp only [bind, EStateM.bind, readReg_eq, held]
          rw [ite_eq_right (by decide)]
          simp only [EStateM.bind, readReg_eq, pc]; rfl
        · show (σ.regs.insert ._PC (a + 4#64)).get? .__BranchTaken = _
          rw [Std.ExtDHashMap.get?_insert]; simpa using held

section
variable [El0]

/-- The same assumptions, where the trace has `k` accesses or more. -/
abbrev counting (k : Nat) : Cpu := { (inferInstance : Cpu) with Holds := fun s mem trace => Cpu.Holds s mem trace ∧ k ≤ trace.length }
theorem related_counting {σ : State} : @Related _ (counting k) σ m t ↔ Related σ m t ∧ k ≤ m.trace.length := by
  constructor
  · rintro ⟨m, a, b, c, d, e, f, g, h, i, j, k, l, n⟩
    exact ⟨⟨m.1, a, b, c, d, e, f, g, h, i, j, k, l, n⟩, m.2⟩
  · rintro ⟨⟨m, a, b, c, d, e, f, g, h, i, j, k, l, n⟩, t⟩
    exact @Related.mk _ (counting _) _ _ _ ⟨m, t⟩ a b c d e f g h i j k l n
theorem Refines.counting {q : ArmPilot.SailM β} [Keeps q] {R : α → β → Prop} (h : Refines R p q) : @Refines _ _ _ (counting k) R p q := by
  intro σ m b m' r ok
  obtain ⟨r, hk⟩ := related_counting.mp r
  obtain ⟨a, σ', run, e, r'⟩ := h σ m b m' r ok
  exact ⟨a, σ', run, e, related_counting.mpr ⟨r', Nat.le_trans hk (Keeps.keeps ok).length_le⟩⟩
abbrev since (k : Nat) : El0 := { counting k with
  Mem_read := fun n w => (El0.Mem_read n w).counting
  Mem_set := fun n w => (El0.Mem_set n w).counting
  Mem_read_pair := fun n w => (El0.Mem_read_pair n w).counting
  Mem_set_pair := fun n w => (El0.Mem_set_pair n w).counting
  NewAccDesc := El0.NewAccDesc.counting
  BRBEBranch := El0.BRBEBranch.counting
  SPEBranch := El0.SPEBranch.counting }

theorem form (f : ArmPilot.Fields) : Form f := by
  have some : (isInteger f || isHint f || isIntegerLoop f || isBranch f || isMemorySingle f || isMemoryPair f || isMemoryVector f ||
    isMemoryElement f || isMemoryMultiple f || isVector f) = true := by cases f <;> rfl
  simp only [Bool.or_eq_true] at some
  rcases some with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact integer f h
  · exact hint f h
  · exact integerLoop f h
  · exact branch f h
  · exact memorySingle f h
  · exact memoryPair f h
  · exact memoryVector f h
  · exact memoryElement f h
  · exact memoryMultiple f h
  · exact vector f h

/-- What is proven of every word: whatever the slice does with it, Sail does, if it loads and stores
where EL0 may and goes to a PC below 2^55. -/
def Agrees [Cpu] (w : BitVec 32) : Prop := ∀ σ m m' pc t, Related σ m t → Supported w → step w m = some m' →
  m'.pc.toNat < 2 ^ 55 → Stays Cpu.loads Cpu.stores w m m' → ∃ σ' t', sailStep pc w σ = .ok () σ' ∧ Related σ' m' t'

theorem agrees (w : BitVec 32) : Agrees w := by
  intro σ m m' pc t r has run low stays
  cases d : ArmPilot.dispatch w with
  | none => simp [step, d] at run
  | some f =>
    obtain ⟨fixed, need, n, eq⟩ := decodes w pc f d
    have r₁ := ((r.mark false).insert (r := .SEE) (x := (-1 : Int)) rfl).insert (r := .SEE) (x := n) rfl
    let k := m.trace.length
    have : @Later _ (counting k) k := @Later.mk _ (counting k) k fun h => h.2
    have run : (stepRun f >>= @checked _ (counting k) _ k (accesses f).1 (accesses f).2) m = some ((), m') := by
      have fits : @Fits _ (counting k) k (accesses f).1 (accesses f).2 m'.trace := stays f d
      simp only [Bind.bind, StateT.bind, step_eq d run low, Option.bind, checked, fits, ite_true]
    obtain ⟨_, σ', run', -, r'⟩ := @form _ (since k) f fixed (fun g h => has.needs (need g) h) k this _ m () m'
      (related_counting.mpr ⟨r₁, Nat.le_refl _⟩) run
    obtain ⟨⟨⟩, σ₂, body, last⟩ := bind_ok run'
    obtain ⟨σ'', t', last', r''⟩ := finish_eq last (related_counting.mp r').1
    refine ⟨σ'', t', ?_, r''⟩
    have first := (eq { σ with regs := (σ.regs.insert .__BranchTaken false).insert .SEE (-1) } (by simp)).trans body
    refine .trans ?_ last'
    unfold sailStep
    show (Functions.__DecodeA64 pc w >>= fun _ => _) { σ with regs := (σ.regs.insert .__BranchTaken false).insert .SEE (-1) } = _
    simp only [Bind.bind, EStateM.bind, first]

theorem allAgree (fetch : BitVec 64 → Option (BitVec 32)) (code : ∀ p w, fetch p = some w → p.toNat < 2 ^ 55) (n : Nat) :
    ∀ σ m t pcs m', Related σ m t → runs fetch n m = some (pcs, m') → (∀ p ∈ pcs, ∀ w, fetch p = some w → Supported w) →
      m'.pc.toNat < 2 ^ 55 → StaysFor Cpu.loads Cpu.stores fetch n m → ∃ σ' t', sailRuns fetch n σ = .ok pcs σ' ∧ Related σ' m' t' := by
  induction n with
  | zero => intro σ m t pcs m' r run _ _ _; cases run; exact ⟨σ, t, rfl, r⟩
  | succ n ih =>
    intro σ m t pcs m' r run ok low stays
    simp only [runs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at run
    obtain ⟨w, here, m₁, one, ⟨rest, _⟩, more, eq⟩ := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have next : m₁.pc.toNat < 2 ^ 55 := by
      cases n with
      | zero => cases more; exact low
      | succ n =>
        simp only [runs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at more
        obtain ⟨_, there, _⟩ := more
        exact code _ _ there
    obtain ⟨σ₁, t₁, one', r₁⟩ := agrees w σ m m₁ m.pc.toNat t r (ok m.pc (.head _) w here) one next (stays w m₁ here one).1
    obtain ⟨σ₂, t₂, more', r₂⟩ := ih σ₁ m₁ t₁ rest _ r₁ more (fun a h => ok a (.tail _ h)) low (stays w m₁ here one).2
    refine ⟨σ₂, t₂, ?_, r₂⟩
    have pc : Functions.PC_read () σ = .ok m.pc σ := by show readReg ._PC σ = _; rw [readReg_eq, r.pc]
    simp [sailRuns, Bind.bind, EStateM.bind, pc, here, one', more', Pure.pure, EStateM.pure]

end

omit [Hooks] in
/-- Whatever the slice does over any number of instructions, Sail does, if the accesses stay in
`loads` and `stores`. This is what turns a theorem about `ArmPilot` into one about Sail's output. -/
theorem onSail {fetch : BitVec 64 → Option (BitVec 32)} {loads stores : BitVec 64 → Prop} {a z : ArmPilot.Machine} {pcs : List (BitVec 64)}
    (run : runs fetch pcs.length a = some (pcs, z)) (stays : StaysFor loads stores fetch pcs.length a) : OnSail fetch loads stores a pcs z := by
  intro _ _ code low ok l s σ t r
  exact allAgree fetch code pcs.length σ a t pcs z r run ok low (stays.mono l s)

end Trial
