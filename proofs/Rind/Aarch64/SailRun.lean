module
public import Rind.Aarch64.Sail
public import Trial.EndToEnd

/-!
# Word-by-word Sail runs

`SailExec` lets a BL arrive through a silent linker veneer, so a lift
through a call is only a matching-execution witness. Read without veneers
(`Image.direct`), a BL lands on its encoded target and every step executes
the word fetched at the current PC. Such an execution is the machine's own
run (`Image.run`), a function of the start and the loaded words, so the
lifted claims hold for the run every caller observes. Where that run also stays
in the memory its process may use (`Confined`), it is one on Sail's own output
of Arm's model (`Confined.onSail`).
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- The image without linker veneers. A loading contract over it requires
each BL's encoded target to be the callee's symbol. -/
def Image.direct (im : Image) : Image := { im with veneerAt := fun _ => none }

variable {im : Image} {a b c z : Machine} {pcs : List Addr}

theorem Admits.direct {s : State} (h : Admits im s) : Admits im.direct s := ⟨h.syms, h.loads, h.stores⟩

theorem Image.run_append {m n : Nat} {xs ys : List Addr}
    (first : im.run m a = some (xs, b)) (rest : im.run n b = some (ys, c)) :
    im.run (m + n) a = some (xs ++ ys, c) := by
  induction m generalizing a xs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first).symm
    simpa using rest
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [Image.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at first ⊢
    obtain ⟨w, fetch, d, ok, ⟨ws, e⟩, run, eq⟩ := first
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq.symm
    exact ⟨w, fetch, d, ok, _, ih run, rfl⟩

/-- Without veneers, a Sail execution is the machine's own run. -/
theorem SailExec.run (h : SailExec im.direct a pcs z) : im.Runs a pcs z := by
  induction h with
  | nil => rfl
  | word fetch ok | bl fetch _ ok =>
    simp only [Image.Runs, List.length_singleton, Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff]
    exact ⟨_, fetch, _, ok, _, rfl, rfl⟩
  | seq _ _ left right =>
    rw [Image.Runs, List.length_append]
    exact Image.run_append left right

/-- The machine's run is a Sail execution of its image, with or without veneers. -/
theorem Image.Runs.sail (h : im.Runs a pcs z) : SailExec im a pcs z := by
  induction pcs generalizing a with
  | nil =>
    obtain rfl := (Prod.mk.inj (Option.some.inj h)).2
    exact .nil _
  | cons p pcs ih =>
    simp only [Image.Runs, List.length_cons, Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨w, fetch, b, ok, ⟨xs, y⟩, run, eq⟩ := h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj eq
    exact .seq (xs := [a.pc]) (.word fetch ok) (ih run)

/-- Where a run may go does not matter to what it does. -/
theorem Confined.exec {im : Image} (h : Confined im a pcs z) : SailExec im a pcs z := by
  induction h with
  | nil => exact .nil _
  | word fetch ok => exact .word fetch ok
  | bl fetch enc ok => exact .bl fetch enc ok
  | seq _ _ left right => exact .seq left right

/-- With no veneer, a call's target is its callee, so this is also a run where veneers are allowed. -/
theorem Confined.indirect (h : Confined im.direct a pcs z) : Confined im a pcs z := by
  induction h with
  | nil => exact .nil _
  | word fetch ok stays | bl fetch _ ok stays => exact .word fetch ok stays
  | seq _ _ left right => exact .seq left right

theorem step_same : Trial.step = step execute := by
  funext w m
  simp only [Trial.step, step]
  rcases dispatch w with _ | f <;> [rfl; (cases f <;> rfl)]

theorem runs_same (n : Nat) (a : Machine) : Trial.runs im.fetch n a = im.run n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Trial.runs, Image.run, step_same, ih]

theorem stays_append {loads stores : Addr → Prop} {m n : Nat} {xs : List Addr} (first : im.run m a = some (xs, b))
    (left : Trial.StaysFor loads stores im.fetch m a) (right : Trial.StaysFor loads stores im.fetch n b) :
    Trial.StaysFor loads stores im.fetch (m + n) a := by
  induction m generalizing a xs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first).symm
    simpa using right
  | succ m ih =>
    simp only [Image.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at first
    obtain ⟨w, fetch, d, ok, ⟨ws, e⟩, run, eq⟩ := first
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq.symm
    rw [Nat.add_right_comm]
    intro v c fetch' ok'
    obtain rfl := Option.some.inj (fetch.symm.trans fetch')
    obtain rfl := Option.some.inj (ok.symm.trans (congrFun (congrFun step_same w) a ▸ ok'))
    have here := left w d fetch ok'
    exact ⟨here.1, ih run here.2⟩

/-- A run is one on Sail's output if it stays in the memory its process may use. -/
theorem SailExec.onSail (h : SailExec im.direct a pcs z) (stays : Trial.StaysFor im.loads im.stores im.fetch pcs.length a) :
    im.OnSail a pcs z :=
  Trial.onSail ((runs_same _ a).trans h.run) stays

theorem Confined.onSail (h : Confined im.direct a pcs z) : im.OnSail a pcs z := by
  refine h.exec.onSail ?_
  induction h with
  | nil => trivial
  | word fetch ok stays | bl fetch _ ok stays =>
    intro v c fetch' ok'
    obtain rfl := Option.some.inj (fetch.symm.trans fetch')
    obtain rfl := Option.some.inj (ok.symm.trans (congrFun (congrFun step_same _) _ ▸ ok'))
    exact ⟨stays, trivial⟩
  | seq left _ ih ih' =>
    rw [List.length_append]
    exact stays_append left.exec.run ih ih'

/-- Executions from `a` and `b` with the same fetched PCs and appended data
addresses, each through RET to its own link with its own postcondition. -/
def Paired (exec : Machine → List Addr → Machine → Prop) (a b : Machine)
    (P Q : State → Prop) : Prop :=
  ∃ pcs data x y v w, exec a pcs x ∧ exec b pcs y ∧ RindRelated v x ∧ RindRelated w y ∧
    P v ∧ Q w ∧ x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ Logged a x data ∧ Logged b y data

theorem Paired.mono {E F : Machine → List Addr → Machine → Prop} {P Q : State → Prop}
    (f : ∀ {a pcs z}, E a pcs z → F a pcs z) (h : Paired E a b P Q) : Paired F a b P Q := by
  obtain ⟨pcs, data, x, y, v, w, e, e', rest⟩ := h
  exact ⟨pcs, data, x, y, v, w, f e, f e', rest⟩

/-- Through a veneer-free image, paired executions are the machines' own runs. -/
theorem Paired.direct {P Q : State → Prop} (h : Paired (Confined im.direct) a b P Q) :
    Paired im.OnSail a b P Q :=
  h.mono Confined.onSail

/-- Two fixed-trace input contracts share one decoder through the outer RET. -/
theorem ThroughRet.paired {code : Prog isa} {s s' : State} {t : List Leak}
    (lift : ThroughRet im code a.pc)
    (pc : b.pc = a.pc) (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : Admits im s) (sym' : Admits im s')
    (P Q : State → Prop)
    (left : ∀ u, ∃ v, Exec isa code (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ P v)
    (right : ∀ u, ∃ w, Exec isa code (feed s' u) t w ∧ w.vg.gpr .x30 = s'.vg.gpr .x30 ∧ Q w) :
    Paired (Confined im) a b P Q := by
  obtain ⟨_, unique, go⟩ := lift
  obtain ⟨_, _, _, _, path, rv, lr, post, obs, log⟩ := go t P rel sym rfl left
  obtain ⟨_, _, _, _, path', relW, lr', post', obs', log'⟩ := go t Q rel' sym' pc right
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨_, _, _, _, _, _, path, path', rv, relW, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine

/-- info: 'ArmPilot.Routine.SailExec.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.SailExec.run

/-- info: 'ArmPilot.Routine.Image.Runs.sail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.Image.Runs.sail
