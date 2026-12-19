module
public import Rind.Aarch64.SailImage

/-!
# Lifting RindIsa runs without calls

A call-free RindIsa program never reads VG's environment inputs, so one
successful model run supplies the run for every input stream that `Lifts`
asks for. Under a placement certificate (`Layout`) such a run therefore
reaches the layout's exit in Sail, and the fetched PCs and data addresses
are a function of the model trace alone (`Lifted`). Correctness and
constant-time theorems about the model compose with this directly.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Blocks, branches and loops only. Calls consume environment inputs. -/
def callFree : Prog isa → Bool
  | .block _ => true
  | .seq a b | .ite _ a b => callFree a && callFree b
  | .loop a _ => callFree a
  | _ => false

theorem execBlock_feed (is : List Instr) (s : State) (u : Inputs) :
    execBlock isa is (feed s u) = (execBlock isa is s).map fun p => (feed p.1 u, p.2) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [execBlock, exec_feed, addrs_feed]
    cases exec i s with
    | none => rfl
    | some m => simp only [Option.map_some, ih, Option.map_map]; rfl

theorem eval_feed (c : Cond) (s : State) (u : Inputs) : isa.eval c (feed s u) = isa.eval c s := by
  cases c with
  | vg c => cases c <;> rfl
  | flags cc => cases cc <;> rfl

theorem run_feed {c : Prog isa} {s b : State} {t : List Leak} (e : Exec isa c s t b)
    (flat : callFree c) (u : Inputs) : Exec isa c (feed s u) t (feed b u) := by
  induction e with
  | block ok => exact .block (by rw [execBlock_feed, ok]; rfl)
  | seq _ _ l r =>
    simp only [callFree, Bool.and_eq_true] at flat
    exact .seq (l flat.1) (r flat.2)
  | iteT test _ ih =>
    simp only [callFree, Bool.and_eq_true] at flat
    exact .iteT ((eval_feed _ _ _).trans test) (ih flat.1)
  | iteF test _ ih =>
    simp only [callFree, Bool.and_eq_true] at flat
    exact .iteF ((eval_feed _ _ _).trans test) (ih flat.2)
  | loopExit _ test ih => exact .loopExit (ih flat) ((eval_feed _ _ _).trans test)
  | loopNext _ test _ ih ih' => exact .loopNext (ih flat) ((eval_feed _ _ _).trans test) (ih' flat)
  | call | frame | icall | icallNext => simp [callFree] at flat

theorem feed_self (s : State) : feed s s.vg.unknowns = s := rfl

theorem _root_.ArmPilot.RindRelated.unfeed {s : State} {a : Machine} {u : Inputs} (h : RindRelated (Routine.feed s u) a) :
    RindRelated s a :=
  ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩

variable {im : Image} {c : Prog isa} {p r : Addr}

/-- Every successful model run from `p` reaches `r` in Sail. The fetched
PCs and data addresses are decoded from the model trace alone. -/
def Lifted (im : Image) (c : Prog isa) (p r : Addr) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ {s a t b}, Exec isa c s t b → RindRelated s a → s.vg.syms = im.symbols →
    a.pc = p → ∃ pcs data z, SailExec im a pcs z ∧ RindRelated b z ∧ z.pc = r ∧ D t pcs data ∧
      z.trace = a.trace ++ data

theorem Lifts.lifted (h : Lifts im c p r) (flat : callFree c) : Lifted im c p r := by
  obtain ⟨D, hd, go⟩ := h
  refine ⟨D, hd, ?_⟩
  intro s a t b e rel sym pc
  obtain ⟨t', b', xs, pcs, z, run, path, rb, _, pz, data, obs, log⟩ :=
    go s a t.length rel sym pc fun u => ⟨t, _, run_feed e flat u, Nat.le_refl _⟩
  have same := (run b'.vg.unknowns).det (run_feed e flat _)
  rw [feed_self] at same
  obtain ⟨rfl, hb⟩ := same
  rw [hb] at rb
  exact ⟨pcs, data, z, path, rb.unfeed, pz, obs, log⟩

theorem Layout.lifted (h : Layout im c p r) (ok : supportedCode c) (flat : callFree c) :
    Lifted im c p r :=
  (h.lifts ok).lifted flat

/-- Two runs with the same model trace fetch the same PCs and append the
same data addresses, whatever their registers and memory. -/
theorem Lifted.same (h : Lifted im c p r) {s u a b t s' u'} (e : Exec isa c s t s')
    (e' : Exec isa c u t u') (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) (pc : a.pc = p) (pc' : b.pc = p) :
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧ RindRelated s' x ∧ RindRelated u' y ∧
      x.pc = r ∧ y.pc = r ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨_, unique, go⟩ := h
  obtain ⟨l, d, x, path, rx, px, obs, log⟩ := go e rel sym pc
  obtain ⟨k, d', y, path', ry, py, obs', log'⟩ := go e' rel' sym' pc'
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨l, d, x, y, path, path', rx, ry, px, py, log, log'⟩

/-- Two successful runs from public-equivalent starts at `p` fetch the
same PCs and append the same data addresses on their way to `r`. -/
def LiftedConstant (im : Image) (c : Prog isa) (p r : Addr) (Pre : State → Prop)
    (Pub : State → State → Prop) : Prop :=
  ∀ {s u a b s' u' t t'}, Pre s → Pre u → Pub s u → Exec isa c s t s' → Exec isa c u t' u' →
    RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    a.pc = p → b.pc = p →
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧ RindRelated s' x ∧ RindRelated u' y ∧
      x.pc = r ∧ y.pc = r ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

def PreservesX30 (c : Prog isa) (Pre : State → Prop) : Prop :=
  ∀ {s t b}, Pre s → Exec isa c s t b → b.vg.gpr .x30 = s.vg.gpr .x30

/-- A model constant-time proof lifts to identical Sail PCs and data addresses. -/
theorem Lifted.constant {Pre : State → Prop} {Pub : State → State → Prop} (h : Lifted im c p r)
    (ct : ConstantTime isa Pre Pub c) : LiftedConstant im c p r Pre Pub := by
  intro s u a b s' u' t t' pre pre' pub e e' rel rel' sym sym' pc pc'
  obtain rfl := ct _ _ _ _ _ _ pre pre' pub e e'
  exact h.same e e' rel rel' sym sym' pc pc'

/-- As `Lifted`, through the RET fetched at the exit back to the caller's
link, using a checked model preservation theorem. -/
def Returned (im : Image) (c : Prog isa) (p : Addr) (Pre : State → Prop) : Prop :=
  ∃ D, UniqueTrace D ∧ ∀ {s a t b}, Pre s → Exec isa c s t b →
    RindRelated s a → s.vg.syms = im.symbols → a.pc = p →
    ∃ pcs data z, SailExec im a pcs z ∧ RindRelated b z ∧ z.pc = a.x 30 ∧ D t pcs data ∧
      z.trace = a.trace ++ data

theorem Lifted.returned {Pre : State → Prop} (h : Lifted im c p r) (preserve : PreservesX30 c Pre)
    (ret : im.fetch r = some (.ofNat 32 AArch64.retWord)) :
    Returned im c p Pre := by
  obtain ⟨D, hd, go⟩ := h
  refine ⟨Chain D (Fixed [r]), hd.chain (uniqueFixed _), ?_⟩
  intro s a t b pre e rel sym pc
  have link := preserve pre e
  obtain ⟨pcs, data, z, path, rb, pz, obs, log⟩ := go e rel sym pc
  have valid : isa.ret s b = some b := by simp [isa, AArch64.ret, link]
  obtain ⟨m, stepOk, rm, ef⟩ := rind_returns s b b z rb valid
  refine ⟨_, data, m, .seq path (.word (pz ▸ ret) stepOk), rm, ef.pc.trans (rel.gpr .x30).symm, ?_,
    by simpa [log] using ef.trace⟩
  rw [pz]
  simpa using (Chain.join (E := Fixed [r]) obs (u := []) (k := [r]) (y := []) ⟨rfl, rfl, rfl⟩)

/-- As `LiftedConstant`, through the final RET, using a checked model
preservation theorem on the two preconditioned runs. -/
def ReturnedConstant (im : Image) (c : Prog isa) (p : Addr) (Pre : State → Prop)
    (Pub : State → State → Prop) : Prop :=
  ∀ {s u a b s' u' t t'}, Pre s → Pre u → Pub s u → Exec isa c s t s' → Exec isa c u t' u' →
    RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    a.pc = p → b.pc = p →
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧ RindRelated s' x ∧ RindRelated u' y ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

theorem Returned.constant {Pre : State → Prop} {Pub : State → State → Prop}
    (h : Returned im c p Pre)
    (ct : ConstantTime isa Pre Pub c) : ReturnedConstant im c p Pre Pub := by
  intro s u a b s' u' t t' pre pre' pub e e' rel rel' sym sym' pc pc'
  obtain rfl := ct _ _ _ _ _ _ pre pre' pub e e'
  obtain ⟨_, unique, go⟩ := h
  obtain ⟨l, d, x, path, rx, px, obs, log⟩ := go pre e rel sym pc
  obtain ⟨k, d', y, path', ry, py, obs', log'⟩ := go pre' e' rel' sym' pc'
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨l, d, x, y, path, path', rx, ry, px, py, log, log'⟩


theorem Lifted.returnedConstant {Pre : State → Prop} {Pub : State → State → Prop}
    (h : Lifted im c p r) (preserve : PreservesX30 c Pre)
    (ct : ConstantTime isa Pre Pub c) (ret : im.fetch r = some (.ofNat 32 AArch64.retWord)) :
    ReturnedConstant im c p Pre Pub := by
  exact Returned.constant (h.returned preserve ret) ct

end ArmPilot.Routine
