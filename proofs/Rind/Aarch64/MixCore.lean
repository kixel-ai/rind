module
public import Rind.Aarch64.MixStep
public import Rind.Aarch64.Taint
@[expose] public section

/-! Compare two independent invocations. Only the Jacobian input and the
affine x are shared, even the stack and pointer values may differ. Track
equal pairs in memory and equal registers and flags through every instruction.
The exact address trace depends only on pointers. -/

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

structure Known where
  regs : taint.Taint
  slots : List Loc
  deriving DecidableEq, Repr

def assigned (ls : List Loc) (l : Loc) (known : Bool) :=
  let rest := ls.filter (keep l)
  if known then l :: rest else rest

def step (c : Curve) (k : Known) : Op → Option Known
  | .calc d o => if d ∈ temps c then
      (taint.step [] (o.ins d) k.regs).map fun regs => { k with regs }
    else none
  | .load t u l =>
    if fits c l ∧ t ∈ temps c ∧ u ∈ temps c ∧ t ≠ u then
      let same := k.slots.contains l
      some { k with regs := (k.regs.set t same).set u same }
    else none
  | .store t u l =>
    if fits c l ∧ writable l then
      some { k with slots := assigned k.slots l (k.regs.pub t && k.regs.pub u) }
    else none

def cells (k : Space) (i n : Nat) := (List.range n).map fun j => Loc.mk k (i+j)

def initial (c : Curve) : Known :=
  ⟨⟨0, false⟩, cells .jac 0 (3*c.width) ++ cells .aff 0 c.width⟩

def result (c : Curve) := cells .out (2*c.width) c.width

def check (c : Curve) : Bool :=
  match (core c).foldlM (step c) (initial c) with
  | some k => (result c).all (k.slots.contains ·)
  | none => false

structure Agree (c : Curve) (a b : Args) (k : Known) (s t : S) : Prop where
  regs : taint.Agree [] k.regs (atSp s 0) (atSp t 0)
  mem : ∀ l ∈ k.slots, fits c l ∧ get s.vg.mem (address a l) = get t.vg.mem (address b l)

variable {c : Curve} {a b : Args} {s t : S} {k k' : Known}

theorem step_ok {o : Op} (h : step c k o = some k') (hs : Ready c a s) (ht : Ready c b t)
    (eq : Agree c a b k s t) :
    ∃ u v, One c a s o u ∧ One c b t o v ∧ Agree c a b k' u v := by
  cases o with
  | «calc» d op =>
    simp only [step] at h
    obtain ⟨hd, h⟩ := taint.ite_none h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u, hu, mu, eu⟩ := calc_step s a d op hd
    obtain ⟨v, hv, mv, ev⟩ := calc_step t b d op hd
    refine ⟨u, v, hu, hv, (taint.step_sound hr eq.regs eu ev).2, ?_⟩
    intro l hl
    rw [mu, mv]
    exact eq.mem l hl
  | load x y l =>
    simp only [step] at h
    obtain ⟨⟨hl, hx, hy, ne⟩, rfl⟩ := taint.ite_some h
    refine ⟨_, _, load hs x y l hl hx hy ne, load ht x y l hl hx hy ne, ?_, eq.mem⟩
    have e (h : k.slots.contains l = true) := (eq.mem l (by simpa using h)).2
    exact (eq.regs.write (sz := .x) x (b := k.slots.contains l)
      (v₁ := (get s.vg.mem (address a l)).1) (v₂ := (get t.vg.mem (address b l)).1)
      (fun hp => congrArg Prod.fst (e hp))).write (sz := .x) y fun hp => congrArg Prod.snd (e hp)
  | store x y l =>
    simp only [step] at h
    obtain ⟨⟨hl, hw⟩, rfl⟩ := taint.ite_some h
    refine ⟨_, _, store hs x y l hl hw, store ht x y l hl hw, eq.regs, ?_⟩
    intro q hq
    change q ∈ assigned k.slots l _ at hq
    unfold assigned at hq
    have other (hq : q ∈ k.slots.filter (keep l)) :
        fits c q ∧ get (storePair s x y (address a l)).vg.mem (address a q) =
          get (storePair t x y (address b l)).vg.mem (address b q) := by
      obtain ⟨hq, hk⟩ := List.mem_filter.mp hq
      obtain ⟨fit, same⟩ := eq.mem _ hq
      exact ⟨fit, (get_other _ _ _ _ (distinct hs.toBounds hl hw fit hk)).trans
        (same.trans (get_other _ _ _ _ (distinct ht.toBounds hl hw fit hk)).symm)⟩
    split at hq
    · rename_i pub
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨hx, hy⟩ := Bool.and_eq_true _ _ |>.mp pub
        refine ⟨hl, ?_⟩
        simp only [storePair, mem_setMem, get_put]
        exact Prod.ext (eq.regs.gpr hx) (eq.regs.gpr hy)
      · exact other hq
    · exact other hq

def trace (a : Args) (ops : List Op) := ops.flatMap fun o => (events a o).map Leak.addr

structure Run (c : Curve) (a : Args) (ops : List Op) (s u : S) : Prop where
  run : execBlock I (ops.map (Op.ins c)) s = some (u, trace a ops)
  frame : Frame s u [] (temps c)
  mem : Changed c a s.vg.mem u.vg.mem

theorem cons {o : Op} {ops : List Op} {u v : S} (h : One c a s o u) (r : Run c a ops u v) :
    Run c a (o :: ops) s v := by
  refine ⟨?_, h.frame.trans r.frame, fun x ho hs => (r.mem x ho hs).trans (h.mem x ho hs)⟩
  simp only [List.map_cons, execBlock, I, h.run, h.leak, r.run, Option.map_some, trace, List.flatMap_cons]

theorem run {ops : List Op} (h : ops.foldlM (step c) k = some k') (hs : Ready c a s)
    (ht : Ready c b t) (eq : Agree c a b k s t) :
    ∃ u v, Run c a ops s u ∧ Run c b ops t v ∧ Agree c a b k' u v := by
  induction ops generalizing k s t with
  | nil =>
    simp only [List.foldlM, pure, Option.some.injEq] at h
    subst k'
    exact ⟨s, t, ⟨rfl, .refl .., fun _ _ _ => rfl⟩, ⟨rfl, .refl .., fun _ _ _ => rfl⟩, eq⟩
  | cons o ops ih =>
    simp only [List.foldlM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    obtain ⟨u, v, hu, hv, eq⟩ := step_ok hm hs ht eq
    obtain ⟨p, q, hp, hq, eq⟩ := ih h (hs.frame hu.frame) (ht.frame hv.frame) eq
    exact ⟨p, q, cons hu hp, cons hv hq, eq⟩

set_option maxRecDepth 16384 in
theorem checked (c : Curve) : check c = true := by cases c <;> decide +kernel

end rind.aarch64.mix
