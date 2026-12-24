module
public import Rind.Aarch64.BnMontPlacement
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.BnMontPass

/-! A pair of terminating graph runs with equal leakage traverses the same
edges. Each block's decoder consumes a unique prefix, leaving equal suffixes
for the next edge. RET uses each run's own restored link register. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

private theorem sameExit {e : Exit} {s s' t t' d d' r r'}
    (a : e.next s = some (t,d)) (b : e.next s' = some (t',d'))
    (eq : t ++ r = t' ++ r') : d = d' ∧ r = r' := by
  cases e <;> simp only [Exit.next, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at a b
  case branch =>
    obtain ⟨_, _, rfl, rfl⟩ := a
    obtain ⟨_, _, rfl, rfl⟩ := b
    simp only [List.singleton_append, List.cons.injEq, Leak.branch.injEq] at eq
    rw [eq.1, eq.2]
    exact ⟨rfl,rfl⟩
  all_goals obtain ⟨rfl,rfl⟩ := a; obtain ⟨rfl,rfl⟩ := b; exact ⟨rfl,eq⟩

variable {im : Image} {p : Addr} {a b : Machine} {s s' : State}

theorem Loaded.same (h : Loaded im p) {l t t' v v'}
    (left : Run l s t v) (right : Run l s' t' v') (eq : t = t')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols)
    (pc : a.pc = location p s l) (pc' : b.pc = location p s' l) :
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧ RindRelated v x ∧ RindRelated v' y ∧
      x.pc = v.vg.gpr .x30 ∧ y.pc = v'.vg.gpr .x30 ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data ∧ x.x 18 = a.x 18 := by
  induction left generalizing s' t' v' a b with
  | stop =>
    cases right
    exact ⟨[], [], a, b, .nil _, .nil _, rel, rel', pc, pc', by simp, by simp, rfl⟩
  | @step l s u v t edge rest dst body next _ ih =>
    cases right with
    | step body' next' tail =>
      have ok := List.all_eq_true.mp all_checked l (mem_order l)
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
      have placed := h.words ok.1.2
      obtain ⟨_, unique, run⟩ := placed.run (supported ok.1.1)
      obtain ⟨_, _, path, rb, sb, pb, ⟨_, obs, log, keep⟩, _⟩ := run rel sym pc body
      obtain ⟨_, _, path', rb', sb', pb', ⟨_, obs', log', -⟩, _⟩ := run rel' sym' pc' body'
      rw [List.append_assoc, List.append_assoc] at eq
      obtain ⟨rfl, rfl, suffix⟩ := unique obs obs' eq
      obtain ⟨rfl, restEq⟩ := sameExit next next' suffix
      obtain ⟨_, jump, rc, cp, cl, kc⟩ := h.exitStep ok.2 rb pb next
      obtain ⟨_, jump', rc', cp', cl', -⟩ := h.exitStep ok.2 rb' pb' next'
      obtain ⟨_, _, _, _, end1, end2, rx, ry, px, py, lx, ly, kx⟩ :=
        ih tail restEq rc rc' sb sb' cp cp'
      exact ⟨_, _, _, _, .seq path (.seq jump end1), .seq path' (.seq jump' end2), rx, ry, px, py,
        by rw [lx, cl, log, List.append_assoc], by rw [ly, cl', log', List.append_assoc],
        kx.trans (kc.trans keep)⟩

open rind.aarch64.bn

/-- A pair of loaded machines at entries with equal public parts run to their
own links, fetching the same PCs and appending the same data addresses. The
first ends as the graph's proof says, still holding the platform's x18. -/
theorem contract {Pre : State → Prop} {Post : State → State → Prop}
    (correct : ∀ s, Pre s → ∃ t u, Run (some .start) s t u ∧ Post s u)
    (ct : GraphCT Pre Pub) (lr : ∀ s u, Post s u → u.vg.gpr .x30 = s.vg.gpr .x30)
    (loaded : Loaded im a.pc) (pc : b.pc = a.pc) (pre : Pre s) (pre' : Pre s') (pub : Pub s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    ∃ pcs data x y u, im.Runs a pcs x ∧ im.Runs b pcs y ∧ RindRelated u x ∧ Post s u ∧ x.x 18 = a.x 18 ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨_, _, run, post⟩ := correct s pre
  obtain ⟨_, _, run', post'⟩ := correct s' pre'
  have direct : Loaded im.direct a.pc := ⟨loaded.plain, loaded.address⟩
  obtain ⟨_, _, _, _, left, right, rx, _, px, py, tx, ty, kept⟩ :=
    direct.same run run' (ct _ _ _ _ _ _ pre pre' pub run run') rel rel' sym sym' rfl pc
  exact ⟨_, _, _, _, _, left.run, right.run, rx, post, kept,
    px.trans ((lr _ _ post).trans (rel.gpr .x30).symm),
    py.trans ((lr _ _ post').trans (rel'.gpr .x30).symm), tx, ty⟩

end ArmPilot.Routine.Mont
