module
public import Rind.Aarch64.BnSqr8xProducts
@[expose] public section

/-! The save area and scratch writes. Keep the trace independent of
separation and arithmetic by threading these as implications through each block. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr

variable {p : Args} {s u : S} {m : Mem} {i j : Nat}

/-- The inverse word saved at frame offset 112. -/
def inverse (p : Args) (s : S) := words s.vg.mem (low p) (2*p.k+14)

/-- Simplify loads interleaved with stores above the next reduction window. -/
theorem scratch_read (v : Width p) {m : Mem} {x : W} (hi : i < 2*p.k+16)
    (hj : j < 2*p.k) (ne : i ≠ j) :
    (m.write (ptr (low p) j) 8 x).read (ptr (low p) i) 8 = m.read (ptr (low p) i) 8 := by
  have := v.big
  exact other_slot _ _ _ (by omega) (by omega) ne

structure Layout (p : Args) : Prop where
  sep : (arr (low p) (2*p.k+16)).Disjoint p.dst
  sm : (arr (low p) (2*p.k+16)).Disjoint (arr p.m p.k)
  sx : (arr (low p) (2*p.k+16)).Disjoint (arr p.x p.k)
  si : (arr (low p) (2*p.k+16)).Disjoint (arr p.inv 1)
  zm : p.dst.Disjoint (arr p.m p.k)

/-- The part of the prologue's frame needed to return to the caller. -/
structure Protected (p : Args) (s : S) (m : Mem) : Prop where
  saved : ∀ i < 12, words m (low p) (2*p.k+i) = savedWord p s i
  outside : ∀ x, ¬(stack p).Contains x 1 → ¬p.dst.Contains x 1 → m x = s.vg.mem x

theorem Protected.write (h : Protected p s m) (l : Layout p) (hi : i < p.k) (x : W) :
    Protected p s (m.write (ptr p.z i) 8 x) :=
  ⟨fun j hj => (other_array (fun a ha hb => l.sep a hb ha) (by omega : 2*p.k+j < 2*p.k+16)
    hi x).trans (h.saved j hj), fun y hy hz => (write_out (slot p.z hi) hz).trans (h.outside y hy hz)⟩

theorem Protected.store {x : W} (v : Width p) (hi : i < 2*p.k ∨ i = 2*p.k+14)
    (h : Protected p s m) : Protected p s (m.write (ptr (low p) i) 8 x) := by
  have := v.big
  exact ⟨fun j hj => (other_slot _ _ _ (by omega) (by omega) (by omega)).trans (h.saved j hj),
    fun y hy hz => (write_out (r := stack p) (by rw [stack_eq]; exact slot _ (by omega)) hy).trans
      (h.outside y hy hz)⟩

theorem Protected.readN (h : Protected p s m) (l : Layout p) (hi : i < p.k) :
    m.read (ptr p.m i) 8 = p.n s i := by
  apply rind.asm.read_in (slot p.m hi)
  intro x hx
  exact h.outside x (by rw [stack_eq]; exact fun a => l.sm x a hx) (fun a => l.zm x a hx)

theorem Protected.advance {n : Mem} (h : Protected p s m) (w : Writes p i j m n)
    (hj : j ≤ 2*p.k) : Protected p s n := by
  refine ⟨fun r hr => (w.slot _ (by omega) (by omega)).trans (h.saved r hr),
    fun x hx hz => (w.outside x ?_).trans (h.outside x hx hz)⟩
  rw [stack_eq] at hx
  simp only [arr, Region.Contains] at hx ⊢
  omega

theorem Layout.scratch (l : Layout p) : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k) := by
  intro x hx
  apply l.sm x
  simp only [arr, Region.Contains] at hx ⊢
  omega

/-- A control-flow proof that also propagates a conditional data invariant. -/
def Carries {α : Type} (A B : α → S → Prop) (u w : S) :=
  ∀ d, A d u → B d w

variable {a b c : Label} {P Q R : S → Prop} {α : Type} {A B C : α → S → Prop}

theorem chain (h : Effect a b P Q (Carries A B)) (g : Effect b c Q R (Carries B C)) :
    Effect a c P R (Carries A C) := by
  obtain ⟨t, h⟩ := h
  obtain ⟨ts, g⟩ := g
  refine ⟨t ++ ts, fun s hs => ?_⟩
  obtain ⟨u, hu, q, f⟩ := h s hs
  obtain ⟨w, hw, r, g⟩ := g u q
  exact ⟨w, hu.trans hw, r, fun d hd => g d (f d hd)⟩

theorem passes (L : Nat → Label) (P : Nat → S → Prop) (D : Nat → α → S → Prop)
    (stop : Nat) (step : ∀ i, i < stop → Effect (L i) (L (i+1)) (P i) (P (i+1)) (Carries (D i) (D (i+1)))) :
    Effect (L 0) (L stop) (P 0) (P stop) (Carries (D 0) (D stop)) := by
  induction stop with
  | zero => exact ⟨[], fun s h => ⟨s, fun run => run, h, fun _ h => h⟩⟩
  | succ i ih => exact chain (ih fun j hj => step j (by omega)) (step i (by omega))

theorem blocks {l : Label} (P : Nat → S → Prop) (D : Nat → α → S → Prop)
    (stop : Nat) (hm : stop%8 = 0)
    (step : ∀ r, r+8 ≤ stop → r%8 = 0 →
      Effect l l (P r) (P (r+8)) (Carries (D r) (D (r+8)))) :
    Effect l l (P 0) (P stop) (Carries (D 0) (D stop)) := by
  have h := passes (fun _ => l) (fun i => P (8*i)) (fun i => D (8*i)) (stop/8) (by
    intro i hi
    rw [show 8*(i+1) = 8*i+8 by omega]
    exact step _ (by omega) (by omega))
  rwa [show 8*(stop/8) = stop by omega, Nat.mul_zero] at h

/-- Original caller and separation assumptions for the square. -/
structure Origin (p : Args) where
  s : S
  layout : Layout p

namespace Origin
variable (d : Origin p)

def LoadedInverse (u : S) := u.vg.v = d.s.vg.v ∧ others u.vg = others d.s.vg ∧
  Protected p d.s u.vg.mem ∧ u.vg.gpr .x4 = p.w d.s ∧ u.vg.gpr .x6 = words u.vg.mem p.x 0

def Stored (u : S) := u.vg.v = d.s.vg.v ∧ others u.vg = others d.s.vg ∧
  Protected p d.s u.vg.mem ∧ inverse p u = p.w d.s

def First (r : Nat) (u : S) := d.Stored u ∧ u.vg.gpr .x6 = words u.vg.mem p.x r

include d in
theorem readX {x : W} (hi : i < p.k) (hj : j < 2*p.k+16) :
    (m.write (ptr (low p) j) 8 x).read (ptr p.x i) 8 = m.read (ptr p.x i) 8 :=
  other_array d.layout.sx hi hj x

end Origin
end rind.aarch64.bn.sqr
