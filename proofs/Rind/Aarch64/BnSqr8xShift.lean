module
public import Rind.Aarch64.BnSqr8xRow
public import Rind.Aarch64.BnSqr8xChunk
@[expose] public section

/-! Doubling the triangular product and adding the diagonal squares. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Shift (p : Args) (i : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (4*i+4) ∧
    u.vg.gpr .x2 = ptr (low p) (8*i) ∧ u.vg.gpr .x27 = bytes (4*(p.k/4-1-i))

theorem shift_head (v : Width p) :
    Flow .sqrOuterBreak .sqrShift (Diagonal p (p.k-8)) (Shift p 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, _, t, _, a⟩
  have acc := h.access
  have := v.small
  have := v.eight
  have dec : bytes p.k - 32#64 = bytes (4*(p.k/4-1)) := by
    conv => lhs; rw [show p.k = 4*(p.k/4-1+1) by omega]
    exact bytes_sub4 _
  apply ex_of_eq
  · sqr_run [sqrOuterBreak, off3, a, h.sp, v.al, t, h.width, dec]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [a,t,dec]

theorem shift_step (v : Width p) (hi : i < p.k/4-1) :
    Flow .sqrShift (atLoop .sqrShift .sqrRedHead (i+1) (p.k/4-1)) (Shift p i) (Shift p (i+1)) := by
  apply Flow.block (b := [.branch (decide (i+1 < p.k/4-1))])
  rintro u ⟨h, sv, x, t, n⟩
  have acc := h.access
  have := v.big
  have dec : bytes (4*(p.k/4-1-i)) - 32#64 = bytes (4*(p.k/4-1-(i+1))) := by
    rw [show p.k/4-1-i = p.k/4-1-(i+1)+1 by omega, bytes_sub4]
  apply ex_of_eq
  · sqr_run [sqrShift, x, t, n, dec]
  · rfl
  · refine ⟨nz4_exit (n := .x27) (by omega) (by omega) ?_, ?_⟩
    · four_out [n, dec]
    · sqr_out [x,t,n,dec]

theorem red_head (v : Width p) : Flow .sqrRedHead .sqrRed (Shift p (p.k/4-1)) (Red p 0 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, _, t, _⟩
  have acc := h.access
  have := v.small
  have := v.eight
  have m := sv.n.trans (ptr_zero p.m).symm
  apply ex_of_eq
  · sqr_run [sqrRedHead, t, h.fp, v.af, h.sp, v.al, h.width, m]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [t,m]

theorem square (v : Width p) : Flow .sqrInit .sqrRed (Init p) (Red p 0 0) := by
  have := v.small
  have loop := Flow.loop (fun i => atLoop .sqrShift .sqrRedHead i (p.k/4-1)) (Shift p)
    0 (p.k/4-1) (Nat.zero_le _) (by
      intro i _ hi
      rw [show atLoop .sqrShift .sqrRedHead i (p.k/4-1) = .sqrShift from ite_eq_left hi]
      exact shift_step v hi)
  simp only [atLoop, Nat.lt_irrefl, ↓reduceIte, ite_eq_left (by omega : 0 < p.k/4-1)] at loop
  exact (triangle v).trans ((shift_head v).trans (loop.trans (red_head v)))

end rind.aarch64.bn.sqr
