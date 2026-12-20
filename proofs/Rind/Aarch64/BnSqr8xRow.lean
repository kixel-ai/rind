module
public import Rind.Aarch64.BnSqr8xStep
@[expose] public section

/-! The triangular product visits one eight-limb row at a time. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Outer (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+8) ∧
    u.vg.gpr .x2 = ptr (low p) (2*r) ∧ u.vg.gpr .x3 = ptr p.x p.k

def Init (p : Args) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x 0

theorem init (v : Width p) : Flow .sqrInit .sqrOuter (Init p) (Outer p 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, x⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrInit, h.fp, h.sp, h.width, x, v.af]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x]

def Diagonal (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+8) ∧
    u.vg.gpr .x2 = ptr (low p) (2*r+8) ∧ u.vg.gpr .x3 = ptr p.x p.k ∧
    u.vg.gpr .x14 = ptr p.x 0

theorem diagonal (v : Width p) (hr : r+8 ≤ p.k) :
    Flow .sqrOuter (if r+8 = p.k then .sqrOuterBreak else .sqrMulHead) (Outer p r) (Diagonal p r) := by
  apply Flow.block (b := [.branch (decide (r+8 = p.k))])
  rintro u ⟨h, sv, x, t, e⟩
  have acc := h.access
  have big := v.big
  apply ex_of_eq
  · sqr_run [sqrOuter, x, t, e, h.width]
  · rfl
  · refine ⟨?_, ?_⟩
    · refine test_zero (n := .x27) big hr ?_
      four_out [e,x]; exact ptr_diff _ hr
    · sqr_out [x,t,e,ptr_rewind0]

abbrev Mul (p : Args) := Stream p p.x p.x

theorem mul_head (hr : r+16 ≤ p.k) :
    Flow .sqrMulHead .sqrMul (Diagonal p r) (Mul p r (r+8) 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrMulHead, x, t]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,e]

theorem mul_test (v : Width p) (hc : c+8 ≤ p.k) :
    Flow .sqrTestBreak (if c+8 = p.k then .sqrBreak else .sqrMulNext)
      (Mul p r c 8) (Mul p r c 8) := by
  apply Flow.block (b := [.branch (decide (c+8 = p.k))])
  rintro u ⟨h, sv, a, x, t, e, n⟩
  have big := v.big
  apply ex_of_eq
  · sqr_run [sqrTestBreak, x, e]
  · rfl
  · refine ⟨?_, ⟨⟨h.access,h.fp,h.sp,h.width⟩, sv, a, x, t, e, n⟩⟩
    simp only [piece, Exit.next, CondCode.holds, zf_flagsAdd, Option.map_some,
      ptr_eq p.x (by omega : c+8 < 2^59) (by omega : p.k < 2^59), decide_eq_true_eq]

theorem back (a : Addr) (r : Nat) : ptr a (r+8) - 64#64 = ptr a r := by
  rw [← ptr64, BitVec.add_sub_cancel]

theorem mul_next (hr : r+8 < p.k) (hc : c+16 ≤ p.k) :
    Flow .sqrMulNext .sqrMul (Mul p r c 8) (Mul p r (c+8) 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, a, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrMulNext, x, t, a, back]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,a,e]

theorem mul_row (v : Width p) (hr : r+16 ≤ p.k) (hm : r%8 = 0) :
    Flow .sqrMulHead .sqrBreak (Diagonal p r) (Mul p r (p.k-8) 8) := by
  have := v.eight
  have chunks : Flow .sqrMul .sqrMul (Mul p r (r+8) 0) (Mul p r (p.k-8) 0) := by
    apply Flow.stride (fun c => Mul p r c 0) (by omega) (by omega)
    intro c _ hc _
    have test := mul_test (r := r) (c := c) v (by omega)
    rw [ite_eq_right (by omega)] at test
    exact (stream (l := .sqrMul) v rfl (.inl ⟨rfl, by omega⟩) (by omega) (by omega)).trans
      (test.trans (mul_next (by omega) (by omega)))
  have test := mul_test (r := r) (c := p.k-8) v (by omega)
  rw [ite_eq_left (by omega)] at test
  exact (mul_head hr).trans (chunks.trans
    ((stream (l := .sqrMul) v rfl (.inl ⟨rfl, by omega⟩) (by omega) (by omega)).trans test))

def Reload (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.x (r+16) ∧
    u.vg.gpr .x2 = ptr (low p) (r+p.k) ∧ u.vg.gpr .x3 = ptr p.x p.k ∧
    u.vg.gpr .x15 = ptr (low p) (2*r+16)

theorem row_end (v : Width p) (hr : r+16 ≤ p.k) :
    Flow .sqrBreak (if r+16 = p.k then .sqrOuter else .sqrOuterNext)
      (Mul p r (p.k-8) 8) (Reload p r) := by
  apply Flow.block (b := [.branch (decide (r+16 = p.k))])
  rintro u ⟨h, sv, a, _, t, e, _⟩
  have acc := h.access
  rw [show r+(p.k-8)+8 = r+p.k by omega] at t
  have diff := ptr_diff p.x hr
  have sub : ptr (low p) (r+p.k) - bytes (p.k-(r+16)) = ptr (low p) (2*r+16) := by
    rw [ptr_sub _ (by omega), show r+p.k-(p.k-(r+16)) = 2*r+16 by omega]
  apply ex_of_eq
  · sqr_run [sqrBreak, a, e, t, diff, sub]
  · rfl
  · refine ⟨test_zero (n := .x14) v.big hr ?_, ?_⟩
    · four_out [a, e, diff]
    · sqr_out [a,e,t,diff,sub]

theorem reload (v : Width p) (hr : r+16 ≤ p.k) :
    Flow .sqrOuterNext .sqrOuter (Reload p r) (Outer p (r+8)) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, x, t, e, a⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrOuterNext, t, a]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,e,a]

theorem triangle (v : Width p) :
    Flow .sqrInit .sqrOuterBreak (Init p) (Diagonal p (p.k-8)) := by
  have := v.small
  have := v.eight
  have rows : Flow .sqrOuter .sqrOuter (Outer p 0) (Outer p (p.k-8)) := by
    apply Flow.stride (Outer p) (by omega) (by omega)
    intro r _ hr hm
    have diag := diagonal (r := r) v (by omega)
    rw [ite_eq_right (by omega)] at diag
    have finish := row_end (r := r) v (by omega)
    apply diag.trans
    apply (mul_row v (by omega) hm).trans
    by_cases last : r+16 = p.k
    · rw [ite_eq_left last] at finish
      obtain ⟨tr, f⟩ := finish
      refine ⟨tr, fun u hu => ?_⟩
      obtain ⟨w, hw, h, sv, x, t, e, _⟩ := f u hu
      exact ⟨w, hw, h, sv, x, t.trans (by congr 1; omega), e⟩
    · rw [ite_eq_right last] at finish
      exact finish.trans (reload v (by omega))
  have diag := diagonal (r := p.k-8) v (by omega)
  rw [ite_eq_left (by omega)] at diag
  exact (init v).trans (rows.trans diag)

end rind.aarch64.bn.sqr
