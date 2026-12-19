module
public import Rind.Aarch64.BnSqr8xShift
@[expose] public section

/-! Reduction after the first eight modulus limbs. X0 points just past the quotient stream. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Post (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x0 = ptr (low p) (r+8) ∧
    u.vg.gpr .x1 = ptr p.m 8 ∧ u.vg.gpr .x2 = ptr (low p) (r+8) ∧ u.vg.gpr .x3 = ptr p.m p.k

theorem test_post (v : Width p) (hr : r+8 ≤ p.k) :
    Flow .sqrTestPost (if 8 = p.k then .sqrPost else .sqrTailHead) (Red p r 8) (Post p r) := by
  apply Flow.block (b := [.branch (decide (8 = p.k))])
  rintro u ⟨h, sv, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTestPost, x, t, e]
  · rfl
  · refine ⟨test_zero (n := .x27) v.big v.small ?_, ?_⟩
    · four_out [x,e]; exact ptr_diff _ v.small
    · sqr_out [x,t,e]

abbrev Tail (p : Args) := Stream p (low p) p.m

theorem tail_head (hk : 16 ≤ p.k) (hr : r+8 ≤ p.k) :
    Flow .sqrTailHead .sqrTail (Post p r) (Tail p r 8 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, a, x, t, e⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTailHead, x, t, back]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,e,a]

def Tested (p : Args) (r c : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x0 = ptr (low p) (r+8) ∧
    u.vg.gpr .x1 = ptr p.m (c+8) ∧ u.vg.gpr .x2 = ptr (low p) (r+c+8) ∧
    u.vg.gpr .x3 = ptr p.m p.k ∧ u.vg.gpr .x16 = ptr p.m 0

theorem test_tail (v : Width p) (hr : r+8 ≤ p.k) (hc : c+8 ≤ p.k) :
    Flow .sqrTestTail (if c+8 = p.k then .sqrTailBreak else .sqrTailNext) (Tail p r c 8) (Tested p r c) := by
  apply Flow.block (b := [.branch (decide (c+8 = p.k))])
  rintro u ⟨h, sv, a, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTestTail, x, t, e, h.width, ptr_rewind0]
  · rfl
  · refine ⟨test_zero (n := .x27) v.big hc ?_, ?_⟩
    · four_out [x,e]; exact ptr_diff _ hc
    · sqr_out [x,t,e,a]

theorem tail_next (hr : r+8 ≤ p.k) (hc : c+16 ≤ p.k) :
    Flow .sqrTailNext .sqrTail (Tested p r c) (Tail p r (c+8) 0) := by
  apply Flow.block (b := [])
  rintro u ⟨h, sv, a, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTailNext, x, a, back]
  · rfl
  · refine ⟨rfl, ?_⟩
    sqr_out [x,t,e,a]

theorem tail_row (v : Width p) (hk : 16 ≤ p.k) (hr : r+8 ≤ p.k) :
    Flow .sqrRed .sqrTailBreak (Red p r 0) (Tested p r (p.k-8)) := by
  have := v.eight
  have start := test_post v hr
  rw [ite_eq_right (by omega)] at start
  have chunks : Flow .sqrTail .sqrTail (Tail p r 8 0) (Tail p r (p.k-8) 0) := by
    apply Flow.stride (fun c => Tail p r c 0) (by omega) (by omega)
    intro c _ hc _
    have test := test_tail (c := c) v hr (by omega)
    rw [ite_eq_right (by omega)] at test
    exact (stream (l := .sqrTail) v rfl (.inr rfl) hr (by omega)).trans
      (test.trans (tail_next hr (by omega)))
  have test := test_tail (c := p.k-8) v hr (by omega)
  rw [ite_eq_left (by omega)] at test
  exact (red v hr).trans (start.trans ((tail_head hk hr).trans (chunks.trans
    ((stream (l := .sqrTail) v rfl (.inr rfl) hr (by omega)).trans test))))

theorem zf_setMem (g : VG.AArch64.State) (m : Mem) : (setMem g m).zf = g.zf := rfl

theorem tail_break (v : Width p) (hr : r+8 ≤ p.k) :
    Flow .sqrTailBreak (if r+8 = p.k then .sqrSubHead else .sqrRed)
      (Tested p r (p.k-8)) (Red p (r+8) 0) := by
  apply Flow.block (b := [.branch (!decide (r+8 = p.k))])
  rintro u ⟨h, sv, a, _, t, _, m⟩
  have acc := h.access
  have := v.big
  rw [show r+(p.k-8)+8 = r+p.k by omega] at t
  have cmp := ptr_eq (low p) (by omega : r+(p.k+8) < 2^59) (by omega : 2*p.k < 2^59)
  rw [show decide (r+(p.k+8) = 2*p.k) = decide (r+8 = p.k) by apply decide_eq_decide.mpr; omega] at cmp
  apply ex_of_eq
  · sqr_run [sqrTailBreak, a, t, m, h.fp, v.af]
  · rfl
  · refine ⟨?_, ?_⟩
    · simp only [piece, Exit.next, CondCode.holds, zf_write, zf_setMem, zf_flagsAdd, cmp,
        Option.map_some, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
    · sqr_out [a,t,m]

theorem reduction (v : Width p) (hk : 16 ≤ p.k) :
    Flow .sqrRed .sqrSubHead (Red p 0 0) (Red p p.k 0) := by
  have := v.eight
  have rows : Flow .sqrRed .sqrRed (Red p 0 0) (Red p (p.k-8) 0) := by
    apply Flow.stride (fun r => Red p r 0) (by omega) (by omega)
    intro r _ hr _
    have last := tail_break (r := r) v (by omega)
    rw [ite_eq_right (by omega)] at last
    exact (tail_row v hk (by omega)).trans last
  have last := tail_break (r := p.k-8) v (by omega)
  rw [ite_eq_left (by omega), show p.k-8+8 = p.k by omega] at last
  exact rows.trans ((tail_row v hk (by omega)).trans last)

end rind.aarch64.bn.sqr
