module
public import Rind.Aarch64.BnSqr8xShift
@[expose] public section

/-! Reduction after the first eight modulus limbs. X0 points just past the quotient stream. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

def Post (p : Args) (r : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x0 = ptr (low p) (r+8) ∧
    u.vg.gpr .x1 = ptr p.m 8 ∧ u.vg.gpr .x2 = ptr (low p) (r+8) ∧ u.vg.gpr .x3 = ptr p.m p.k

structure Added (p : Args) (r : Nat) (s u : S) : Prop where
  regs : Keeps s u
  mem : u.vg.mem = s.vg.mem
  mul : factor u.vg = factor s.vg
  sum : window u.vg = acc8 s.vg + limbsAt s (low p) (r+8) 8

theorem test_post (v : Width p) (hr : r+8 ≤ p.k) :
    Effect .sqrTestPost (if 8 = p.k then .sqrPost else .sqrTailHead) (Red p r 8) (Post p r) (Added p r) := by
  apply Effect.block (b := [.branch (decide (8 = p.k))])
  rintro u ⟨h, sv, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTestPost, x, t, e]
  · rfl
  · refine ⟨test_zero (n := .x27) v.big v.small ?_, ?_, ⟨⟨rfl,rfl,rfl⟩, rfl, rfl, ?_⟩⟩
    · four_out [x,e]; exact ptr_diff _ v.small
    · sqr_out [x,t,e]
    · rw [limbsAt_oct]
      four_out [window, acc8, words]
      exact oct_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false

/-- The preloaded low words of scratch and the modulus, and the first quotient. -/
structure RedInput (p : Args) (r : Nat) (s : S) : Prop where
  acc : acc8 s.vg = limbsAt s (low p) r 8
  fac : factor s.vg = limbsAt s p.m 0 8
  lowN : s.vg.gpr .x6 = words s.vg.mem p.m 0
  inv : (val (words s.vg.mem p.m) p.k * (s.vg.gpr .x4).toNat + 1) % 2^64 = 0
  q : s.vg.gpr .x28 = s.vg.gpr .x4 * s.vg.gpr .x19

theorem RedInput.cancel {s : S} (h : RedInput p r s) (hr : r+8 ≤ p.k) (step : Cancelled p r s 8 u) :
    2^512 * acc8 u.vg = limbsAt s (low p) r 8 + limbsAt s p.m 0 8 * limbsAt u (low p) r 8 := by
  rw [← h.acc, ← h.fac]
  exact step.eq (by rw [h.lowN]; exact low_inv _ _ _ (by omega) h.inv) h.q

/-- For a single chunk, the carry flag is part of the subtraction input. -/
theorem short_row (v : Width p) (hk : 8 = p.k) :
    Effect .sqrRed .sqrPost (Red p 0 0) (Post p 0) (fun s w =>
      Keeps s w ∧ Writes p 0 8 s.vg.mem w.vg.mem ∧ factor w.vg = factor s.vg ∧
      (RedInput p 0 s → 2^512 * window w.vg =
        limbsAt s (low p) 0 16 + limbsAt s p.m 0 8 * limbsAt w (low p) 0 8)) := by
  have post := test_post (r := 0) v v.small
  rw [ite_eq_left hk] at post
  obtain ⟨t, run⟩ := post
  refine ⟨traces (redTrace p 0) 0 8 ++ t, fun s hs => ?_⟩
  obtain ⟨u, hu, cancel⟩ := red_chunk v v.small hs
  obtain ⟨w, hw, ctrl, add⟩ := run u cancel.ctrl
  refine ⟨w, hu.trans hw, ctrl, cancel.regs.trans add.regs, by rw [add.mem]; exact cancel.writes,
    add.mul.trans cancel.n, fun input => ?_⟩
  have highEq : limbsAt u (low p) 8 8 = limbsAt s (low p) 8 8 :=
    val_congr fun _ _ => cancel.writes.slot _ (by omega) (by omega)
  have quot : limbsAt w (low p) 0 8 = limbsAt u (low p) 0 8 := by unfold limbsAt; rw [add.mem]
  rw [add.sum, Nat.zero_add, highEq, Nat.mul_add, input.cancel v.small cancel, quot,
    limbsAt_add s (low p) 0 8 8, Nat.zero_add]
  ring

abbrev Tail (p : Args) := Stream p (low p) p.m

theorem tail_head (hk : 16 ≤ p.k) (hr : r+8 ≤ p.k) :
    Effect .sqrTailHead .sqrTail (Post p r) (Tail p r 8 0)
      (fun u w => ∀ s, Added p r s u → Loaded p (low p) p.m r 8 (acc8 s.vg) s w) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, a, x, t, e⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTailHead, x, t, back]
  · rfl
  · refine ⟨rfl, ?_, fun s added =>
      ⟨added.regs.trans ⟨rfl,rfl,rfl⟩, added.mem, ?_, ?_, added.sum⟩⟩
    · sqr_out [x,t,e,a]
    · four_out [words, added.mem]
    · rw [limbsAt_oct]
      four_out [factor, words, added.mem]

def Tested (p : Args) (r c : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x0 = ptr (low p) (r+8) ∧
    u.vg.gpr .x1 = ptr p.m (c+8) ∧ u.vg.gpr .x2 = ptr (low p) (r+c+8) ∧
    u.vg.gpr .x3 = ptr p.m p.k ∧ u.vg.gpr .x16 = ptr p.m 0 ∧
    factor u.vg = limbsAt u (low p) (r+c+8) 8

theorem test_tail (v : Width p) (hr : r+8 ≤ p.k) (hc : c+8 ≤ p.k) :
    Effect .sqrTestTail (if c+8 = p.k then .sqrTailBreak else .sqrTailNext) (Tail p r c 8) (Tested p r c)
      Checked := by
  apply Effect.block (b := [.branch (decide (c+8 = p.k))])
  rintro u ⟨h, sv, a, x, t, e, _⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTestTail, x, t, e, h.width, ptr_rewind0]
  · rfl
  · refine ⟨test_zero (n := .x27) v.big hc ?_, ?_, ⟨⟨rfl,rfl,rfl⟩, rfl, rfl⟩⟩
    · four_out [x,e]; exact ptr_diff _ hc
    · simp only [Tested, limbsAt_oct, words, factor]
      sqr_out [x,t,e,a]

theorem tail_next (hr : r+8 ≤ p.k) (hc : c+16 ≤ p.k) :
    Effect .sqrTailNext .sqrTail (Tested p r c) (Tail p r (c+8) 0)
      (fun u => Loaded p (low p) p.m r (c+8) (acc8 u.vg) u) := by
  apply Effect.block (b := [])
  rintro u ⟨h, sv, a, x, t, e, _, chunk⟩
  have acc := h.access
  apply ex_of_eq
  · sqr_run [sqrTailNext, x, a, back]
  · rfl
  · refine ⟨rfl, ?_, ⟨⟨rfl,rfl,rfl⟩, rfl, ?_, ?_, ?_⟩⟩
    · sqr_out [x,t,e,a]
    · four_out [words]
    · rw [limbsAt_oct]
      four_out [factor, words]
    · rw [← Nat.add_assoc, ← chunk]
      four_out [window, acc8, factor]
      exact oct_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false

/-- A full modulus times the quotient at r, before the final high chunk
and X30 are added. The cancelled low words now contain the quotient. -/
structure Reduced (p : Args) (r : Nat) (s w : S) : Prop where
  regs : Keeps s w
  writes : Writes p r (r+p.k) s.vg.mem w.vg.mem
  eq : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k) →
    RedInput p r s →
    2^512 * limbsAt w (low p) (r+8) (p.k-8) + 2^(64*p.k) * acc8 w.vg =
      limbsAt s (low p) r p.k +
        limbsAt s p.m 0 p.k * limbsAt w (low p) r 8

theorem reduce_products {s w : S} (hr : r+8 ≤ p.k) (cancel : Cancelled p r s 8 u)
    (row : Row p (low p) p.m r 8 p.k (acc8 u.vg) u w) : Reduced p r s w := by
  refine ⟨cancel.regs.trans row.regs, cancel.writes.trans row.writes (by omega) (by omega),
    fun dis input => ?_⟩
  have lo := input.cancel hr cancel
  have hi := row.eq (.inl ⟨rfl, by decide⟩) dis
  have quot : limbsAt w (low p) r 8 = limbsAt u (low p) r 8 :=
    val_congr fun _ _ => row.writes.slot _ (by omega) (by omega)
  have scratch : limbsAt u (low p) (r+8) (p.k-8) = limbsAt s (low p) (r+8) (p.k-8) :=
    val_congr fun _ _ => cancel.writes.slot _ (by omega) (by omega)
  have modulus : limbsAt u p.m 8 (p.k-8) = limbsAt s p.m 8 (p.k-8) :=
    val_congr fun _ _ => cancel.writes.read dis (by omega)
  have split := limbsAt_add s p.m 0 8 (p.k-8)
  have pow := pow_word 8 (p.k-8)
  rw [show 8+(p.k-8) = p.k by omega, Nat.zero_add] at split
  rw [show 8+(p.k-8) = p.k by omega] at pow
  have old := limbsAt_add s (low p) r 8 (p.k-8)
  rw [show 8+(p.k-8) = p.k by omega] at old
  rw [scratch, modulus] at hi
  rw [old, quot, split, pow, Nat.mul_assoc, ← Nat.mul_add, hi, Nat.mul_add, Nat.mul_add, lo]
  ring

theorem tail_row (v : Width p) (hk : 16 ≤ p.k) (hr : r+8 ≤ p.k) :
    Effect .sqrRed .sqrTailBreak (Red p r 0) (Tested p r (p.k-8)) (Reduced p r) := by
  have start := test_post v hr
  rw [ite_eq_right (by omega)] at start
  obtain ⟨t, add⟩ := start
  obtain ⟨t', head⟩ := tail_head hk hr
  obtain ⟨ts, run⟩ := products (Q := Tested p r) (i := 8) (l := .sqrTail)
    (test := .sqrTestTail) (exit := .sqrTailBreak) (next := .sqrTailNext) (a := low p) (b := p.m) (r := r)
    v hk (by decide) hr rfl (.inr rfl) (fun _ _ hc => test_tail v hr hc) (fun _ _ hc => tail_next hr hc)
  refine ⟨traces (redTrace p r) 0 8 ++ (t ++ (t' ++ ts)), fun s hs => ?_⟩
  obtain ⟨u, hu, cancel⟩ := red_chunk v hr hs
  obtain ⟨x, hx, post, added⟩ := add u cancel.ctrl
  obtain ⟨y, hy, stream, loaded⟩ := head x post
  obtain ⟨w, hw, ctrl, row⟩ := run y stream
  exact ⟨w, hu.trans (hx.trans (hy.trans hw)), ctrl,
    reduce_products hr cancel (row u _ (loaded u added) (oct_lt ..))⟩

theorem zf_setMem (g : VG.AArch64.State) (m : Mem) : (setMem g m).zf = g.zf := rfl

theorem tail_break (v : Width p) (hr : r+8 ≤ p.k) :
    Flow .sqrTailBreak (if r+8 = p.k then .sqrSubHead else .sqrRed)
      (Tested p r (p.k-8)) (Red p (r+8) 0) := by
  apply Flow.block (b := [.branch (!decide (r+8 = p.k))])
  rintro u ⟨h, sv, a, _, t, _, m, _⟩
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
    exact (tail_row v hk (by omega)).flow.trans last
  have last := tail_break (r := p.k-8) v (by omega)
  rw [ite_eq_left (by omega), show p.k-8+8 = p.k by omega] at last
  exact rows.trans ((tail_row v hk (by omega)).flow.trans last)

end rind.aarch64.bn.sqr
