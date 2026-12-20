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

/-- CMP X30, #1 restores the bit that the previous row saved with ADC. -/
private theorem cmp_top (x : W) (h : x.toNat ≤ 1) :
    (carry x (~~~1#64) true).toNat = x.toNat := by
  unfold carry
  rw [show (~~~1#64).toNat = 2^64-2 from rfl, Bool.toNat_true]
  by_cases e : x.toNat = 0
  · rw [decide_eq_false (by omega), Bool.toNat_false, e]
  · rw [decide_eq_true (by omega), Bool.toNat_true]; omega

/-- The high scratch block absorbs the product carry and the incoming bit.
The same reload supplies the low operands for subtraction on the final pass. -/
structure Carried (p : Args) (r : Nat) (u w : S) : Prop where
  vec : w.vg.v = u.vg.v
  oth : others w.vg = others u.vg
  writes : Writes p (r+p.k) (r+p.k+8) u.vg.mem w.vg.mem
  saved : w.vg.gpr .x4 = inverse p w
  next : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k) → Preload p (r+8) w
  bit : (w.vg.gpr .x30).toNat ≤ 1
  sum : (u.vg.gpr .x30).toNat ≤ 1 →
    limbsAt w (low p) (r+p.k) 8 + 2^512 * (w.vg.gpr .x30).toNat =
      acc8 u.vg + limbsAt u (low p) (r+p.k) 8 + (u.vg.gpr .x30).toNat

theorem tail_break (v : Width p) (hk : 16 ≤ p.k) (hr : r+8 ≤ p.k) :
    Effect .sqrTailBreak (if r+8 = p.k then .sqrSubHead else .sqrRed)
      (Tested p r (p.k-8)) (Red p (r+8) 0) (Carried p r) := by
  apply Effect.block (b := [.branch (!decide (r+8 = p.k))])
  rintro u ⟨h, sv, a, _, t, _, m, high⟩
  have acc := h.access
  have := v.big
  rw [show r+(p.k-8)+8 = r+p.k by omega] at t high
  have cmp := ptr_eq (low p) (by omega : r+(p.k+8) < 2^59) (by omega : 2*p.k < 2^59)
  rw [show decide (r+(p.k+8) = 2*p.k) = decide (r+8 = p.k) by apply decide_eq_decide.mpr; omega] at cmp
  apply ex_of_eq
  · sqr_run [sqrTailBreak, a, t, m, h.fp, v.af]
  · rfl
  · refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [piece, Exit.next, CondCode.holds, zf_write, zf_setMem, zf_flagsAdd, cmp,
        Option.map_some, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
    · sqr_out [a,t,m]
    · four_out [t]
      exact (store_oct v (by omega) _ _ _ _ _ _ _ _ _).1
    · four_out [t,inverse,words]
      simp (disch := omega) only [scratch_read v]
    · intro sep
      refine ⟨?_, ?_, ?_, rfl⟩
      all_goals
        four_out [a,t,m,limbsAt_oct,words,acc8,factor]
        simp (disch := omega) only [scratch_read v, modulus_read v sep]
    · four_out [t]
      exact bit_le _
    · intro small
      rw [← high, limbsAt]
      four_out [t,acc8,factor]
      refine Eq.trans (congrArg (fun n : Nat => n + 2^512 * _)
        (store_oct (i := r+p.k) v (by omega) _ _ _ _ _ _ _ _ _).2) ?_
      have bitEq (c : Bool) : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := bit_nat c
      rw [bitEq, ← cmp_top _ small]
      exact oct_add ..

/-- The k-word window and its extra bit, in units of the first unconsumed word. -/
def remaining (p : Args) (r : Nat) (s : S) :=
  limbsAt s (low p) r p.k + 2^(64*p.k) * (s.vg.gpr .x30).toNat

/-- A complete reduction pass advances the window by eight words. -/
theorem Reduced.advance {s w : S} (hr : r+8 ≤ p.k) (row : Reduced p r s u)
    (last : Carried p r u w) (sep : (arr (low p) (2*p.k)).Disjoint (arr p.m p.k))
    (input : RedInput p r s) (small : (s.vg.gpr .x30).toNat ≤ 1) :
    2^512 * remaining p (r+8) w = remaining p r s +
      2^(64*p.k) * limbsAt s (low p) (r+p.k) 8 + limbsAt s p.m 0 p.k * limbsAt w (low p) r 8 := by
  have sum := last.sum (by rw [row.regs.top]; exact small)
  have fresh : limbsAt u (low p) (r+p.k) 8 = limbsAt s (low p) (r+p.k) 8 :=
    val_congr fun _ _ => row.writes.slot _ (by omega) (by omega)
  have mid : limbsAt w (low p) (r+8) (p.k-8) = limbsAt u (low p) (r+8) (p.k-8) :=
    val_congr fun _ _ => last.writes.slot _ (by omega) (by omega)
  have quot : limbsAt w (low p) r 8 = limbsAt u (low p) r 8 :=
    val_congr fun _ _ => last.writes.slot _ (by omega) (by omega)
  have split := limbsAt_add w (low p) (r+8) (p.k-8) 8
  have pow := pow_word (p.k-8) 8
  rw [show p.k-8+8 = p.k by omega, show r+8+(p.k-8) = r+p.k by omega, mid] at split
  rw [show p.k-8+8 = p.k by omega] at pow
  rw [fresh, row.regs.top] at sum
  have eq := row.eq sep input
  unfold remaining
  rw [split, quot, pow]
  rw [pow] at eq
  linear_combination eq + 2^(64*(p.k-8)) * 2^512 * sum

/-- After r words, scratch holds r quotient digits followed by the remaining
window. The high words above that window have yet to enter the reduction. -/
structure Rounds (p : Args) (r : Nat) (s w : S) : Prop where
  vec : w.vg.v = s.vg.v
  oth : others w.vg = others s.vg
  writes : Writes p 0 (r+p.k) s.vg.mem w.vg.mem
  result : ∀ a, Started p a s → (arr (low p) (2*p.k)).Disjoint (arr p.m p.k) →
    ValidInverse p a →
    RedInput p r w ∧ (w.vg.gpr .x30).toNat ≤ 1 ∧
    2^(64*r) * remaining p r w =
      limbsAt s (low p) 0 (r+p.k) + limbsAt s p.m 0 p.k * limbsAt w (low p) 0 r

theorem Rounds.step {s x w : S} (hr : r+8 ≤ p.k) (prev : Rounds p r s u)
    (row : Reduced p r u x) (last : Carried p r x w) : Rounds p (r+8) s w := by
  have writes := row.writes.trans last.writes (by omega) (by omega)
  have all : Writes p 0 (r+8+p.k) s.vg.mem w.vg.mem := by
    rw [show r+8+p.k = r+p.k+8 by omega]
    exact ⟨fun j hj out => (writes.slot j hj (by omega)).trans (prev.writes.slot j hj (by omega)),
      fun a ha => (writes.outside a ha).trans (prev.writes.outside a ha)⟩
  refine ⟨last.vec.trans (row.regs.vec.trans prev.vec), last.oth.trans (row.regs.oth.trans prev.oth),
    all, fun a head sep inv => ?_⟩
  obtain ⟨start, small, eq⟩ := prev.result a head sep inv
  have valid := head.writes.validInverse le_rfl sep inv
  refine ⟨(last.next sep).input last.saved (all.validInverse (by omega) sep valid), last.bit, ?_⟩
  have hi : limbsAt u (low p) (r+p.k) 8 = limbsAt s (low p) (r+p.k) 8 :=
    val_congr fun _ _ => prev.writes.slot _ (by omega) (by omega)
  have modulus : limbsAt u p.m 0 p.k = limbsAt s p.m 0 p.k :=
    val_congr fun _ _ => prev.writes.read sep (by omega)
  have old : limbsAt w (low p) 0 r = limbsAt u (low p) 0 r :=
    val_congr fun _ _ => writes.slot _ (by omega) (by omega)
  have step := row.advance hr last sep start small
  rw [hi, modulus] at step
  rw [show r+8+p.k = r+p.k+8 by omega, limbsAt_add s (low p) 0 (r+p.k) 8,
    limbsAt_add w (low p) 0 r 8, Nat.zero_add, Nat.zero_add, old, pow_word, pow_word]
  linear_combination eq + 2^(64*r) * step

/-- Iterate the long path up to subtraction, with one trace even for invalid inverses. -/
theorem reduction (v : Width p) (hk : 16 ≤ p.k) :
    Effect .sqrRed .sqrSubHead (Red p 0 0) (Red p p.k 0) (Rounds p p.k) := by
  have loop (r : Nat) (hr : r ≤ p.k) (hm : r%8 = 0) :
      Effect .sqrRed (if r = p.k then .sqrSubHead else .sqrRed) (Red p 0 0) (Red p r 0) (Rounds p r) := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases zero : r = 0
      · subst r
        rw [ite_eq_right (by omega)]
        refine ⟨[], fun s h => ⟨s, fun run => run, h, rfl, rfl,
          ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ head sep inv => ⟨head.input sep inv, ?_, ?_⟩⟩⟩
        · rw [head.zero]; decide
        · simp [remaining, head.zero, show limbsAt s (low p) 0 0 = 0 from rfl]
      have prev := ih (r-8) (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at prev
      obtain ⟨t, first⟩ := prev
      obtain ⟨t', body⟩ := tail_row (r := r-8) v hk (by omega)
      have finish := tail_break (r := r-8) v hk (by omega)
      have add : r-8+8 = r := by omega
      rw [add] at finish
      obtain ⟨ts, exit⟩ := finish
      refine ⟨t ++ t' ++ ts, fun s h => ?_⟩
      obtain ⟨u, hu, ctrl, rows⟩ := first s h
      obtain ⟨x, hx, tested, row⟩ := body u ctrl
      obtain ⟨w, hw, done, last⟩ := exit x tested
      exact ⟨w, Walk.trans (hu.trans hx) hw, done, add ▸ rows.step (by omega) row last⟩
  simpa only [↓reduceIte] using loop p.k le_rfl v.eight

end rind.aarch64.bn.sqr

/-- info: 'rind.aarch64.bn.sqr.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.sqr.reduction
