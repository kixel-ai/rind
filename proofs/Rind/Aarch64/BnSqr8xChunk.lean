module
public import Rind.Aarch64.BnSqr8xStep
@[expose] public section

/-! The low modulus chunk replaces the cancelled word with its Montgomery quotient. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

set_option exponentiation.threshold 512

/-- The quotient fits in one limb. The resulting high eight words have no ninth carry. -/
theorem cancel8 {n w t q : W} {a m z : Nat} {d : Bool}
    (inv : (n.toNat * w.toNat + 1) % 2^64 = 0) (hq : q = w*t)
    (ha : a < 2^512) (hm : m < 2^512)
    (h : (adcV t (n*q) false).toNat + 2^64 * (z + 2^512 * d.toNat) =
      a + 2^512 * false.toNat + m * q.toNat) :
    2^64 * z = a + m * q.toNat := by
  have low : adcV t (n*q) false = 0 := by
    rw [hq, BitVec.mul_comm w, adcV, BitVec.add_comm t, cancel_low t inv]
    rfl
  have bound : m * q.toNat ≤ (2^512-1)*(2^64-1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hm) (Nat.le_pred_of_lt q.isLt)
  rw [low, show (0 : W).toNat = 0 from rfl, Bool.toNat_false] at h
  omega

theorem low_carry {n w t q : W} (inv : (n.toNat * w.toNat + 1) % 2^64 = 0) (hq : q = w*t) :
    carry t (n*q) false = carry t (~~~1#64) true := by
  rw [hq, BitVec.mul_comm w]
  have h := cancel_carry _ _ (cancel_low t inv)
  have := t.isLt
  have := (n*(t*w)).isLt
  generalize carry t (~~~1#64) true = c at *
  unfold carry
  cases c <;> simp only [Bool.toNat_true, Bool.toNat_false] at * <;>
    first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)

/-- Control and arithmetic effects of the actual reduction block. -/
theorem red_step (acc : Access p u.vg.rd u.vg.wr) (hj : j < 2*p.k)
    (out : u.vg.gpr .x2 = ptr (low p) j) :
    ∃ w, execBlock I sqrRed u = some (w, [.addr (ptr (low p) j)]) ∧
      w.vg.gpr .x1 = u.vg.gpr .x1 ∧ w.vg.gpr .x2 = ptr (low p) (j+1) ∧ w.vg.gpr .x3 = u.vg.gpr .x3 ∧
      w.vg.gpr .x27 = u.vg.gpr .x27 - 1#64 ∧ (Base p u → Base p w) ∧ Keeps u w ∧
      w.vg.mem = u.vg.mem.write (ptr (low p) j) 8 (u.vg.gpr .x28) ∧
      w.vg.gpr .x4 = u.vg.gpr .x4 ∧ w.vg.gpr .x6 = u.vg.gpr .x6 ∧ factor w.vg = factor u.vg ∧
      w.vg.gpr .x28 = u.vg.gpr .x4 * w.vg.gpr .x19 ∧
      (((u.vg.gpr .x6).toNat * (u.vg.gpr .x4).toNat + 1) % 2^64 = 0 →
        u.vg.gpr .x28 = u.vg.gpr .x4 * u.vg.gpr .x19 →
        2^64 * acc8 w.vg = acc8 u.vg + factor u.vg * (u.vg.gpr .x28).toNat) := by
  apply ex_of_eq
  · sqr_run [sqrRed, out]
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, fun h => ⟨acc, h.fp, h.sp, ?_⟩, ⟨rfl,rfl,rfl⟩, rfl, ?_, ?_, ?_, ?_, fun inv hq => ?_⟩
    all_goals four_out [out, acc8, factor]
    · exact h.width
    · have eq := mac8 (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
        (u.vg.gpr .x23) (u.vg.gpr .x24) (u.vg.gpr .x25) (u.vg.gpr .x26)
        (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
        (u.vg.gpr .x10) (u.vg.gpr .x11) (u.vg.gpr .x12) (u.vg.gpr .x13)
        (u.vg.gpr .x28) false
      simp only [low_carry inv hq, show bit false = 0 from rfl, zero_add] at eq
      have res := cancel8 inv hq (oct_lt ..) (oct_lt ..) eq
      exact res

def Red (p : Args) (r i : Nat) (u : S) : Prop :=
  Base p u ∧ Saved p u.vg.mem ∧ u.vg.gpr .x1 = ptr p.m 8 ∧
    u.vg.gpr .x2 = ptr (low p) (r+i) ∧ u.vg.gpr .x3 = ptr p.m p.k ∧
    u.vg.gpr .x27 = BitVec.ofNat 64 (8-i)


/-- After i cancellations the quotient prefix is in scratch, in little-endian order.
The address proof is unconditional, so the same walk also covers a bad inverse. -/
structure Cancelled (p : Args) (r : Nat) (s : S) (i : Nat) (u : S) : Prop where
  ctrl : Red p r i u
  regs : Keeps s u
  writes : Writes p r (r+i) s.vg.mem u.vg.mem
  n : factor u.vg = factor s.vg
  lowN : u.vg.gpr .x6 = s.vg.gpr .x6
  inv : u.vg.gpr .x4 = s.vg.gpr .x4
  q : s.vg.gpr .x28 = s.vg.gpr .x4 * s.vg.gpr .x19 →
    u.vg.gpr .x28 = u.vg.gpr .x4 * u.vg.gpr .x19
  eq : ((s.vg.gpr .x6).toNat * (s.vg.gpr .x4).toNat + 1) % 2^64 = 0 →
    s.vg.gpr .x28 = s.vg.gpr .x4 * s.vg.gpr .x19 →
    2^(64*i) * acc8 u.vg = acc8 s.vg + factor s.vg * val (high (words u.vg.mem (low p)) r) i

def redTrace (p : Args) (r i : Nat) : List Leak :=
  [.addr (ptr (low p) (r+i)), .branch (decide (i+1 < 8))]

theorem cancel_step {s : S} (v : Width p) (hr : r+8 ≤ p.k) (hi : i < 8) (a : Cancelled p r s i u) :
    ∃ w, Walk .sqrRed u (atLoop .sqrRed .sqrTestPost (i+1) 8) w (redTrace p r i) ∧ Cancelled p r s (i+1) w := by
  obtain ⟨h, sv, x, t, e, n⟩ := a.ctrl
  obtain ⟨w, hw, w1, w2, w3, w27, base, regs, mem, w4, w6, wn, q, eq⟩ :=
    red_step h.access (by omega : r+i < 2*p.k) t
  rw [n] at w27
  refine ⟨w, Walk.one (l := .sqrRed) (b := [.branch (decide (i+1 < 8))]) hw ?_,
    ⟨⟨base h, mem ▸ Saved.put v (by omega) sv, w1.trans x, ?_, w3.trans e, ?_⟩,
      a.regs.trans regs, ?_, wn.trans a.n, w6.trans a.lowN, w4.trans a.inv, fun _ => by rw [w4]; exact q, ?_⟩⟩
  · simp only [piece, Exit.next, VG.AArch64.eval, read_x, w27, Option.map_some]
    interval_cases i <;> rfl
  · rw [w2, Nat.add_assoc]
  · rw [w27]; interval_cases i <;> rfl
  · rw [mem, ← Nat.add_assoc]
    exact a.writes.trans (Writes.put v (by omega) _) (by omega) (by omega)
  · intro inv start
    have step := eq (by rw [a.lowN, a.inv]; exact inv) (a.q start)
    rw [store_prefix v (by omega : r+i < 2*p.k) mem, pow_word, Nat.mul_assoc, show 64*1 = 64 from rfl, step, a.n,
      Nat.mul_add, a.eq inv start]
    ring

theorem red_chunk (v : Width p) (hr : r+8 ≤ p.k) (h : Red p r 0 u) :
    ∃ w, Walk .sqrRed u .sqrTestPost w (traces (redTrace p r) 0 8) ∧ Cancelled p r u 8 w :=
  walk_loop .sqrRed .sqrTestPost (Cancelled p r u) (redTrace p r) 8
    (fun _ _ hi => cancel_step v hr hi) 0 (by decide)
    ⟨h, Keeps.refl _, Writes.refl .., rfl, rfl, rfl, id, fun _ _ => by rw [show val _ 0 = 0 from rfl]; simp⟩

end rind.aarch64.bn.sqr
