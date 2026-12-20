module
public import Rind.Aarch64.BnSqr8xShort
@[expose] public section

/-! Connect the reduction to both exits and the common return. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {u : S} {i j r c : Nat}

/-- The short path holds all eight limbs in registers and the ninth bit in C. -/
def shortDigits (g : VG.AArch64.State) : Digits
  | 0 => g.gpr .x19
  | 1 => g.gpr .x20
  | 2 => g.gpr .x21
  | 3 => g.gpr .x22
  | 4 => g.gpr .x23
  | 5 => g.gpr .x24
  | 6 => g.gpr .x25
  | 7 => g.gpr .x26
  | _ => bit g.c

theorem short_value (g : VG.AArch64.State) : val (shortDigits g) 8 = acc8 g := by
  rw [val_add _ 4 4, val_four, val_four]
  rfl

theorem Protected.modulus {s : S} (h : Protected p s u.vg.mem) (l : Layout p)
    (hi : i ≤ p.k) : limbsAt u p.m 0 i = val (p.n s) i := by
  apply val_congr
  intro j hj
  rw [high, Nat.zero_add]
  exact h.readN l (by omega)

/-- The save area and inverse at the boundary between squaring and reduction. -/
structure Square (p : Args) (s a u : S) : Prop where
  layout : Layout p
  vec : u.vg.v = s.vg.v
  oth : others u.vg = others s.vg
  keep : Protected p s u.vg.mem
  start : Started p a u
  saved : inverse p a = p.w s
  valid : (val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0

theorem Square.inv {s a : S} (h : Square p s a u) : ValidInverse p a := by
  have same : val (p.n s) p.k = val (words a.vg.mem p.m) p.k := by
    apply val_congr
    intro j hj
    exact (h.keep.readN h.layout hj).symm.trans (h.start.writes.read h.layout.scratch hj)
  rw [ValidInverse, h.saved, ← same]
  exact h.valid

def Finished (p : Args) (u w : S) := ∀ s a, Square p s a u →
  ∃ t, (∃ q < 2^(64*p.k), 2^(64*p.k) * val t (p.k+1) =
      limbsAt u (low p) 0 (2*p.k) + q * val (p.n s) p.k) ∧
    w.vg.v = s.vg.v ∧ others w.vg = others s.vg ∧ Protected p s w.vg.mem ∧
    w.vg.gpr .x30 = s.vg.gpr .x30 ∧ Prefix w.vg.mem p.z (chosen t (p.n s) p.k) p.k

theorem finish (v : Width p) :
    Effect .sqrRed .sqrDone (Red p 0 0) (Base p) (Finished p) := by
  have := v.small
  have := v.eight
  by_cases hk : 8 = p.k
  · obtain ⟨t, row⟩ := short_row v hk
    obtain ⟨ts, post⟩ := short v hk
    refine ⟨t ++ ts, fun u hu => ?_⟩
    obtain ⟨x, hx, ctrl, regs, writes, fac, sum⟩ := row u hu
    obtain ⟨w, hw, base, select⟩ := post x ctrl
    refine ⟨w, hx.trans hw, base, fun s a h => ?_⟩
    have input := h.start.input h.layout.scratch h.inv
    let d : Target p := ⟨s, shortDigits x.vg, h.layout⟩
    have ready := select d ⟨⟨regs.vec.trans h.vec, regs.oth.trans h.oth,
      h.keep.advance writes (by omega)⟩, rfl, (short_value _).symm,
      fac.trans (input.fac.trans (h.keep.modulus h.layout v.small))⟩
    obtain ⟨⟨vec,oth,keep⟩, ret, out⟩ := ready
    refine ⟨shortDigits x.vg, ⟨limbsAt x (low p) 0 8, ?_, ?_⟩, vec, oth, keep, ret, out⟩
    · rw [← hk]; exact val_lt _ 8
    · rw [← hk, val_succ, short_value, show shortDigits x.vg 8 = bit x.vg.c from rfl,
        bit_nat, Nat.mul_comm (limbsAt x (low p) 0 8), ← h.keep.modulus h.layout v.small]
      exact sum input
  · obtain ⟨t, rows⟩ := reduction v (by omega)
    obtain ⟨ts, post⟩ := long v (by omega)
    refine ⟨t ++ ts, fun u hu => ?_⟩
    obtain ⟨x, hx, ctrl, rounds⟩ := rows u hu
    obtain ⟨w, hw, base, select⟩ := post x ctrl
    refine ⟨w, hx.trans hw, base, fun s a h => ?_⟩
    obtain ⟨input, _, sum⟩ := rounds.result a h.start h.layout.scratch h.inv
    let f := high (words x.vg.mem (low p)) p.k
    let d : Target p := ⟨s, upd f p.k (x.vg.gpr .x30), h.layout⟩
    have keep := h.keep.advance rounds.writes (by omega)
    have ready := select d ⟨⟨rounds.vec.trans h.vec, rounds.oth.trans h.oth, keep⟩,
      fun j _ hj => (upd_ne (f := f) (v := x.vg.gpr .x30) (by omega : j ≠ p.k)).symm, (upd_same ..).symm,
      input.acc.trans (val_upd v.small).symm, input.fac.trans (keep.modulus h.layout v.small)⟩
    obtain ⟨⟨vec,oth,safe⟩, ret, out⟩ := ready
    refine ⟨d.t, ⟨limbsAt x (low p) 0 p.k, val_lt _ _, ?_⟩, vec, oth, safe, ret, out⟩
    have candidate : val d.t (p.k+1) = remaining p p.k x := by
      rw [val_succ, show d.t = upd f p.k (x.vg.gpr .x30) from rfl, val_upd le_rfl, upd_same]
      rfl
    rw [candidate, sum, ← two_mul, h.keep.modulus h.layout le_rfl, Nat.mul_comm (val (p.n s) p.k)]

def Restores (p : Args) (u w : S) : Prop :=
  w.vg.sp = p.sp ∧ w.vg.gpr .x0 = 1 ∧ w.vg.mem = u.vg.mem ∧
  ∀ s, u.vg.v = s.vg.v → others u.vg = others s.vg → Protected p s u.vg.mem →
    u.vg.gpr .x30 = s.vg.gpr .x30 → Returned p s w

theorem done (v : Width p) : ∃ t, ∀ u, Base p u → ∃ w, Run (some .sqrDone) u t w ∧
    Restores p u w := by
  suffices h : ∃ t, ∀ u, Base p u → ∃ w, execBlock I sqrDone u = some (w, t) ∧
      Restores p u w by
    obtain ⟨t, ht⟩ := h
    refine ⟨t ++ [] ++ [], fun u hu => ?_⟩
    obtain ⟨w, hw, result⟩ := ht u hu
    exact ⟨w, Run.step (l := .sqrDone) hw rfl Run.stop, result⟩
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro u h
    have acc := h.access
    apply ex_of_eq
    · sqr_run [sqrDone, h.fp, v.af, show (8 : Fin 16).val = 8 from rfl]
    · rfl
    · have up : ptr (low p) (2*p.k+16) = p.sp := by
        rw [← ptr128]
        change fp p + 128#64 = p.sp
        rw [← fp_eq, BitVec.sub_add_cancel]
      refine ⟨?_, rfl, rfl, fun s vec oth keep ret => ?_⟩
      · exact up
      refine ⟨⟨?_, ?_, ?_, ?_, ret, vec, oth⟩, up, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      all_goals four_out [h.fp]
      · exact keep.saved 8 (by decide)
      · exact keep.saved 9 (by decide)
      · exact keep.saved 10 (by decide)
      · exact keep.saved 11 (by decide)
      · exact keep.saved 0 (by decide)
      · exact keep.saved 2 (by decide)
      · exact keep.saved 3 (by decide)
      · exact keep.saved 4 (by decide)
      · exact keep.saved 5 (by decide)
      · exact keep.saved 6 (by decide)
      · exact keep.saved 7 (by decide)

/-- The ABI and the reduction of the actual double-width scratch value.
Only the arithmetic conclusion needs the product bound. -/
def SquarePost (p : Args) (s u w : S) : Prop :=
  Returned p s w ∧
  (∀ x, ¬(stack p).Contains x 1 → ¬p.dst.Contains x 1 → w.vg.mem x = s.vg.mem x) ∧
  (limbsAt u (low p) 0 (2*p.k) ≤ 2^(64*p.k) * val (p.n s) p.k →
    val (words w.vg.mem p.z) p.k = spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) *
      limbsAt u (low p) 0 (2*p.k) % val (p.n s) p.k)

/-- A single public trace from reduction to return, even when the arithmetic
hypotheses fail. The full ABI, memory frame and arithmetic conclusions
require separation and a valid inverse. -/
theorem reduce_return (v : Width p) :
    ∃ t, ∀ u, Red p 0 0 u → ∃ w, Run (some .sqrRed) u t w ∧
      w.vg.sp = p.sp ∧ w.vg.gpr .x0 = 1 ∧ ∀ s a, Square p s a u → SquarePost p s u w := by
  obtain ⟨t, run⟩ := finish v
  obtain ⟨ts, ret⟩ := done v
  refine ⟨t ++ ts, fun u hu => ?_⟩
  obtain ⟨x, hx, base, result⟩ := run u hu
  obtain ⟨w, hw, sp, ok, mem, restored⟩ := ret x base
  refine ⟨w, hx hw, sp, ok, fun s a h => ?_⟩
  obtain ⟨t, eq, vec, oth, keep, lr, out⟩ := result s a h
  refine ⟨restored s vec oth keep lr, ?_, ?_⟩
  · rw [mem]; exact keep.outside
  · intro bound
    have odd : val (p.n s) p.k % 2 = 1 := by
      have e := congrArg (· % 2) h.valid
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, Nat.mul_mod] at e
      by_contra ne
      rw [show val (p.n s) p.k % 2 = 0 by omega] at e
      simp at e
    have pos : 0 < val (p.n s) p.k := by omega
    have cop : Nat.Coprime (2^(64*p.k)) (val (p.n s) p.k) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd))
    obtain ⟨q, hq, sum⟩ := eq
    obtain ⟨ht, e⟩ := reduce_mod (A := limbsAt u (low p) 0 (2*p.k)) (B := 1) (T := val t (p.k+1))
      pos cop (by simpa using bound) hq (by simpa using sum)
    rw [Nat.mul_one] at e
    rw [mem, ← e, ← chosen_eq _ _ _ pos ht]
    exact val_congr out

end rind.aarch64.bn.sqr

/-- info: 'rind.aarch64.bn.sqr.reduce_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.sqr.reduce_return
