module
public import Rind.X86_64.GhashSsse3Product
import Std.Tactic.BVDecide
@[expose] public section

/-!
# Deferring reduction for up to six SSSE3 rows

XMM2 holds the high half of a right-shifting product and XMM3 the
overflow. Each row adds at most eight more overflow bits. Even in
the longest group all of them remain in the upper 64-bit lane, so
the three lane-local shifts implement the GHASH reduction exactly.
-/

namespace rind.x86_64.ssse3
open rind.vale
open VG.X86_64 hiding byte ofBytes

/-- Interpret the high half and the unreduced overflow modulo x¹²⁸ + x⁷ + x² + x + 1. -/
def folded (a b : Quad32) : Quad32 := a ^^^ b ^^^ (b >>> 1) ^^^ (b >>> 2) ^^^ (b >>> 7)

theorem folded_zero (a : Quad32) : folded a 0 = a := by simp [folded]

/-- The low nibble contributes four bits on either side of the boundary. -/
def high (a hi lo : Quad32) : Quad32 := (a >>> 8) ^^^ hi ^^^ (lo >>> 4)

def spill (a b lo : Quad32) : Quad32 := alignRight a b 1 ^^^ (lo <<< 124)

theorem high_eq (a hi lo : Quad32) :
    XShiftOp.eval .psrldq a 1 ^^^ hi ^^^
      XShiftOp.eval .psrldq (XShiftOp.eval .psllq lo 60) 8 ^^^ XShiftOp.eval .psrlq lo 4 =
      high a hi lo := by
  simp [XShiftOp.eval, qword, high]
  bv_decide

theorem spill_eq (a b lo : Quad32) :
    alignRight a b 1 ^^^ XShiftOp.eval .pslldq (XShiftOp.eval .psllq lo 60) 8 = spill a b lo := by
  simp [XShiftOp.eval, qword, spill]
  bv_decide

theorem spill_bound (a b lo : Quad32) (n : Nat) (hn : n < 6) (hb : b <<< (8 * n) = 0) :
    spill a b lo <<< (8 * (n + 1)) = 0 := by
  unfold spill alignRight
  interval_cases n <;> bv_decide

theorem spill_clear (b : Quad32) (n : Nat) (hn : n ≤ 6) (hb : b <<< (8 * n) = 0) :
    b <<< 48 = 0 := by
  rw [show 48 = 8 * n + (48 - 8 * n) by omega, BitVec.shiftLeft_add, hb]
  simp

private theorem advance_four (a : Quad32) :
    advance 4 a = next (next (next (next a))) := rfl

private theorem advance_eight (a b : Quad32) (hb : b <<< 48 = 0) :
    folded (a >>> 8) (alignRight a b 1) = advance 8 (folded a b) := by
  rw [advance_add 4 4, advance_four, advance_four]
  unfold folded alignRight next VG.Spec.Gcm.R
  bv_decide

private theorem advance_low (lo : Quad32) :
    folded (lo >>> 4) (lo <<< 124) = advance 4 lo := by
  rw [advance_four]
  unfold folded next VG.Spec.Gcm.R
  bv_decide

/-- Deferring reduction gives the same update as reducing after every row. -/
theorem fold_row (a b hi lo : Quad32) (hb : b <<< 48 = 0) :
    folded (high a hi lo) (spill a b lo) = advance 8 (folded a b) ^^^ (hi ^^^ advance 4 lo) := by
  rw [← advance_eight _ _ hb, ← advance_low]
  unfold folded high spill
  bv_decide

theorem reduce_eq (a b : Quad32) (hb : b <<< 48 = 0) :
    let c := XShiftOp.eval .psrlq b 1
    let d := XShiftOp.eval .psrlq c 1
    a ^^^ b ^^^ c ^^^ d ^^^ XShiftOp.eval .psrlq d 5 = folded a b := by
  simp [XShiftOp.eval, qword, folded]
  bv_decide

end rind.x86_64.ssse3
