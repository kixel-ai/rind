module
public import ArmPilot.Simd

public section
namespace ArmPilot
open VG.AArch64

-- Unless both factors are the most negative value, at least one
-- absolute value is strictly smaller than the sign bit.
private theorem product (x y : Int) (b : Nat) (hx : -(b:Int) ≤ x) (hx' : x < b)
    (hy : -(b:Int) ≤ y) (hy' : y < b) (ne : ¬(x = -(b:Int) ∧ y = -(b:Int))) :
    (x*y).natAbs ≤ b*(b-1) := by
  rw [Int.natAbs_mul]
  by_cases h : x = -(b:Int)
  · exact Nat.mul_le_mul (by omega) (by omega)
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

private theorem nonsaturating {w : Nat} (x y : BitVec w) (b : Nat) (sign : BitVec w)
    (val : sign.toInt = -(b:Int)) (bound : 2^(w-1) = (b:Int)) (ne : ¬(x = sign ∧ y = sign)) :
    (x.toInt*y.toInt).natAbs ≤ b*(b-1) := by
  apply product
  · rw [← bound]; exact BitVec.le_toInt _
  · rw [← bound]; exact BitVec.toInt_lt
  · rw [← bound]; exact BitVec.le_toInt _
  · rw [← bound]; exact BitVec.toInt_lt
  · rintro ⟨a,c⟩
    exact ne ⟨BitVec.eq_of_toInt_eq (a.trans val.symm), BitVec.eq_of_toInt_eq (c.trans val.symm)⟩

theorem high16 (r : Bool) (x y : BitVec 16) :
    doubleHigh r x y = sqdmulhHLane r x y := by
  by_cases h : x = 0x8000#16 ∧ y = 0x8000#16
  · obtain ⟨rfl, rfl⟩ := h
    cases r <;> decide +kernel
  have p := nonsaturating x y 32768 0x8000#16 (by decide) (by decide) h
  rw [sqdmulhHLane, ite_eq_right h, doubleHigh, Int.mul_assoc, Int.shiftRight_eq_div_pow]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> first | rfl | omega

theorem high32 (r : Bool) (x y : BitVec 32) :
    doubleHigh r x y = if x = 0x80000000#32 ∧ y = 0x80000000#32 then none
    else some (BitVec.ofInt 32 ((2 * x.toInt * y.toInt + if r then 2^31 else 0) >>> 32)) := by
  by_cases h : x = 0x80000000#32 ∧ y = 0x80000000#32
  · obtain ⟨rfl, rfl⟩ := h
    cases r <;> decide +kernel
  have p := nonsaturating x y 2147483648 0x80000000#32 (by decide) (by decide) h
  rw [ite_eq_right h, doubleHigh, Int.mul_assoc, Int.shiftRight_eq_div_pow]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> first | rfl | omega

end ArmPilot
