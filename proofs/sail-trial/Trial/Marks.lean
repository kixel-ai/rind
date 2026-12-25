module
public import Sail
@[expose] public section

/-! What `Sail.lean`'s marks mean, and what its changed definitions have in common with the
originals. -/

namespace Trial
variable {v w : Nat}

/-- A mark changes nothing where nothing is lost. -/
theorem nat!_eq {i : Int} (h : 0 ≤ i) : i.nat! = i.toNat := by
  cases i with | ofNat => rfl | negSucc => omega
@[simp] theorem nat!_natCast (n : Nat) : (n : Int).nat! = n := rfl
theorem width!_eq {x : BitVec v} (h : v = w) : (x.width! : BitVec w) = x.setWidth w := by
  subst h; simp [BitVec.width!]
@[simp] theorem width!_self {x : BitVec w} : (x.width! : BitVec w) = x := by simp [BitVec.width!]

/-- The loop runs over exactly the values Sail's `foreach` does. -/
theorem mem_values {r : Sail.IntRange} {i : Int} : i ∈ r.values ↔
    (∃ k : Nat, i = r.start + k * r.step) ∧ if 0 < r.step then i ≤ r.stop else r.stop ≤ i := by
  have count (k : Nat) : k < ((r.stop - r.start).fdiv r.step + 1).toNat ↔
      if 0 < r.step then r.start + k * r.step ≤ r.stop else r.stop ≤ r.start + k * r.step := by
    have : k < ((r.stop - r.start).fdiv r.step + 1).toNat ↔ (k : Int) ≤ (r.stop - r.start).fdiv r.step := by omega
    rw [this]
    split
    · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.le_ediv_iff_mul_le (by omega)]; omega
    · have neg : 0 < -r.step := by have := r.step_pos; omega
      rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.le_ediv_iff_mul_le neg, Int.mul_neg]; omega
  simp only [Sail.IntRange.values, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, h, rfl⟩
    exact ⟨⟨k, rfl⟩, (count k).mp h⟩
  · rintro ⟨⟨k, rfl⟩, h⟩
    exact ⟨k, (count k).mpr h, rfl⟩

/-- `shiftl` and `shiftr` are the repeated doubling and halving the original wrote. -/
theorem shiftl_zero (a : Int) : Sail.Int.shiftl a 0 = a := by simp [Sail.Int.shiftl]
theorem shiftl_succ (a : Int) (n : Nat) : Sail.Int.shiftl a (n + 1 : Nat) = Sail.Int.shiftl (a * 2) n := by
  show a * 2 ^ (n + 1) = a * 2 * 2 ^ n
  rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm 2]
theorem shiftr_zero (a : Int) : Sail.Int.shiftr a 0 = a := by simp [Sail.Int.shiftr]
theorem shiftr_succ (a : Int) (n : Nat) : Sail.Int.shiftr a (n + 1 : Nat) = Sail.Int.shiftr (a / 2) n := by
  show a / 2 ^ (n + 1) = a / 2 / 2 ^ n
  rw [Int.ediv_ediv_of_nonneg (by omega), Int.pow_succ, Int.mul_comm]
theorem shift_neg (a : Int) (n : Nat) : Sail.Int.shiftl a (-(n + 1 : Nat)) = Sail.Int.shiftr a (n + 1 : Nat) ∧
    Sail.Int.shiftr a (-(n + 1 : Nat)) = Sail.Int.shiftl a (n + 1 : Nat) := ⟨rfl, rfl⟩

end Trial
