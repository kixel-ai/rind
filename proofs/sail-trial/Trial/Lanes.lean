module
public import Trial.Bits
public import Trial.Loops
@[expose] public section

/-! Vector elements: `Elem_read`, `Elem_set`, and Sail's loop over them as the slice's `lanes`. -/
namespace Trial
open Armv9

section
variable [Hooks]

/-- `Elem_read` in bounds is the slice's `extractLsb'`. -/
theorem elem_read {N : Nat} (v : BitVec N) (e size : Nat) (h : (e + 1) * size ≤ N) (pos : 0 < size) :
    Functions.Elem_read v (Int.ofNat e) size = (Pure.pure (v.extractLsb' (e * size) size) : Armv9.SailM _) := by
  unfold Functions.Elem_read
  have bound : ((e : Int) + 1) * size ≤ N := by exact_mod_cast h
  rw [assert_pure (by simp [Sail.BitVec.length]; exact bound)]
  have lo : ((e : Int) * (size : Int)).nat! = e * size := rfl
  have hi : ((e : Int) * (size : Int) + size - 1).nat! = e * size + size - 1 := by
    rw [nat!_eq (by omega), show ((e : Int) * (size : Int) + size) = ((e * size + size : Nat) : Int) by simp]; omega
  simp only [pure_bind, Int.ofNat_eq_natCast]
  rw [subrange v (by rw [hi, lo]; omega), lo]

omit [Hooks] in
theorem update {N : Nat} (v : BitVec N) (x : BitVec n) (h : hi - lo + 1 = n) :
    Sail.BitVec.updateSubrange v hi lo x.width! = Sail.BitVec.updateSubrange' v lo n x := by
  subst h; simp [Sail.BitVec.updateSubrange]

theorem elem_set {N : Nat} (v : BitVec N) (e size : Nat) (x : BitVec size) (h : (e + 1) * size ≤ N) (pos : 0 < size) :
    Functions.Elem_set v (Int.ofNat e) size x = (Pure.pure (Sail.BitVec.updateSubrange' v (e * size) size x) : Armv9.SailM _) := by
  unfold Functions.Elem_set
  have bound : ((e : Int) + 1) * size ≤ N := by exact_mod_cast h
  rw [assert_pure (by simp [Sail.BitVec.length]; exact bound)]
  have lo : ((e : Int) * (size : Int)).nat! = e * size := rfl
  have hi : (((e : Int) + 1) * (size : Int) - 1).nat! = e * size + size - 1 := by
    rw [Int.add_mul, nat!_eq (by omega), show ((e : Int) * (size : Int)) = ((e * size : Nat) : Int) by simp]; omega
  simp only [pure_bind, Int.ofNat_eq_natCast]
  rw [update v x (by rw [lo, hi]; omega), lo]

end

theorem update_getLsbD (v : BitVec N) (lo : Nat) (x : BitVec w) (h : lo + w ≤ N) (j : Nat) :
    (Sail.BitVec.updateSubrange' v lo w x).getLsbD j = if lo ≤ j ∧ j < lo + w then x.getLsbD (j - lo) else v.getLsbD j := by
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hN : j < N
  · by_cases hj : lo ≤ j ∧ j < lo + w
    · simp [hj, hN, show ¬ j < lo by omega, show j - lo < N by omega, show j - lo < w by omega]
    · have : j < lo ∨ w ≤ j - lo := by omega
      rcases this with h | h
      · simp [hj, hN, h]
      · simp [hj, hN, show ¬ j - lo < w by omega, BitVec.getLsbD_of_ge x _ h]
  · simp [hN, show ¬ (lo ≤ j ∧ j < lo + w) by omega, BitVec.getLsbD_of_ge v j (by omega)]

theorem lanes_getLsbD (g : Nat → BitVec w) (n : Nat) (j : Nat) (h : j < w * (n + 1)) :
    (ArmPilot.lanes g n).getLsbD j = (g (j / w)).getLsbD (j % w) := by
  induction n with
  | zero => simp at h; simp [ArmPilot.lanes, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  | succ n ih =>
    simp only [ArmPilot.lanes, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    split
    · next lt => exact ih lt
    · next ge =>
      have div : j / w = n + 1 := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; exact h)
      have mod : j % w = j - w * (n + 1) := by rw [Nat.mod_eq_sub_mul_div, div]
      rw [div, mod]

theorem shl8 (n : Nat) : Sail.Int.shiftl 8 (n : Int) = ((8 <<< n : Nat) : Int) := by
  show (8 : Int) * 2 ^ n = _
  rw [Nat.shiftLeft_eq]; simp

/-- One step of a loop over elements: it puts `x` in `w` bits of the result from bit `lo` up. -/
def Puts [Hooks] [Cpu] (p : Armv9.SailM (ForInStep β)) (result : β → BitVec D) (old : BitVec D) (lo w : Nat) (x : BitVec w) : Prop :=
  Reports p fun r => ∃ s, r = .yield s ∧ result s = Sail.BitVec.updateSubrange' old lo w x

/-- Sail's loop over the elements of a result it writes in place is the slice's `lanes`. A step may
use that its element is still what it was before the loop. -/
theorem Refines.lanesKeep [Hooks] [Cpu] {f : Int → β → Armv9.SailM (ForInStep β)} {k w D : Nat} (g : Nat → BitVec w)
    (result : β → BitVec D) {s₀ : β} {p : β → Armv9.SailM δ} {R : δ → ε → Prop} {q : ArmPilot.SailM ε} (all : k * w = D) (pos : 0 < k)
    (body : ∀ i : Nat, i < k → ∀ s, (result s).extractLsb' (i * w) w = (result s₀).extractLsb' (i * w) w → Puts (f i s) result (result s) (i * w) w (g i))
    (done : ∀ s', result s' = (ArmPilot.lanes g (k - 1)).setWidth D → Refines R (p s') q) :
    Refines R (forIn ((List.range k).map Int.ofNat) s₀ f >>= p) q := by
  refine Refines.loop (fun i s => (∀ j < i * w, (result s).getLsbD j = (g (j / w)).getLsbD (j % w)) ∧
    ∀ j, i * w ≤ j → (result s).getLsbD j = (result s₀).getLsbD j) (by simp) ?_ ?_
  · intro i hi s ⟨bits, rest⟩
    refine (body i hi s ?_).mono ?_
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [hj, rest (i * w + j) (by omega)]
    rintro _ _ ⟨s', rfl, next⟩
    have fits : i * w + w ≤ D := by rw [← all, ← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
    refine ⟨s', rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [next, update_getLsbD _ _ _ fits] <;> rw [Nat.succ_mul] at hj
    · split
      · next h =>
        have div : j / w = i := Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)
        rw [div, Nat.mod_eq_sub_mul_div, div, Nat.mul_comm w i]
      · exact bits j (by omega)
    · rw [ite_eq_right (by omega)]; exact rest j (by omega)
  · intro s' ⟨bits, _⟩
    refine done s' (BitVec.eq_of_getLsbD_eq fun j hj => ?_)
    have hj' : j < w * (k - 1 + 1) := by rw [Nat.sub_add_cancel pos, Nat.mul_comm, all]; exact hj
    rw [bits j (by omega), BitVec.getLsbD_setWidth, lanes_getLsbD g _ j hj']
    simp [hj]

/-- Sail's loop over the elements of a result it writes in place is the slice's `lanes`. -/
theorem Refines.lanes [Hooks] [Cpu] {f : Int → β → Armv9.SailM (ForInStep β)} {k w D : Nat} (g : Nat → BitVec w)
    (result : β → BitVec D) {s : β} {p : β → Armv9.SailM δ} {R : δ → ε → Prop} {q : ArmPilot.SailM ε} (all : k * w = D) (pos : 0 < k)
    (body : ∀ i : Nat, i < k → ∀ s, Puts (f i s) result (result s) (i * w) w (g i))
    (done : ∀ s', result s' = (ArmPilot.lanes g (k - 1)).setWidth D → Refines R (p s') q) :
    Refines R (forIn ((List.range k).map Int.ofNat) s f >>= p) q :=
  Refines.lanesKeep g result all pos (fun i hi s _ => body i hi s) done

/-- Two neighbouring elements, written one after the other. -/
theorem update_pair (v : BitVec N) (i w : Nat) (x y : BitVec w) (h : i * (w + w) + (w + w) ≤ N) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v (2 * i * w) w x) ((2 * i + 1) * w) w y =
      Sail.BitVec.updateSubrange' v (i * (w + w)) (w + w) (y ++ x) := by
  have a : 2 * i * w = i * (w + w) := by rw [← Nat.two_mul, Nat.mul_assoc, Nat.mul_left_comm]
  have b : (2 * i + 1) * w = i * (w + w) + w := by rw [Nat.succ_mul, a]
  rw [a, b]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [update_getLsbD _ _ _ (by omega), update_getLsbD _ _ _ (by omega), update_getLsbD _ _ _ (by omega), BitVec.getLsbD_append]
  generalize i * (w + w) = lo at *
  by_cases h1 : lo ≤ j ∧ j < lo + w
  · simp [h1, show ¬ (lo + w ≤ j ∧ j < lo + w + w) by omega, show j < lo + (w + w) by omega, show j - lo < w by omega]
  · by_cases h2 : lo + w ≤ j ∧ j < lo + w + w
    · simp [h2, show lo ≤ j ∧ j < lo + (w + w) by omega, show ¬ j - lo < w by omega, Nat.sub_sub]
    · simp [h1, h2, show ¬ (lo ≤ j ∧ j < lo + (w + w)) by omega]

end Trial
