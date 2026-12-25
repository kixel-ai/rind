module
public import Trial.Refines
@[expose] public section

/-! Pure facts: Sail's bit primitives, with `Int` bounds and implicit width conversions,
against the slice's. -/

namespace Trial
open Armv9
set_option autoImplicit false
variable {v w : Nat}

/-- A run of bits, whatever way its ends are written. -/
theorem subrange (x : BitVec v) {hi lo : Nat} (h : hi - lo + 1 = w) :
    ((Sail.BitVec.extractLsb x hi lo).width! : BitVec w) = x.extractLsb' lo w := by
  subst h; simp [Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem subrange_low (x : BitVec v) {hi : Nat} (h : hi + 1 = w) :
    ((Sail.BitVec.extractLsb x hi 0).width! : BitVec w) = x.setWidth w := by
  rw [subrange x (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk; simp [hk]

theorem ofInt_low (i : Int) (n : Nat) (h : w ≤ n) : (BitVec.ofInt n i).setWidth w = BitVec.ofInt w i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have d : ((2 ^ w : Nat) : Int) ∣ ((2 ^ n : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  have p : (0 : Int) < ((2 ^ w : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have q : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  apply Int.ofNat.inj
  change ((_ % _ : Nat) : Int) = ((_ : Nat) : Int)
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg i (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg i (by omega)), Int.emod_emod_of_dvd i d]

/-- The low bits of an integer. -/
theorem integer_low (i : Int) {hi : Int} (h : hi + 1 = w) (pos : 0 < w) :
    ((Functions.integer_subrange i hi 0).width! : BitVec w) = BitVec.ofInt w i := by
  suffices ∀ len lo : Nat, len = w → lo = 0 →
      (((BitVec.ofInt (lo + len + 1) i).extractLsb' lo len).width! : BitVec w) = BitVec.ofInt w i from
    this _ _ (by rw [nat!_eq (by omega)]; omega) rfl
  intro n _ hn hz
  subst hn hz
  rw [width!_self, ← ofInt_low (w := n) i (0 + n + 1) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk, Nat.zero_add]

/-- Sail's text shifts by an `Int`, whose sign picks the direction. -/
theorem shl_int (x : BitVec w) (k : Nat) : x <<< (k : Int) = x <<< k := rfl
theorem shr_int (x : BitVec w) (k : Nat) : x >>> (k : Int) = x >>> k := by
  cases k with
  | zero => show x <<< (0 : Nat) = x >>> (0 : Nat); rw [BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
  | succ k => rfl

theorem ror (x : BitVec w) (k : Nat) (h : 0 < w) : Functions.ROR x k = ArmPilot.ROR x k := by
  have e : ((w : Int) - (k.mod w : Nat)) = ((w - k.mod w : Nat) : Int) := by
    have := Nat.mod_lt k h; change k.mod w < w at this; omega
  simp only [Functions.ROR, ArmPilot.ROR, Sail.BitVec.length, e, shl_int]

theorem join1 (b : BitVec 1) : Sail.BitVec.join1 [b] = b := by
  revert b; decide

theorem access (x : BitVec w) (i : Nat) : Sail.BitVec.join1 [Sail.BitVec.access x i] = x.extractLsb' i 1 := by
  rw [join1]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain rfl : k = 0 := by omega
  by_cases h : i < w <;> simp [Sail.BitVec.access, h]
  exact BitVec.getLsbD_of_ge x i (by omega)

theorem access_msb (x : BitVec w) {i : Nat} (e : i = w - 1) : Sail.BitVec.join1 [Sail.BitVec.access x i] = BitVec.ofBool x.msb := by
  rw [access, e, BitVec.msb_eq_getLsbD_last]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain rfl : k = 0 := by omega
  simp

theorem addWithCarry (x y : BitVec w) (c : BitVec 1) (h : 0 < w) :
    Functions.AddWithCarry x y c = ArmPilot.AddWithCarry x y c := by
  have s : BitVec.ofInt w ((x.toNat : Int) + y.toNat + c.toNat) = BitVec.ofNat w (x.toNat + y.toNat + c.toNat) := by
    rw [← BitVec.ofInt_natCast]; simp
  have n (k : Nat) : ((k : Int) == (x.toNat : Int) + y.toNat + c.toNat) = (k == x.toNat + y.toNat + c.toNat) := by
    rw [Bool.eq_iff_iff]; simp; omega
  have e : ((w : Int) - 1).nat! = w - 1 := by rw [nat!_eq (by omega)]; omega
  simp only [Functions.AddWithCarry, ArmPilot.AddWithCarry, Sail.BitVec.length, Functions.IsZero, n]
  rw [access_msb _ e, integer_low _ (by omega) h, s]
  rfl

end Trial
