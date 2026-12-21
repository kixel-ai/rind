module
public import Rind.X86_64.RsazProd
@[expose] public section

open rind.x86_64.rsaz Finset

/-!
# The four passes of `rsaz_1024_sqr_avx2`'s square

The pass with offset `i` broadcasts word `i` of each of nine blocks. Each
broadcast multiplies the four words of its own block and the pre-doubled
words of all higher blocks. Group the products by the block they read,
so appending one block accounts for exactly one diagonal and one strip
of cross terms. The subsequent Montgomery reduction is a separate loop.
-/

namespace rind.x86_64.rsaz_sqr

/-- The two forms of a lane product, including the low-doubleword reads. -/
def product (x y : BitVec 64) (twice : Bool) : BitVec 64 :=
  lo32 x * lo32 (if twice then y + y else y)

theorem product_nat (x y : BitVec 64) (twice : Bool)
    (hx : x.toNat ≤ 671088640) (hy : y.toNat ≤ 671088640) :
    (product x y twice).toNat = (if twice then 2 else 1) * x.toNat * y.toNat := by
  have hy' : (if twice then y + y else y).toNat = (if twice then 2 else 1) * y.toNat := by
    cases twice
    · simp
    · simp only [↓reduceIte, BitVec.toNat_add, two_mul]
      exact Nat.mod_eq_of_lt (by omega)
  have hy32 : (if twice then y + y else y).toNat < 2 ^ 32 := by
    rw [hy']; split <;> omega
  rw [product, BitVec.toNat_mul, lo32_of_lt (by omega : x.toNat < 2 ^ 32), lo32_of_lt hy32,
    Nat.mod_eq_of_lt, hy']
  · ac_rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul hx (Nat.le_of_lt hy32)) (by norm_num)

variable (w : Nat → BitVec 64)

/-- Word `i` of block `b`, including its weight in the full operand. -/
def digit (b i : Nat) : Nat := (w (8 * (4 * b + i))).toNat * 2 ^ (29 * (4 * b + i))

def block (b : Nat) : Nat := ∑ i ∈ range 4, digit w b i

/-- Four lanes from a single broadcast, weighted at their output positions. -/
def row (i b c : Nat) (twice : Bool) : Nat :=
  ∑ j ∈ range 4, (product (w (8 * (4 * b + i))) (w (8 * (4 * c + j))) twice).toNat *
    2 ^ (29 * ((4 * b + i) + (4 * c + j)))

/-- The contributions of pass `i` to the first `n` blocks squared. -/
def pass (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pass i n + (∑ b ∈ range n, row w i b n true) + row w i n n false

theorem block_step (n : Nat) : limbs w (4 * (n + 1)) = limbs w (4 * n) + block w n := by
  rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
  simp only [limbs, block, digit, sum_range_succ, sum_range_zero, Nat.add_zero, Nat.zero_add, add_assoc]

theorem blocks (n : Nat) : ∑ b ∈ range n, block w b = limbs w (4 * n) := by
  induction n with
  | zero => simp [limbs]
  | succ n ih => rw [sum_range_succ, ih, block_step]

variable (hw : ∀ k < 36, (w (8 * k)).toNat ≤ 671088640)
include hw

/-- Every partial sum in a column fits in a quadword. Index the ordered
products by their left limb. Doubling an off-diagonal product contributes
both indices, and a diagonal product contributes just one. -/
theorem column_fits (k : Nat) (indices : Finset Nat)
    (valid : ∀ j ∈ indices, j < 36 ∧ j ≤ k ∧ k - j < 36) :
    (∑ j ∈ indices, (w (8 * j)).toNat * (w (8 * (k - j))).toNat) < 2 ^ 64 := by
  have subset : indices ⊆ range 36 := fun j hj => mem_range.mpr (valid j hj).1
  have size : indices.card ≤ 36 := by simpa using card_le_card subset
  calc
    _ ≤ ∑ _ ∈ indices, 671088640 * 671088640 := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (hw _ (valid j hj).1) (hw _ (valid j hj).2.2)
    _ = indices.card * (671088640 * 671088640) := by rw [sum_const, smul_eq_mul]
    _ ≤ 36 * (671088640 * 671088640) := Nat.mul_le_mul_right _ size
    _ < 2 ^ 64 := by norm_num

theorem row_nat (i b c : Nat) (twice : Bool) (hi : i < 4) (hb : b < 9) (hc : c < 9) :
    row w i b c twice = (if twice then 2 else 1) * digit w b i * block w c := by
  unfold row block
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [product_nat _ _ twice (hw (4 * b + i) (by omega)) (hw (4 * c + j) (by omega)),
    Nat.mul_add 29, pow_add]
  unfold digit
  ac_rfl

theorem four_passes (n : Nat) (hn : n ≤ 9) :
    ∑ i ∈ range 4, pass w i n = limbs w (4 * n) ^ 2 := by
  induction n with
  | zero => simp [pass, limbs]
  | succ n ih =>
    have step (i : Nat) (hi : i ∈ range 4) : pass w i (n + 1) = pass w i n +
        (∑ b ∈ range n, 2 * digit w b i * block w n) + digit w n i * block w n := by
      have h := mem_range.mp hi
      rw [pass, row_nat w hw i n n false h (by omega) (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      apply congrArg (· + digit w n i * block w n)
      apply congrArg (pass w i n + ·)
      apply sum_congr rfl
      intro b hb
      exact row_nat w hw i b n true h (lt_of_lt_of_le (mem_range.mp hb) (by omega)) (by omega)
    rw [sum_congr rfl step, sum_add_distrib, sum_add_distrib, ih (by omega),
      sum_comm (s := range 4) (t := range n), block_step]
    have group (b : Nat) : ∑ i ∈ range 4, digit w b i = block w b := rfl
    simp only [← sum_mul, ← mul_sum, group, blocks]
    ring

/-- All 36 limbs, before the reduction loop. -/
theorem square : ∑ i ∈ range 4, pass w i 9 = limbs w 36 ^ 2 :=
  four_passes w hw 9 (by decide)

end rind.x86_64.rsaz_sqr
