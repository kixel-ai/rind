module
public import Rind.X86_64.RsazSqrReduce
@[expose] public section

open rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-!
# The last two carry passes of `rsaz_1024_sqr_avx2`

The first four vectors are normalized before the last five. Each pass sends
its top carry to the bottom of the next group. Only the carries at the very
end of the second group are discarded.
-/

variable (w : Nat → BitVec 64)

/-- Read lanes by index here, maintaining the byte-offset convention of `limbs`. -/
def value (n : Nat) := limbs (fun c => w (c / 8)) n

theorem value_succ (n : Nat) :
    value w (n + 1) = value w n + (w n).toNat * 2 ^ (29 * n) := by
  simp only [value, limbs, Nat.mul_div_cancel_left n (by decide : 0 < 8)]

/-- The lane moved into position `i` by the shift, permutation and blend. -/
def carry : Nat → BitVec 64
  | 0 => 0
  | i + 1 => w i >>> 29

def sweep (i : Nat) : BitVec 64 := (w i &&& 0x1fffffff) + carry w i

theorem sweep_lane (i : Nat) :
    (sweep w i).toNat = (w i).toNat % 2 ^ 29 + (carry w i).toNat := by
  rw [sweep, BitVec.toNat_add, BitVec.toNat_and, show (0x1fffffff : BitVec 64).toNat = 2 ^ 29 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  cases i with
  | zero => simp only [carry, E.toNat_zero64]; omega
  | succ i =>
    rw [carry, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (w i).isLt
    omega

theorem carry_succ (i : Nat) : (carry w (i + 1)).toNat = (w i).toNat / 2 ^ 29 := by
  rw [carry, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Parallel carries preserve the represented integer, including the carry out. -/
theorem sweep_value (n : Nat) :
    value (sweep w) n + (carry w n).toNat * 2 ^ (29 * n) = value w n := by
  induction n with
  | zero => simp [value, limbs, carry]
  | succ i ih =>
    rw [value_succ, value_succ w, sweep_lane, carry_succ, Nat.mul_succ, pow_add, ← ih,
      show (w i).toNat * 2 ^ (29 * i) =
        ((w i).toNat % 2 ^ 29 + 2 ^ 29 * ((w i).toNat / 2 ^ 29)) * 2 ^ (29 * i) by
          rw [Nat.mod_add_div]]
    ring

def twice (i : Nat) := sweep (sweep w) i

def outgoing (n : Nat) := (carry w n).toNat + (carry (sweep w) n).toNat

theorem twice_value (n : Nat) :
    value (twice w) n + outgoing w n * 2 ^ (29 * n) = value w n := by
  unfold twice outgoing
  rw [Nat.add_comm (carry w n).toNat, Nat.add_mul, ← Nat.add_assoc, sweep_value, sweep_value]

/-- In one pass a 64-bit word sends at most 35 bits into the next lane.
In the next pass the maximum incoming carry is 64. -/
theorem twice_bound (i : Nat) : (twice w i).toNat ≤ 536870975 := by
  rw [twice, sweep_lane]
  cases i with
  | zero => simp only [carry, E.toNat_zero64]; omega
  | succ i =>
    rw [carry_succ, sweep_lane w i]
    cases i with
    | zero => simp only [carry, E.toNat_zero64]; omega
    | succ i =>
      rw [carry_succ]
      have := (w i).isLt
      omega

variable (hi : Nat → BitVec 64)

/-- Lane zero of the high part receives both carries from the low part. -/
def receive (n : Nat) : Nat → BitVec 64
  | 0 => hi 0 + carry w n + carry (sweep w) n
  | i + 1 => hi (i + 1)

theorem receive_value (n k : Nat) (fits : (hi 0).toNat + outgoing w n < 2 ^ 64) :
    value (receive w hi n) (k + 1) = value hi (k + 1) + outgoing w n := by
  induction k with
  | zero =>
    unfold outgoing at *
    simp only [value_succ, show ∀ f, value f 0 = 0 from fun _ => rfl, receive, Nat.mul_zero,
      pow_zero, Nat.mul_one, Nat.zero_add, BitVec.toNat_add]
    omega
  | succ k ih =>
    rw [value_succ, ih, value_succ hi (k + 1), receive, Nat.add_right_comm]

/-- Concatenate the lanes stored by two successive groups of vectors. -/
def join (n i : Nat) := if i < n then w i else hi (i - n)

theorem join_value (n k : Nat) :
    value (join w hi n) (n + k) = value w n + value hi k * 2 ^ (29 * n) := by
  induction k with
  | zero =>
    have low (i : Nat) (h : i ≤ n) : value (join w hi n) i = value w i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [value_succ, value_succ w, ih (by omega), join, ite_eq_left (show i < n from h)]
    rw [Nat.add_zero, low n le_rfl, show value hi 0 = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, value_succ, ih, value_succ hi, join, ite_eq_right (by omega),
      Nat.add_sub_cancel_left, Nat.mul_add, pow_add]
    ring

/-- The nine output vectors, four from the first group and five from the second. -/
def normalized := join (twice w) (twice (receive w hi 16)) 16

theorem normalized_bound (i : Nat) : (normalized w hi i).toNat ≤ 536870975 := by
  unfold normalized join
  split <;> exact twice_bound _ _

set_option exponentiation.threshold 1044 in
theorem normalized_value (fits : (hi 0).toNat + outgoing w 16 < 2 ^ 64)
    (small : value w 16 + value hi 20 * 2 ^ 464 < 2 ^ 1044) :
    value (normalized w hi) 36 = value w 16 + value hi 20 * 2 ^ 464 := by
  have low := twice_value w 16
  have high := twice_value (receive w hi 16) 20
  rw [receive_value w hi 16 19 fits] at high
  have both : value (normalized w hi) 36 + outgoing (receive w hi 16) 20 * 2 ^ 1044 =
      value w 16 + value hi 20 * 2 ^ 464 := by
    rw [normalized, join_value _ _ 16 20, ← low,
      show 2 ^ 1044 = 2 ^ (29 * 20) * 2 ^ (29 * 16) by rw [← pow_add]]
    rw [← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, high]
    ring
  omega

set_option exponentiation.threshold 1044 in
/-- The almost Montgomery square remains below twice the modulus, so it
can be squared again without an intervening subtraction. -/
theorem square_small {a m q v : Nat} (ha : a < 2 * m) (hm : m < 2 ^ 1024)
    (hq : q < 2 ^ 1044) (eq : v * 2 ^ 1044 = a ^ 2 + m * q) : v < 2 * m := by
  refine Nat.lt_of_mul_lt_mul_right (show v * 2 ^ 1044 < 2 * m * 2 ^ 1044 from ?_)
  rw [eq]
  calc
    _ < (2 * m) ^ 2 + m * 2 ^ 1044 :=
      Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left ha (by decide)) (Nat.mul_le_mul_left m hq.le)
    _ = (4 * m + 2 ^ 1044) * m := by ring
    _ ≤ (2 * 2 ^ 1044) * m := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * m * 2 ^ 1044 := by ring

set_option exponentiation.threshold 1044 in
/-- One outer iteration, given its split of the square, the loop's removal
of 36 digits, and the lane sums before the final two carry passes. -/
theorem iteration (a : Nat → BitVec 64) (m high A0 A9 : Nat)
    (hw : ∀ i < 36, (a (8 * i)).toNat ≤ 671088640)
    (ha : limbs a 36 < 2 * m) (hm : m < 2 ^ 1024)
    (split : A0 + high * 2 ^ 1044 = ∑ i ∈ Finset.range 4, pass a i 9)
    (red : Reduced m 36 A0 A9)
    (lanes : value w 16 + value hi 20 * 2 ^ 464 = A9 + high)
    (fits : (hi 0).toNat + outgoing w 16 < 2 ^ 64) :
    (∀ i < 36, (normalized w hi i).toNat ≤ 536870975) ∧
      value (normalized w hi) 36 < 2 * m ∧
      Reduced m 36 (limbs a 36 ^ 2) (value (normalized w hi) 36) := by
  obtain ⟨q, hq, eq⟩ := reduce_square a hw m high A0 A9 split red
  have small := square_small ha hm hq eq
  rw [normalized_value w hi fits (by omega), lanes]
  exact ⟨fun i _ => normalized_bound w hi i, small, q, hq, eq⟩

set_option exponentiation.threshold 1044 in
/-- Compose the Montgomery factors across any public count of successive squares. -/
theorem repeated (m count : Nat) (x : Nat → Nat)
    (step : ∀ i < count, Reduced m 36 (x i ^ 2) (x (i + 1))) :
    x count * (2 ^ 1044) ^ (2 ^ count - 1) ≡ x 0 ^ (2 ^ count) [MOD m] := by
  induction count with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have prev := ih (fun j hj => step j (by omega))
    obtain ⟨q, _, eq⟩ := step i (by omega)
    have next : x (i + 1) * 2 ^ 1044 ≡ x i ^ 2 [MOD m] := by
      change x (i + 1) * 2 ^ 1044 = _ at eq
      rw [eq, Nat.ModEq, Nat.add_mul_mod_self_left]
    have exp : 2 ^ (i + 1) - 1 = 1 + (2 ^ i - 1) * 2 := by
      have : 0 < 2 ^ i := by positivity
      rw [pow_succ]
      omega
    rw [exp, pow_add, pow_one, ← Nat.mul_assoc, pow_mul, pow_succ 2 i, pow_mul]
    exact (next.mul_right _).trans (by rw [← mul_pow]; exact prev.pow 2)

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.iteration
