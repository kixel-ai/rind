module
public import Rind.X86_64.RsaPublic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

namespace rind.x86_64

open rind.x86_64.rsa

/-! ## `bits`, a window of the exponent -/

/-- `W / 2^(64q)` is word `q` plus `2^64` times the words above it. -/
theorem wordsNat_div_word (l : List U64) (q : Nat) (hq : q < l.length) :
    wordsNat l / 2 ^ (64 * q) = l[q].val + 2 ^ 64 * wordsNat (l.drop (q + 1)) := by
  have h := wordsNat_take_drop l q
  have hlt := wordsNat_lt' (l.take q)
  have hlen : (l.take q).length = q := by simp only [List.length_take]; omega
  rw [hlen] at h hlt
  rw [List.drop_eq_getElem_cons hq, wordsNat_cons] at h
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]

/-- A window of `w ≤ 64` bits from bit `s` of a word `a` and the value `T`
above it. -/
theorem bits_window_eq (a T s w : Nat) (hs : s ≤ 64) (hw : w ≤ 64) :
    (a + 2 ^ 64 * T) / 2 ^ s % 2 ^ w = (a / 2 ^ s + 2 ^ (64 - s) * (T % 2 ^ s)) % 2 ^ w := by
  have h64 : (2 : Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  have h64w : (2 : Nat) ^ 64 = 2 ^ w * 2 ^ (64 - w) := by rw [← pow_add]; congr 1; omega
  have hT := Nat.mod_add_div T (2 ^ s)
  calc (a + 2 ^ 64 * T) / 2 ^ s % 2 ^ w
      = (a / 2 ^ s + 2 ^ (64 - s) * T) % 2 ^ w := by
        rw [h64, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    _ = (a / 2 ^ s + 2 ^ (64 - s) * (T % 2 ^ s) + 2 ^ w * (2 ^ (64 - w) * (T / 2 ^ s))) % 2 ^ w := by
        congr 1
        conv_lhs => rw [← hT]
        rw [mul_add, ← mul_assoc, mul_comm (2 ^ (64 - s)) (2 ^ s), ← h64, h64w]
        ring
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem bits_spec (e : Slice U64) (lsb width : Usize) (hw1 : 1 ≤ width.val) (hw : width.val ≤ 5)
    (hin : lsb.val + width.val ≤ 64 * e.length) :
    low.x86_64.mont_exp.bits e lsb width ⦃ r =>
      r.val = wordsNat e.val / 2 ^ lsb.val % 2 ^ width.val ⦄ := by
  unfold low.x86_64.mont_exp.bits
  step*
  have hq : word.val < e.val.length := by simp only [Slice.length] at hin; omega
  have hW : wordsNat e.val / 2 ^ lsb.val = (wordsNat e.val / 2 ^ (64 * word.val)) / 2 ^ shift.val := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  rw [hW, wordsNat_div_word _ _ hq, bits_window_eq _ _ _ _ (by omega) (by omega)]
  have hs64 : shift.val < 64 := by omega
  have ha : i.val < 2 ^ 64 := by scalar_tac
  have hbits : bits.val = i.val / 2 ^ shift.val := by rw [bits_post, Nat.shiftRight_eq_div_pow]
  -- The mask `(1 << width) - 1` keeps the window's `width` bits.
  have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have h32 : 2 ^ width.val < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hw) (by norm_num)
  have hmask : ∀ x : U64, (do
      let m ← 1#u64 <<< width
      let m1 ← m - 1#u64
      ok (x &&& m1)) ⦃ r => r.val = x.val % 2 ^ width.val ⦄ := by
    intro x
    step as ⟨m, hm1, _⟩
    have hm : m.val = 2 ^ width.val := by
      rw [hm1, Nat.one_shiftLeft, hsz, Nat.mod_eq_of_lt h32]
    step as ⟨m1, hm1v, _⟩
    · rw [hm]; exact Nat.one_le_two_pow
    · rw [UScalar.val_and, hm1v, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hT : ∀ q (hq : q < e.val.length), wordsNat (e.val.drop q) % 2 ^ shift.val =
      (e.val[q]'hq).val % 2 ^ shift.val := by
    intro q hq
    rw [List.drop_eq_getElem_cons hq, wordsNat_cons]
    have h64 : (2 : Nat) ^ 64 = 2 ^ shift.val * 2 ^ (64 - shift.val) := by
      rw [← pow_add]; congr 1; omega
    rw [h64, mul_assoc, Nat.add_mul_mod_self_left]
  split
  · rename_i hgt
    have hgt' : 64 < shift.val + width.val := by rw [← i1_post]; scalar_tac
    have hq1 : word.val + 1 < e.val.length := by simp only [Slice.length] at hin; omega
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step as ⟨t, ht, _⟩
    step as ⟨y, hy, _⟩
    apply WP.spec_mono (hmask (bits ||| y))
    intro r hr
    rw [hr, UScalar.val_or, hbits, hy, ht, hb, Nat.shiftLeft_eq, i_post, hsz]
    have hjw : j.val = word.val + 1 := hj
    simp only [hjw]
    have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - shift.val) * 2 ^ shift.val := by
      rw [← pow_add]; congr 1; omega
    rw [h64, mul_comm _ (2 ^ (64 - shift.val)), Nat.mul_mod_mul_left, hT _ hq1]
    have ha' : (e.val[word.val]'hq).val / 2 ^ shift.val < 2 ^ (64 - shift.val) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
        show 64 - shift.val + shift.val = 64 by omega]
      scalar_tac
    rw [Nat.lor_comm, mul_comm (2 ^ (64 - shift.val)), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt ha', Nat.shiftLeft_eq, Nat.add_comm, mul_comm]
  · rename_i hle
    have hle' : shift.val + width.val ≤ 64 := by rw [← i1_post]; scalar_tac
    simp only [bind_ok]
    apply WP.spec_mono (hmask bits)
    intro r hr
    rw [hr, hbits]
    have h : (2 : Nat) ^ (64 - shift.val) = 2 ^ width.val * 2 ^ (64 - shift.val - width.val) := by
      rw [← pow_add]; congr 1; omega
    rw [h, mul_assoc, Nat.add_mul_mod_self_left, i_post]

/-! ## The table of powers -/

/-- Row `j` of `mont_exp`'s table of rows of `k` words. -/
def rowOf (l : List U64) (k j : Nat) : List U64 := (l.drop (j * k)).take k

/-- `a` stands for `C^t` in the Montgomery domain modulo `M` with `R`: it is
below `M`, and `C^t·R` modulo `M`. -/
def MontPow (M R C t : Nat) (a : List U64) : Prop :=
  wordsNat a < M ∧ wordsNat a ≡ C ^ t * R [MOD M]

theorem rowOf_append_left (a b : List U64) (k j : Nat) (h : j * k + k ≤ a.length) :
    rowOf (a ++ b) k j = rowOf a k j := by
  simp only [rowOf, List.drop_append, List.take_append]
  rw [List.length_drop, show k - (a.length - j * k) = 0 by omega, List.take_zero, List.append_nil]

theorem rowOf_take (l : List U64) (k j n : Nat) (h : j * k + k ≤ n) :
    rowOf (l.take n) k j = rowOf l k j := by
  simp only [rowOf, List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem rowOf_at (a b : List U64) (k i : Nat) (ha : a.length = i * k) :
    rowOf (a ++ b) k i = b.take k := by
  rw [rowOf, List.drop_append, ha, List.drop_eq_nil_of_le (show a.length ≤ i * k by omega), List.nil_append,
    Nat.sub_self, List.drop_zero]

theorem rowOf_length (l : List U64) (k j : Nat) (h : j * k + k ≤ l.length) :
    (rowOf l k j).length = k := by
  simp only [rowOf, List.length_take, List.length_drop]; omega

/-- Setting a slice at or past `n` keeps the first `n` items. -/
theorem take_setSlice_le {α : Type} (l s : List α) (i n : Nat) (h : n ≤ i) (hi : i ≤ l.length) :
    (l.setSlice! i s).take n = l.take n := by
  simp only [List.setSlice!, List.append_assoc, List.take_append, List.length_take,
    Nat.min_eq_left hi, Nat.sub_eq_zero_of_le h, List.take_take, Nat.min_eq_left h, Nat.zero_min,
    List.take_zero, Nat.zero_sub, List.append_nil]

/-- Setting `s` at `i` puts `s` at `i`. -/
theorem rowOf_setSlice {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    ((l.setSlice! i s).drop i).take s.length = s := by
  simp only [List.setSlice!, List.append_assoc, List.drop_append, List.length_take,
    Nat.min_eq_left (show i ≤ l.length by omega), List.drop_eq_nil_of_le (show (l.take i).length ≤ i by simp),
    List.nil_append, Nat.sub_self, List.drop_zero, Nat.min_eq_left (show s.length ≤ l.length - i by omega),
    List.take_length, List.take_append, Nat.sub_self, List.take_zero, List.append_nil]

/-- Multiplying `C^a` by `C^b` in the Montgomery domain gives `C^(a+b)`. -/
theorem mont_exp_add {N R A B P C a b : Nat} (hR : Nat.Coprime R N) (hA : A ≡ C ^ a * R [MOD N])
    (hB : B ≡ C ^ b * R [MOD N]) (hP : P * R ≡ A * B [MOD N]) : P ≡ C ^ (a + b) * R [MOD N] := by
  apply mont_cancel hR
  refine hP.trans ((hA.mul hB).trans (by unfold Nat.ModEq; congr 1; ring))

/-- Writing the next row preserves every completed power in the prefix. -/
theorem extend_rows {M R C i k : Nat} {pw rest s : List U64}
    (hrows : ∀ j < i, MontPow M R C j (rowOf pw k j))
    (hp : i * k ≤ pw.length) (hr : k ≤ rest.length)
    (hs : s.length = k) (hpow : MontPow M R C i s) :
    ∀ j < i + 1, MontPow M R C j (rowOf (pw.take (i * k) ++ rest.setSlice! 0 s) k j) := by
  intro j hj
  have hl : (pw.take (i * k)).length = i * k := by rw [List.length_take, Nat.min_eq_left hp]
  by_cases hji : j < i
  · have h : j * k + k ≤ i * k := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hji
    rw [rowOf_append_left _ _ _ _ (by omega), rowOf_take _ _ _ _ h]
    exact hrows j hji
  · have : j = i := by omega
    subst j
    rw [rowOf_at _ _ _ _ hl, ← hs, take_setSlice_zero _ _ (by omega)]
    exact hpow

end rind.x86_64
