module
public import Rind.Armv7.Nist.P521.Radix
public import Rind.Armv7.Nist.P521.Reduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Cutting and assembling the nineteen variable-width digits. Adjacent
digits overlap a word at most once, and OR adds disjoint bit ranges. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 768

theorem wordsNat_chunk (l : List U64) (hl : l.length = 9) (i : Nat) (hi : i < 8) :
    wordsNat l / 2 ^ (64 * i) % 2 ^ 128 =
      l[i]!.val + 2 ^ 64 * l[i + 1]!.val := by
  have h (x : U64) : x.val < 2 ^ 64 := x.hBounds
  have ha := h l[i]!
  have hb := h l[i + 1]!
  unfold wordsNat
  rw [Nat.pow_mul, Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) _ (fun _ hx => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    exact h x), ← List.map_drop, List.drop_eq_getElem_cons (show i < l.length by omega),
    List.drop_eq_getElem_cons (show i + 1 < l.length by omega)]
  simp only [List.map_cons, Nat.ofDigits_cons, ← getElem!_pos]
  omega

set_option maxHeartbeats 1200000 in
theorem read_digit (l : List U64) (hl : l.length = 9) (i : Nat) (hi : i < 19) :
    let word := offset i / 64
    let shift := offset i % 64
    let lo := l[word]!.val >>> shift
    let hi := (l[word + 1]!.val <<< (64 - shift)) % 2 ^ 64
    (if shift + (offset (i + 1) - offset i) > 64 then lo ||| hi else lo) % radix i =
      wordsNat l / 2 ^ offset i % radix i := by
  dsimp only
  have ho : offset i ≤ 494 := by unfold offset; omega
  have h := wordsNat_chunk l hl (offset i / 64) (by omega)
  have hb : 2 ^ offset i = 2 ^ (64 * (offset i / 64)) * 2 ^ (offset i % 64) := by
    rw [← pow_add, Nat.div_add_mod]
  have hd : 2 ^ (offset i % 64) * radix i ∣ 2 ^ 128 := by
    rw [radix, ← pow_add]
    have := width i
    exact Nat.pow_dvd_pow 2 (by omega)
  conv_rhs =>
    rw [hb, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ hd,
      h, Nat.mod_mul_right_div_self]
  rw [Nat.shiftRight_eq_div_pow]
  have hlow : l[offset i / 64]!.val < 2 ^ 64 := (l[offset i / 64]!).hBounds
  generalize l[offset i / 64]!.val = a at hlow ⊢
  generalize l[offset i / 64 + 1]!.val = b
  have join (s : Nat) (hs : s < 64) :
      a / 2 ^ s ||| ((b <<< (64 - s)) % 2 ^ 64) =
        b % 2 ^ s * 2 ^ (64 - s) + a / 2 ^ s := by
    have hp : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
    have ha : a / 2 ^ s < 2 ^ (64 - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hp]
      exact hlow
    rw [Nat.shiftLeft_eq, hp, Nat.mul_mod_mul_right, Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  rw [join _ (by omega)]
  interval_cases i <;> norm_num [radix, offset] <;> omega

theorem wordsNat_set (s : List U64) (k : Nat) (v : U64) (hk : k < s.length) :
    wordsNat (s.set k v) + (2 ^ 64) ^ k * s[k].val = wordsNat s + (2 ^ 64) ^ k * v.val := by
  have hs : s = s.take k ++ s[k] :: s.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k s, List.drop_eq_getElem_cons hk]
  conv_rhs => rw [hs]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hk]
  simp only [wordsNat, List.map_append, List.map_cons, Nat.ofDigits_append, Nat.ofDigits_cons,
    List.length_map, List.length_take, Nat.min_eq_left hk.le]
  ring

theorem word_bound (s : List U64) (k : Nat) (hk : k < s.length) :
    (2 ^ 64) ^ k * s[k].val ≤ wordsNat s := by
  have h := wordsNat_set s k 0#u64 hk
  rw [show (0#u64).val = 0 by rfl, mul_zero, add_zero] at h
  omega

/-- At the insertion point only the bits below the shift are already live. -/
theorem join_digit (l : List U64) (i v : Nat) (hi : i < 19) (hl : l.length = 9)
    (h : wordsNat l < 2 ^ offset i) (hv : v < radix i) :
    let w := offset i / 64
    let s := offset i % 64
    let a := l[w]!.val
    let b := l[w + 1]!.val
    let lo := a ||| ((v <<< s) % 2 ^ 64)
    let high := if s + (offset (i + 1) - offset i) > 64 then b ||| (v >>> (64 - s)) else b
    (2 ^ 64) ^ w * lo + (2 ^ 64) ^ (w + 1) * high =
      (2 ^ 64) ^ w * a + (2 ^ 64) ^ (w + 1) * b + 2 ^ offset i * v := by
  dsimp only
  have ho : offset i ≤ 494 := by unfold offset; omega
  let w := offset i / 64
  let s := offset i % 64
  have hw : w < l.length := by unfold w; omega
  have hs : s < 64 := by unfold s; omega
  have he : 2 ^ offset i = (2 ^ 64) ^ w * 2 ^ s := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have ha : l[w]!.val < 2 ^ s := by
    rw [getElem!_pos l w hw]
    rw [he] at h
    exact lt_of_mul_lt_mul_left ((word_bound l w hw).trans_lt h) (by positivity)
  have hb : s + (offset (i + 1) - offset i) > 64 → l[w + 1]!.val = 0 := by
    intro hc
    have hw' : w + 1 < l.length := by unfold w s offset at *; omega
    have hh := word_bound l (w + 1) hw'
    rw [getElem!_pos l (w + 1) hw']
    have hlt : 2 ^ offset i ≤ (2 ^ 64) ^ (w + 1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold w; omega)
    by_contra hn
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (by omega))) (hh.trans_lt (h.trans_le hlt))
  have hjoin : l[w]!.val ||| ((v <<< s) % 2 ^ 64) = v % 2 ^ (64 - s) * 2 ^ s + l[w]!.val := by
    have hp : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [Nat.shiftLeft_eq, hp, Nat.mul_mod_mul_right, Nat.or_comm,
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  have hhigh :
      (if s + (offset (i + 1) - offset i) > 64 then l[w + 1]!.val ||| (v >>> (64 - s))
        else l[w + 1]!.val) = l[w + 1]!.val + v / 2 ^ (64 - s) := by
    split
    · rename_i hc
      rw [hb hc, Nat.zero_or, Nat.zero_add, Nat.shiftRight_eq_div_pow]
    · rename_i hc
      have hv' := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : offset (i + 1) - offset i ≤ 64 - s))
      simp only [Nat.div_eq_of_lt hv', Nat.add_zero]
  rw [hjoin, hhigh, he, pow_succ (2 ^ 64 : Nat) w]
  have ht : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  have hsplit := Nat.mod_add_div v (2 ^ (64 - s))
  conv_rhs =>
    rhs
    rhs
    rw [← hsplit]
  rw [ht]
  ring

/-- Shared cut at bit 521 for reduction modulo the field and group order. -/
theorem high_low (x : Std.Array U64 9#usize) :
    let hi := x.val[8]!.val / 2 ^ 9
    let lo := wordsNat (x.val.set 8 (x.val[8]! &&& 511#u64))
    hi < 2 ^ 55 ∧ lo < 2 ^ 521 ∧ wordsNat x.val = lo + 2 ^ 521 * hi := by
  have h := wordsNat_set x.val 8 (x.val[8]! &&& 511#u64) (by simp)
  rw [← getElem!_pos, UScalar.val_and, show (511#u64).val = 2 ^ 9 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  have hw : x.val[8]!.val < 2 ^ 64 := x.val[8]!.hBounds
  have htop : wordsNat x.val / (2 ^ 64) ^ 8 = x.val[8]!.val := by
    unfold wordsNat
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop 8 (by decide) _ (fun _ hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact a.hBounds), ← List.map_drop, List.drop_eq_getElem_cons (show 8 < x.val.length by simp),
      List.drop_eq_nil_of_le (by simp)]
    simp only [List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
      Nat.mul_zero, Nat.add_zero, ← getElem!_pos]
  dsimp only
  omega

end rind.armv7.nist.P521
