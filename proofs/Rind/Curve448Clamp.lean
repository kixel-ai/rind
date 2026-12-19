module
public import Rind.Curve448
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std
set_option exponentiation.threshold 1024

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace rind.spec
namespace curve448

theorem leNat_nil : leNat [] = 0 := rfl

theorem leNat_cons (b : U8) (bs : List U8) : leNat (b :: bs) = b.val + 256 * leNat bs := by
  simp [leNat, Nat.ofDigits]

theorem leNat_append (a b : List U8) :
    leNat (a ++ b) = leNat a + 2 ^ (8 * a.length) * leNat b := by
  induction a with
  | nil => simp [leNat_nil]
  | cons x xs ih =>
    simp only [List.cons_append, leNat_cons, ih, List.length_cons]
    have : 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    rw [this]; ring

theorem leNat_lt (bs : List U8) : leNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [leNat_nil]
  | cons x xs ih =>
    rw [leNat_cons, List.length_cons]
    have hx := x.hBounds; simp only [UScalarTy.numBits] at hx
    have : 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    rw [this]; nlinarith

theorem leNat_replicate_zero (n : Nat) : leNat (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, leNat_cons, ih]; rfl

end curve448
open curve448

private theorem leNat_take_56_drop_1 (bs : List U8) (hlen : bs.length = 56) :
    leNat bs = bs[0]!.val + 256 * leNat (bs.drop 1 |>.take 54) + 256 ^ 55 * bs[55]!.val := by
  have hsp : bs = [bs[0]!] ++ (bs.drop 1 |>.take 54) ++ [bs[55]!] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi56 : i < 56 := by omega
    by_cases h0 : i = 0
    · subst h0
      simp [getElem!_pos bs 0 (by omega)]
    · by_cases h55 : i = 55
      · subst h55
        have hlen1 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
        exact (getElem!_pos bs 55 (by omega)).symm
      · have hlen1 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
        rw [List.getElem_append_left (by omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, List.getElem_take, List.getElem_drop]
        congr 1; omega
  conv_lhs => rw [hsp]
  rw [leNat_append, leNat_append, leNat_cons, leNat_nil, leNat_cons, leNat_nil]
  have h1 : ([bs[0]!] : List U8).length = 1 := rfl
  have h55 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
  rw [h1, h55]
  norm_num

private theorem leNat_set_0_55 (bs : List U8) (hlen : bs.length = 56) (b0 b55 : U8) :
    leNat ((bs.set 0 b0).set 55 b55) =
      b0.val + 256 * leNat (bs.drop 1 |>.take 54) + 256 ^ 55 * b55.val := by
  set bs' := (bs.set 0 b0).set 55 b55
  have hlen' : bs'.length = 56 := by simp [bs', hlen]
  rw [leNat_take_56_drop_1 bs' hlen']
  have h0 : bs'[0]! = b0 := by
    rw [getElem!_pos bs' 0 (by omega)]
    simp [bs', List.getElem_set_ne, List.getElem_set_self]
  have h55 : bs'[55]! = b55 := by
    rw [getElem!_pos bs' 55 (by omega)]
    simp [bs', List.getElem_set_self]
  have hmid : (bs'.drop 1 |>.take 54) = (bs.drop 1 |>.take 54) := by
    apply List.ext_getElem (by simp [hlen, hlen'])
    intro i hi1 hi2
    have hi54 : i < 54 := by simp [hlen'] at hi1; exact hi1
    simp only [bs', List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  rw [h0, h55, hmid]

private theorem u8_and_252_val (x : U8) : (x &&& 252#u8).val = x.val / 4 * 4 := by
  have h : ∀ n : Fin 256, (n.val &&& 252) = n.val / 4 * 4 := by decide
  simpa [UScalar.val_and] using h ⟨x.val, x.hBounds⟩

private theorem u8_or_128_val (x : U8) : (x ||| 128#u8).val = 128 + x.val % 128 := by
  have h : ∀ n : Fin 256, (n.val ||| 128) = 128 + n.val % 128 := by decide
  simpa [UScalar.val_or] using h ⟨x.val, x.hBounds⟩

/-- RFC 7748 and RFC 8032 clear the same two low bits and set bit 447. -/
theorem clamp_bytes56_leNat (scalar : Array U8 56#usize) :
    let b0 := scalar.val[0]! &&& 252#u8
    let b55 := scalar.val[55]! ||| 128#u8
    leNat ((scalar.val.set 0 b0).set 55 b55) = curve448Clamp (leNat scalar.val) := by
  intro b0 b55
  have hlen : scalar.val.length = 56 := scalar.property
  rw [leNat_set_0_55 scalar.val hlen b0 b55, leNat_take_56_drop_1 scalar.val hlen]
  unfold curve448Clamp
  have hb0 : b0.val = scalar.val[0]!.val / 4 * 4 := u8_and_252_val _
  have hb55 : b55.val = 128 + scalar.val[55]!.val % 128 := u8_or_128_val _
  rw [hb0, hb55]
  have hmid_lt : leNat (scalar.val.drop 1 |>.take 54) < 2 ^ 432 := by
    simpa [show (scalar.val.drop 1 |>.take 54).length = 54 by simp [hlen]] using
      leNat_lt (scalar.val.drop 1 |>.take 54)
  have hb0_lt : scalar.val[0]!.val < 256 := scalar.val[0]!.hBounds
  have h2_447 : (2 ^ 447 : Nat) = 256 ^ 55 * 128 := by norm_num
  set m := leNat (scalar.val.drop 1 |>.take 54)
  set a0 := scalar.val[0]!.val
  set a55 := scalar.val[55]!.val
  have hdecomp : a0 + 256 * m + 256 ^ 55 * a55 =
      (a0 + 256 * m + 256 ^ 55 * (a55 % 128)) + 2 ^ 447 * (a55 / 128) := by
    have hdm := Nat.div_add_mod a55 128
    rw [h2_447]; linarith
  have hrem_lt : a0 + 256 * m + 256 ^ 55 * (a55 % 128) < 2 ^ 447 := by
    have : a55 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have : (256 : Nat) * 2 ^ 432 = 256 ^ 55 := by norm_num
    rw [h2_447]; nlinarith
  have hmod : (a0 + 256 * m + 256 ^ 55 * a55) % 2 ^ 447 = a0 + 256 * m + 256 ^ 55 * (a55 % 128) := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod]
  have hdiv4 : (a0 + 256 * m + 256 ^ 55 * (a55 % 128)) / 4 =
      a0 / 4 + 64 * m + (256 ^ 55 / 4) * (a55 % 128) := by
    have h256 : (256 : Nat) ^ 55 = 4 * (256 ^ 55 / 4) := by norm_num
    have heq : a0 + 256 * m + 256 ^ 55 * (a55 % 128) =
        a0 + 4 * (64 * m + (256 ^ 55 / 4) * (a55 % 128)) := by
      rw [h256]; ring
    rw [heq, Nat.add_mul_div_left _ _ (by norm_num)]; omega
  rw [hdiv4, h2_447]
  have h256_4 : (256 ^ 55 / 4) * 4 = 256 ^ 55 := by norm_num
  linarith [show (a0 / 4 + 64 * m + 256 ^ 55 / 4 * (a55 % 128)) * 4 =
      a0 / 4 * 4 + 256 * m + 256 ^ 55 * (a55 % 128) by rw [← h256_4]; ring]

/-- The final conditional swap in RFC 7748 is the identity for a clamped scalar. -/
theorem curve448Clamp_low_bit (k : Nat) : (curve448Clamp k).testBit 0 = false := by
  rw [Nat.testBit_zero, curve448Clamp]
  simp [Nat.add_mod, Nat.mul_mod]

end rind.spec
