module
public import Rind.Armv7.Nist.P521.Scalar
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! A multiply-add updates one column of the value and moves its carry
to the next. The row invariant counts that carry at its own weight. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

abbrev Acc := Std.Array U32 20#usize

theorem prefix_set (l : List U32) (i j : Nat) (v : U32) (h : i < j) (hj : j ≤ l.length) :
    limbPrefix (l.set i v) j + B ^ i * (l[i]'(by omega)).val =
      limbPrefix l j + B ^ i * v.val := by
  rw [limbPrefix, List.take_set, limbPrefix]
  have hs := limbsNat_set (l.take j) i v (by simp; omega)
  rw [List.getElem_take] at hs
  exact hs

/-- One row of the product phase. The last two slots are left untouched.
On 32-bit limbs even the intermediate sum fits into the first eighteen. -/
theorem product_row (t : Acc) (x : Limbs521) (d : U32)
    (ht : limbPrefix t.val 18 < 2 * n521) (hx : eval521 x < n521) :
    p521.mont_mul_loop0_loop0 ⟨0#usize, 18#usize⟩ x t d 0#u64 ⦃ r =>
      limbPrefix r.1.val 18 = limbPrefix t.val 18 + eval521 x * d.val ∧
      r.2.val = 0 ∧ r.1.val[18]! = t.val[18]! ⦄ := by
  unfold p521.mont_mul_loop0_loop0
  apply loop.spec_decr_nat (fun q => 18 - q.1.start.val)
    (fun q => q.1.end.val = 18 ∧ q.1.start.val ≤ 18 ∧ q.2.2.val < B ∧
      q.2.1.val[18]! = t.val[18]! ∧
      limbPrefix q.2.1.val 18 + B ^ q.1.start.val * q.2.2.val =
        limbPrefix t.val 18 + limbPrefix x.val q.1.start.val * d.val)
  · rintro ⟨it, a, c⟩ ⟨he, hi, hc, hu, hp⟩
    simp only at he hi hc hu hp ⊢
    unfold p521.mont_mul_loop0_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨v, hv⟩
      step as ⟨u, hu'⟩
      step with mul_add_spec v u d c hc as ⟨s, hs⟩
      simp only [lift, bind_ok]
      step as ⟨r, hr⟩
      step with halves s as ⟨c', hc', hs'⟩
      refine ⟨by rw [he', he], by omega, hc', ?_, ?_, by omega⟩
      · rw [hr, Std.Array.set_val_eq, getElem!_pos _ _ (by simp), List.getElem_set,
          ite_eq_right (by omega), ← getElem!_pos, hu]
      · have h := prefix_set a.val it.start.val 18 (UScalar.cast .U32 s) (by omega) (by simp)
        rw [hs, hv, hu'] at hs'
        rw [hr, Std.Array.set_val_eq, hst, pow_succ B it.start.val, limbPrefix_succ x.val it.start.val (by simp; omega)]
        unfold B at h hp ⊢
        zify at h hp hs' ⊢
        linear_combination h + hp + (2 ^ 32 : ℤ) ^ it.start.val * hs'
    · obtain ⟨rfl, -⟩ := ho
      have hd : d.val < B := d.hBounds
      have hm := Nat.mul_le_mul hx.le hd.le
      rw [show it.start.val = 18 by omega, entire x] at hp
      rw [WP.spec_ok]
      dsimp only
      exact ⟨by unfold n521 B at *; omega, by unfold n521 B at *; omega, hu⟩
  · simp [limbPrefix, B]

/-- The reduction recurrence writes one slot lower than it reads. The
low, canceled digit is omitted, so the partial result is weighted by B. -/
def Cancels (t : Acc) (n : Limbs521) (m : U32) (a : Acc) (i c : Nat) : Prop :=
  c < B ∧ B * limbPrefix a.val (i - 1) + B ^ i * c =
    limbPrefix t.val i + m.val * limbPrefix n.val i

theorem Cancels.next {t a : Acc} {n : Limbs521} {m : U32} {i c : Nat} (hp : Cancels t n m a i c)
    (hi : 1 ≤ i) (hi' : i < 18) (v : U32) (c' : Nat) (hc : c' < B)
    (hs : v.val + B * c' = t.val[i]!.val + m.val * n.val[i]!.val + c) (j : Usize) (hj : j.val = i - 1) :
    Cancels t n m (a.set j v) (i + 1) c' := by
  obtain ⟨-, hp⟩ := hp
  refine ⟨hc, ?_⟩
  have h := extend_set a.val (i - 1) v (by simp; omega)
  rw [Nat.sub_add_cancel hi] at h
  rw [Std.Array.set_val_eq, hj, Nat.add_sub_cancel, h, limbPrefix_succ t.val i (by simp; omega),
    limbPrefix_succ n.val i (by simp; omega), ← getElem!_pos, ← getElem!_pos, pow_succ B i]
  have he : B * B ^ (i - 1) = B ^ i := by rw [← pow_succ', Nat.sub_add_cancel hi]
  unfold B at he hp hs ⊢
  zify at hp hs he ⊢
  linear_combination hp + (2 ^ 32 : ℤ) ^ i * hs + v.val * he

theorem cancel_first (t : Acc) (n : Limbs521) (hn : eval521 n = n521)
    (m : U32) (hm : m.val = t.val[0]!.val * 2041157063 % B) :
    B ∣ t.val[0]!.val + m.val * n.val[0]!.val := by
  have h : n.val[0]!.val = n521 % B := by
    rw [← hn]
    have h0 : n.val[0]!.val < B := n.val[0]!.hBounds
    conv_rhs =>
      rw [eval521, limbsNat, ← (List.drop_zero (l := n.val)), List.drop_eq_getElem_cons (show 0 < n.val.length by simp),
        List.map_cons, Nat.ofDigits_cons, ← getElem!_pos]
    unfold B at *
    omega
  have ht : t.val[0]!.val < B := t.val[0]!.hBounds
  have hc := low_cancel t.val[0]!.val
  rw [Nat.mod_eq_of_lt ht, ← hm] at hc
  rw [h, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  exact Nat.dvd_iff_mod_eq_zero.mp hc

theorem Cancels.first (t : Acc) (n : Limbs521) (hn : eval521 n = n521)
    (m : U32) (hm : m.val = t.val[0]!.val * 2041157063 % B)
    (s c : U64) (hs : s.val = t.val[0]!.val + m.val * n.val[0]!.val)
    (hc : c.val < B) (he : (UScalar.cast .U32 s).val + B * c.val = s.val) :
    Cancels t n m (Array.repeat 20#usize 0#u32) 1 c.val := by
  have hd := cancel_first t n hn m hm
  rw [← hs, Nat.dvd_iff_mod_eq_zero] at hd
  rw [UScalar.cast_val_eq, UScalarTy.numBits, hd, Nat.zero_add] at he
  refine ⟨hc, ?_⟩
  rw [limbPrefix_succ t.val 0 (by simp), limbPrefix_succ n.val 0 (by simp),
    ← getElem!_pos, ← getElem!_pos, pow_one, he, hs]
  simp [limbPrefix]

theorem Cancels.finish {t a : Acc} {n : Limbs521} {m : U32} {c : U64}
    (hp : Cancels t n m a 18 c.val) (hn : eval521 n = n521) :
    B * limbPrefix (a.set 17#usize (UScalar.cast .U32 c)).val 18 =
      limbPrefix t.val 18 + m.val * n521 := by
  obtain ⟨hc, he⟩ := hp
  rw [entire n, hn] at he
  rw [Std.Array.set_val_eq, show (17#usize).val = 17 from rfl,
    extend_set _ 17 _ (by simp), UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt hc,
    Nat.mul_add, ← Nat.mul_assoc]
  exact he

/-- Each iteration consumes a digit of both inputs while producing the
preceding output digit. The first digit was handled by Cancels.first. -/
theorem cancel_row (t : Acc) (n : Limbs521) (m : U32) (c : U64)
    (hc : Cancels t n m (Array.repeat 20#usize 0#u32) 1 c.val) :
    p521.cancel_low_loop ⟨1#usize, 18#usize⟩ t n (Array.repeat 20#usize 0#u32) m c
      ⦃ r => Cancels t n m r.1 18 r.2.val ⦄ := by
  unfold p521.cancel_low_loop
  apply loop.spec_decr_nat (fun q => 18 - q.1.start.val)
    (fun q => q.1.end.val = 18 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 18 ∧
      Cancels t n m q.2.1 q.1.start.val q.2.2.val)
  · rintro ⟨it, a, k⟩ ⟨he, hl, hu, hp⟩
    simp only at he hl hu hp ⊢
    unfold p521.cancel_low_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with mul_add_spec x m y k hp.1 as ⟨s, hs⟩
      simp only [lift, bind_ok]
      step as ⟨j, hj⟩
      step as ⟨r, hr⟩
      step with halves s as ⟨k', hk', heq⟩
      rw [hs, hx, hy, ← getElem!_pos, ← getElem!_pos] at heq
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [hr, hst]
      exact hp.next hl (by omega) _ _ hk' heq j hj
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 18 by omega] at hp
      exact (WP.spec_ok _).mpr hp
  · exact ⟨rfl, le_rfl, by simp, hc⟩

end rind.armv7.nist.P521
