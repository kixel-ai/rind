module
public import Rind.Armv7.Nist.P521.Scalar
public import Rind.Armv7.Nist.P521.Bits
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Folding the top 55 bits of a scalar modulo the order. After the first
pass the high word has 23 bits left. Each pass discards only zero carry. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 1152

/-- The shifted pass doesn't read the top limb of C. -/
private theorem prefix_complement (c : Limbs521) (hc : eval521 c = complement)
    (s : Nat) (hs : s < 2) : limbPrefix c.val (18 - s) = complement := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · exact (entire c).trans hc
  · have h := (entire c).trans hc
    rw [limbPrefix_succ _ 17 (by simp)] at h
    have hb : complement < B ^ 17 := by unfold complement B n521; decide
    change limbPrefix c.val 17 = _
    unfold B at hb
    omega

/-- A single shifted multiply-add pass. The carry contributes at the next
output position, one word above the corresponding input digit for s = 1. -/
private def Pass (r c : Limbs521) (s d : Nat) (a : Limbs521) (i k : Nat) : Prop :=
  k < B ∧ eval521 a + B ^ i * k = eval521 r + B ^ s * d * limbPrefix c.val (i - s)

private theorem Pass.next {r c a : Limbs521} {s d i k : Nat} (hp : Pass r c s d a i k)
    (hi : s ≤ i) (hi' : i < 18) (j : Usize) (hj : j.val = i)
    (v : U32) (k' : Nat) (hk' : k' < B)
    (hv : v.val + B * k' = a.val[i]!.val + d * c.val[i - s]!.val + k) :
    Pass r c s d (a.set j v) (i + 1) k' := by
  obtain ⟨-, hp⟩ := hp
  refine ⟨hk', ?_⟩
  have h := limbsNat_set a.val i v (by simp; omega)
  rw [← getElem!_pos] at h
  rw [eval521, Std.Array.set_val_eq, hj, pow_succ B i, show i + 1 - s = i - s + 1 by omega,
    limbPrefix_succ _ _ (by simp; omega), ← getElem!_pos, Nat.mul_add,
    show B ^ s * d * ((2 ^ 32) ^ (i - s) * c.val[i - s]!.val) =
        B ^ i * (d * c.val[i - s]!.val) by
      rw [show B ^ i = B ^ s * B ^ (i - s) by rw [← pow_add, Nat.add_sub_of_le hi]]
      unfold B
      ring]
  unfold eval521 B at hp ⊢
  unfold B at hv
  zify at h hp hv ⊢
  linear_combination h + hp + (2 ^ 32 : ℤ) ^ i * hv

private theorem Pass.finish {r c a : Limbs521} {s d k : Nat}
    (hp : Pass r c s d a 18 k) (hc : eval521 c = complement)
    (hr : eval521 r < 2 * n521) (hs : s < 2) (hd : d < B) :
    eval521 a = eval521 r + B ^ s * d * complement := by
  obtain ⟨-, h⟩ := hp
  rw [prefix_complement c hc _ hs] at h
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
    unfold B complement n521 at * <;> omega

/-- After s passes the low 32s bits of the high part have been folded in. -/
private def Folded (lo high s : Nat) (r : Limbs521) : Prop :=
  eval521 r = lo + high % B ^ s * complement

private theorem Folded.next {lo high s : Nat} {r a : Limbs521}
    (hp : Folded lo high s r)
    (he : eval521 a = eval521 r + B ^ s * (high / B ^ s % B) * complement) :
    Folded lo high (s + 1) a := by
  unfold Folded at *
  rw [he, hp, pow_succ B s, Nat.mod_mul]; ring

private theorem Folded.bound {lo high s : Nat} {r : Limbs521} (hp : Folded lo high s r)
    (hl : lo < 2 ^ 521) (hh : high < 2 ^ 55) : eval521 r < 2 * n521 := by
  rw [hp]
  exact fold_bound _ _ hl ((Nat.mod_le _ _).trans_lt hh)

private theorem pass_spec (r c : Limbs521) (s : Usize) (d : U32)
    (hc : eval521 c = complement) (hr : eval521 r < 2 * n521) (hs : s.val < 2) :
    p521.bignum_mod_n521_loop0_loop0 ⟨s, 18#usize⟩ r c s d 0#u64 ⦃ a =>
      eval521 a = eval521 r + B ^ s.val * d.val * complement ⦄ := by
  unfold p521.bignum_mod_n521_loop0_loop0
  apply loop.spec_decr_nat (fun q => 18 - q.1.start.val)
    (fun q => q.1.end.val = 18 ∧ s.val ≤ q.1.start.val ∧ q.1.start.val ≤ 18 ∧
      Pass r c s.val d.val q.2.1 q.1.start.val q.2.2.val)
  · rintro ⟨it, a, k⟩ ⟨he, hl, hu, hp⟩
    simp only at he hl hu hp ⊢
    unfold p521.bignum_mod_n521_loop0_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨v, hv⟩
      step as ⟨j, hj⟩
      step as ⟨u, hval⟩
      step with mul_add_spec v d u k hp.1 as ⟨t, ht⟩
      simp only [lift, bind_ok]
      step as ⟨a', ha'⟩
      step with halves t as ⟨k', hk', heq⟩
      rw [ht, hv, hval, ← getElem!_pos, ← getElem!_pos, hj] at heq
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [ha', hst]
      exact hp.next hl (by omega) it.start rfl _ _ hk' heq
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 18 by omega] at hp
      exact (WP.spec_ok _).mpr (hp.finish hc hr hs d.hBounds)
  · simp [Pass, limbPrefix, B]; omega

private theorem fold_spec (r c : Limbs521) (high : U64)
    (hc : eval521 c = complement) (hr : eval521 r < 2 ^ 521) (hh : high.val < 2 ^ 55) :
    p521.bignum_mod_n521_loop0 ⟨0#usize, 2#usize⟩ high r c ⦃ a =>
      eval521 a = eval521 r + high.val * complement ⦄ := by
  unfold p521.bignum_mod_n521_loop0
  apply loop.spec_decr_nat (fun q => 2 - q.1.start.val)
    (fun q => q.1.end.val = 2 ∧ q.1.start.val ≤ 2 ∧ Folded (eval521 r) high.val q.1.start.val q.2)
  · rintro ⟨it, a⟩ ⟨he, hu, hp⟩
    simp only at he hu hp ⊢
    unfold p521.bignum_mod_n521_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [lift, bind_ok, limbs_eq]
      have hbits : (UScalar.cast .Usize core.num.U32.BITS).val = 32 := by simp
      step as ⟨b, hb⟩
      step as ⟨v, hv, _⟩
      step with pass_spec a c it.start (UScalar.cast .U32 v) hc (hp.bound hr hh) (by omega) as ⟨a', ha'⟩
      rw [UScalar.cast_val_eq, UScalarTy.numBits, hv, Nat.shiftRight_eq_div_pow, hb, hbits,
        Nat.pow_mul] at ha'
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [hst]
      exact hp.next ha'
    · obtain ⟨rfl, -⟩ := ho
      unfold Folded at hp
      rw [show it.start.val = 2 by omega, Nat.mod_eq_of_lt (by unfold B; omega)] at hp
      exact (WP.spec_ok _).mpr hp
  · simp [Folded, Nat.mod_one]

@[step]
theorem bignum_mod_n521_spec (z x : Words) :
    p521.bignum_mod_n521 z x ⦃ r => wordsNat r.val = wordsNat x.val % n521 ⦄ := by
  unfold p521.bignum_mod_n521
  obtain ⟨hh, hl, hx⟩ := high_low x
  step as ⟨v, hv⟩
  step as ⟨h, he, _⟩
  have eh : h.val = x.val[8]!.val / 2 ^ 9 := by
    rw [he, Nat.shiftRight_eq_div_pow, hv, ← getElem!_pos]
  simp only [lift, bind_ok]
  step as ⟨l, he'⟩
  step with split_spec l as ⟨a, ha⟩
  step with split_spec p521.C as ⟨c, hc⟩
  rw [show wordsNat p521.C.val = complement by unfold p521.C; rfl] at hc
  rw [he', Std.Array.set_val_eq, show (8#usize).val = 8 by rfl, hv, ← getElem!_pos] at ha
  rw [← ha] at hl hx
  rw [← eh] at hh hx
  simp only [show 64#u32 / core.num.U32.BITS = ok 2#u32 from rfl,
    show UScalar.cast .Usize 2#u32 = 2#usize by apply UScalar.eq_of_val_eq; simp, bind_ok]
  step with fold_spec a c h hc hl hh as ⟨f, hf⟩
  step with subtract_spec f (by rw [hf]; exact fold_bound _ _ hl hh) as ⟨s, hs⟩
  step with join_spec s as ⟨u, hu⟩
  rw [hu, hs, hf, fold_order, ← hx]

end rind.armv7.nist.P521
