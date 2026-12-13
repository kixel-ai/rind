module
public import Rind.Armv7.Nist.Wide
public import Rind.Armv7.Nist.Sub
public import Rind.Armv7.Naf
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Squaring forms the strictly upper triangle of the product matrix,
doubles it from high to low, then adds the diagonal from low to high. -/

namespace rind.armv7.nist
open low.generic.limb32

private abbrev Wide := Std.Array U32 16#usize
private abbrev B : Nat := 2 ^ 32

private theorem tail_digit (x : Limbs) (j : Nat) (hj : j < 8) :
    limbsNat (x.val.drop j) = x.val[j]!.val + B * limbsNat (x.val.drop (j + 1)) := by
  have h : j < x.val.length := by simp [hj]
  rw [List.drop_eq_getElem_cons h, getElem!_pos x.val j h]
  rfl

private def diagonal (x : Limbs) : Nat → Nat
  | 0 => 0
  | i + 1 => diagonal x i + (B ^ i * x.val[i]!.val) ^ 2

-- The unfinished square is the square of the suffix. Each row peels off
-- its first digit, leaving the diagonal square for the last loop.
private def triangle (x : Limbs) (t : Wide) (i : Nat) : Prop :=
  2 * limbsNat t.val + diagonal x i + (B ^ i * limbsNat (x.val.drop i)) ^ 2 = eval256 x ^ 2 ∧
  t.val.drop (i + 8) = List.replicate (8 - i) 0#u32

private theorem row_loop (i j : Usize) (x : Limbs) (t : Wide) (hi : i.val < 7)
    (hj : j.val = i.val + 1) :
    p256_mul.sqr_row_loop i { start := j, «end» := 8#usize } t x 0#u32 ⦃ r =>
      limbsNat r.1.val + B ^ (i.val + 8) * r.2.val =
        limbsNat t.val + B ^ (i.val + j.val) * x.val[i.val]!.val * limbsNat (x.val.drop j.val) ∧
      r.1.val.drop (i.val + 8) = t.val.drop (i.val + 8) ⦄ := by
  unfold p256_mul.sqr_row_loop
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧
      limbsNat q.2.1.val + B ^ (i.val + q.1.start.val) *
        (q.2.2.val + x.val[i.val]!.val * limbsNat (x.val.drop q.1.start.val)) =
        limbsNat t.val + B ^ (i.val + j.val) * x.val[i.val]!.val * limbsNat (x.val.drop j.val) ∧
      q.2.1.val.drop (i.val + 8) = t.val.drop (i.val + 8))
  · rintro ⟨it, acc, c⟩ ⟨he, hs, hp, hd⟩
    simp only at he hs hp hd ⊢
    unfold p256_mul.sqr_row_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      step as ⟨d, hd'⟩
      step as ⟨v, c', hm⟩
      step as ⟨acc', hw⟩
      refine ⟨by rw [he', he], by omega, ?_, ?_, by omega⟩
      · rw [hw, Std.Array.set_val_eq, hst, ← Nat.add_assoc, ← hk, pow_succ]
        rw [tail_digit x _ (by omega), ← hk] at hp
        rw [ha, hb, hd', ← getElem!_pos, ← getElem!_pos x.val] at hm
        have hset := limbsNat_set acc.val k.val v (by simp; omega)
        unfold B at hp ⊢
        zify at hset hm hp ⊢
        linear_combination hset + hp + (2 ^ 32 : ℤ) ^ k.val * hm
      · rw [hw, Std.Array.set_val_eq, List.drop_set_of_lt (by omega), hd]
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 8 by omega, List.drop_eq_nil_of_le (by simp)] at hp
      simpa [WP.spec_ok, show limbsNat [] = 0 by rfl] using And.intro hp hd
  · refine ⟨rfl, by simp; omega, ?_, rfl⟩
    simp [mul_assoc]

@[step]
private theorem sqr_row_spec (i : Usize) (t : Wide) (x : Limbs)
    (hi : i.val < 7) (ht : triangle x t i.val) :
    p256_mul.sqr_row i t x ⦃ r => triangle x r (i.val + 1) ⦄ := by
  unfold p256_mul.sqr_row
  step as ⟨j, hj⟩
  step with row_loop i j x t hi hj as ⟨acc, c, hp, hd⟩
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  obtain ⟨ht, hz⟩ := ht
  have hlen : i.val + 8 < acc.val.length := by simp; omega
  rw [hz, show 8 - i.val = (8 - (i.val + 1)) + 1 by omega, List.replicate_succ,
    List.drop_eq_getElem_cons hlen, List.cons.injEq] at hd
  unfold triangle
  rw [hr, Std.Array.set_val_eq, hk]
  constructor
  · have hs := limbsNat_set acc.val (i.val + 8) c hlen
    rw [hd.1] at hs
    simp at hs
    rw [hj, pow_add B i.val (i.val + 1), pow_succ B i.val] at hp
    rw [tail_digit x _ (by omega)] at ht
    rw [diagonal, pow_succ B i.val, hs.trans hp, ← ht]
    ring
  · rw [List.drop_set_of_lt (by omega), show i.val + 1 + 8 = i.val + 8 + 1 by omega]
    exact hd.2

private theorem double_digit (a b : BitVec 32) :
    ((a <<< (1 : Nat)) ||| (b >>> (31 : Nat))).toNat + B * (a.toNat / 2 ^ 31) =
      2 * a.toNat + b.toNat / 2 ^ 31 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb := b.isLt
  have h : a.toNat <<< 1 % 2 ^ 32 = (a.toNat % 2 ^ 31) <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [h, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  unfold B
  omega

-- The low j words still need doubling. The high part already includes
-- the bit that crosses the boundary from word j - 1.
private def doubling (t a : Wide) (j : Nat) : Prop :=
  limbsNat a.val + limbPrefix a.val j + B ^ 16 * (t.val[15]!.val / 2 ^ 31) =
    2 * limbsNat t.val + B ^ j * (a.val[j - 1]!.val / 2 ^ 31)

private theorem double_step (t a : Wide) (k : Nat) (v : U32) (hk : 1 ≤ k) (hk' : k < 16)
    (h : doubling t a (k + 1))
    (hv : v.val + B * (a.val[k]!.val / 2 ^ 31) = 2 * a.val[k]!.val + a.val[k - 1]!.val / 2 ^ 31)
    (r : Wide) (hr : r.val = a.val.set k v) : doubling t r k := by
  have hklt : k < a.val.length := by simp [hk']
  have hs := limbsNat_set a.val k v hklt
  unfold doubling at h ⊢
  rw [Nat.add_sub_cancel, limbPrefix_succ _ _ hklt, ← getElem!_pos a.val k hklt, pow_succ B k] at h
  rw [← getElem!_pos a.val k hklt] at hs
  have hp : limbPrefix r.val k = limbPrefix a.val k := by
    rw [hr, limbPrefix, List.take_set_of_le (by omega)]
    rfl
  rw [hp, hr, getElem!_pos _ (k - 1) (by simp; omega), List.getElem_set_ne (by omega),
    ← getElem!_pos]
  unfold B at h hv ⊢
  zify at h hs hv ⊢
  linear_combination hs + h + (2 ^ 32 : ℤ) ^ k * hv

private theorem double_loop (t : Wide) :
    p256_mul.sqr_wide_loop0 ⟨⟨1#usize, 16#usize⟩⟩ t ⦃ r => doubling t r 1 ⦄ := by
  unfold p256_mul.sqr_wide_loop0
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 1 ∧ 1 ≤ q.1.iter.end.val ∧ q.1.iter.end.val ≤ 16 ∧
      doubling t q.2 q.1.iter.end.val)
  · rintro ⟨it, a⟩ ⟨hl, he, hu, h⟩
    simp only at hl he hu h ⊢
    unfold p256_mul.sqr_wide_loop0.body
    step with Naf.rev_next_spec it as ⟨o, it', hs, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hk⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step as ⟨l, _, hl'⟩
      step as ⟨k', hk'⟩
      step as ⟨y, hy⟩
      step as ⟨u, _, hu'⟩
      simp only [lift, bind_ok]
      step as ⟨r, hr⟩
      refine ⟨by rw [hs, hl], by omega, by omega, ?_, by omega⟩
      rw [← hk] at h
      apply double_step t a _ (l ||| u) (by omega) (by omega) h _ r (by rw [hr, Std.Array.set_val_eq])
      rw [← UScalar.bv_toNat, UScalar.bv_or, hl', hu']
      simpa only [UScalar.bv_toNat, hx, hy, ← getElem!_pos, hk'] using double_digit x.bv y.bv
    · subst ho
      rw [show it.iter.end.val = 1 by omega] at h
      exact (WP.spec_ok _).mpr h
  · refine ⟨rfl, by simp, by simp, ?_⟩
    change doubling t t 16
    unfold doubling limbPrefix
    rw [List.take_of_length_le (by simp)]
    change limbsNat t.val + limbsNat t.val + _ = _
    rw [two_mul]

private theorem finish_double (t a r : Wide) (x v : U32) (h : doubling t a 1)
    (hx : x = a.val[0]!) (hv : v.bv = x.bv <<< (1 : Nat))
    (hr : r.val = a.val.set 0 v) :
    limbsNat r.val + B ^ 16 * (t.val[15]!.val / 2 ^ 31) = 2 * limbsNat t.val := by
  have h0 : 0 < a.val.length := by simp
  have hs := limbsNat_set a.val 0 v h0
  have hd := double_digit x.bv 0#32
  rw [show 0#32 >>> (31 : Nat) = 0#32 by rfl, BitVec.or_zero, ← hv,
    UScalar.bv_toNat, UScalar.bv_toNat, hx] at hd
  unfold doubling at h
  rw [limbPrefix_succ a.val 0 h0, ← getElem!_pos a.val 0 h0] at h
  rw [← getElem!_pos a.val 0 h0] at hs
  rw [hr]
  simp only [show limbPrefix a.val 0 = 0 by rfl, B, pow_zero, pow_one, one_mul,
    zero_add, Nat.sub_self, BitVec.toNat_zero] at h hs hd ⊢
  omega

private theorem diag_loop (x : Limbs) (t : Wide) :
    p256_mul.sqr_wide_loop1 ⟨⟨x.to_slice, 0⟩, 0#usize⟩ t 0#u32 ⦃ r =>
      ∃ c : Nat, limbsNat r.val + B ^ 16 * c = limbsNat t.val + diagonal x 8 ⦄ := by
  unfold p256_mul.sqr_wide_loop1
  apply loop.spec_decr_nat (fun q => 8 - q.1.count.val)
    (fun q => q.1.iter.slice.val = x.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 8 ∧
      limbsNat q.2.1.val + B ^ (2 * q.1.count.val) * q.2.2.val =
        limbsNat t.val + diagonal x q.1.count.val)
  · rintro ⟨it, a, c⟩ ⟨hv, hj, hk, hp⟩
    simp only at hv hj hk hp ⊢
    unfold p256_mul.sqr_wide_loop1.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hl : it.iter.slice.len.val = 8 := by simp [Slice.len, hv]
    split
    · rename_i hlt
      have hk' : it.count.val < 8 := by omega
      step as ⟨next, hn⟩
      step as ⟨i, hi⟩
      step as ⟨l, hl'⟩
      step as ⟨lo, cy, hm⟩
      step as ⟨a', ha'⟩
      step as ⟨j, hje⟩
      step as ⟨u, hu⟩
      step as ⟨high, c', hsum⟩
      step as ⟨j', hj'⟩
      step as ⟨r, hr⟩
      have hget : it.iter.slice[it.iter.i] = x.val[it.count.val]! := by
        rw [getElem!_pos x.val it.count.val (by simp; omega)]
        change it.iter.slice.val[it.iter.i] = _
        simp only [hv, hj]
      refine ⟨hv, by omega, by omega, ?_, by omega⟩
      rw [hget, hl'] at hm
      have ej : j = j' := by scalar_tac
      subst j
      rw [hu] at hsum
      have hs1 := limbsNat_set a.val i.val lo (by simp; omega)
      have hs2 := limbsNat_set a'.val j'.val high (by simp; omega)
      rw [← Std.Array.set_val_eq, ← ha'] at hs1
      rw [← Std.Array.set_val_eq, ← hr] at hs2
      rw [← getElem!_pos a'.val, hj', pow_succ] at hs2
      rw [← getElem!_pos a'.val, hj'] at hsum
      rw [hn, diagonal, show 2 * (it.count.val + 1) = i.val + 1 + 1 by omega,
        pow_succ B (i.val + 1), pow_succ B i.val, mul_pow, ← pow_mul B it.count.val 2,
        Nat.mul_comm it.count.val 2, ← hi]
      rw [← hi] at hp

      unfold B at hp ⊢
      zify at hs1 hs2 hp hsum hm ⊢
      linear_combination hp + hs1 + hs2 + (2 ^ 32 : ℤ) ^ i.val * (hm + 2 ^ 32 * hsum)
    · have he : it.count.val = 8 := by omega
      rw [he] at hp
      simp [WP.spec_ok]
      exact ⟨c.val, hp⟩
  · simp [diagonal]

private theorem triangle_done (x : Limbs) (a : Wide) (h : triangle x a 7) :
    2 * limbsNat a.val + diagonal x 8 = eval256 x ^ 2 := by
  have he := h.1
  rw [tail_digit x 7 (by decide), List.drop_eq_nil_of_le (by simp),
    show limbsNat [] = 0 by rfl, Nat.mul_zero, Nat.add_zero] at he
  rw [← he, diagonal, Nat.add_assoc]

/-- The high bit discarded by doubling and the final carry are both zero:
even together the partial sums cannot exceed the full 512-bit square. -/
@[step]
theorem sqr_wide_spec (x : Limbs) :
    p256_mul.sqr_wide x ⦃ r => limbsNat r.val = eval256 x ^ 2 ⦄ := by
  have h0 : triangle x (Array.repeat 16#usize 0#u32) 0 := by
    refine ⟨?_, rfl⟩
    rw [show limbsNat (Array.repeat 16#usize 0#u32).val = 0 by rfl]
    simp [diagonal, limbsNat, eval256]
  unfold p256_mul.sqr_wide
  step as ⟨t1, h1⟩
  step as ⟨t2, h2⟩
  step as ⟨t3, h3⟩
  step as ⟨t4, h4⟩
  step as ⟨t5, h5⟩
  step as ⟨t6, h6⟩
  step as ⟨t7, h7⟩
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  step with double_loop t7 as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨v, _, hv⟩
  step as ⟨r, hr⟩
  have hd := finish_double t7 a r u v ha (by rw [hu, ← getElem!_pos]) hv
    (by rw [hr, Std.Array.set_val_eq]; rfl)
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  apply WP.spec_mono (diag_loop x r)
  rintro result ⟨c, hc⟩
  have ht := triangle_done x t7 h7
  have hx : eval256 x ^ 2 < (2 ^ 256) ^ 2 := Nat.pow_lt_pow_left (eval256_lt x) (by decide)
  unfold B at hc hd
  omega

end rind.armv7.nist
