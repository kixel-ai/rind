module
public import Rind.Armv7.Nist.P521.Cut
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Subtract and conditionally restore the all-ones modulus before packing.
The two prefix invariants include the extra bit produced by a tight limb. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

abbrev limb (r : Fe521) (k : Nat) := r.val[k]!.val

private theorem limb_write (r : Fe521) (i : Usize) (v : U32) (hi : i.val < 19) :
    limb (r.set i v) i.val = v.val ∧
      ∀ k < 19, k ≠ i.val → limb (r.set i v) k = limb r k := by
  unfold limb
  rw [Std.Array.set_val_eq, getElem!_pos _ i.val (by simp; omega), List.getElem_set_self]
  refine ⟨rfl, fun k hk hn => ?_⟩
  rw [getElem!_pos _ k (by simp; omega), List.getElem_set, ite_eq_right (by omega), ← getElem!_pos]

private theorem sub_loop (x : Fe521) (hx : Tight x) :
    p521.words_loop0 ⟨0#usize, 19#usize⟩ x 0#u32 (Array.repeat 19#usize 0#u32) ⦃ r =>
      Subtracted (limb x) (limb r.2) 19 r.1.val ⦄ := by
  unfold p521.words_loop0
  apply loop.spec_decr_nat (fun q => 19 - q.1.start.val)
    (fun q => q.1.end.val = 19 ∧ q.1.start.val ≤ 19 ∧
      q.2.1 = x ∧ Subtracted (limb x) (limb q.2.2.2) q.1.start.val q.2.2.1.val)
  · rintro ⟨it, _, b, r⟩ ⟨he, hs, rfl, hr⟩
    simp only at he hs hr ⊢
    unfold p521.words_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hi : it.start.val < 19 := by omega
      have hw := width it.start.val
      step as ⟨j, hj⟩
      step with offset_spec j (by omega) as ⟨u, hu⟩
      rw [hj] at hu
      step with offset_spec it.start (by omega) as ⟨l, hl⟩
      step as ⟨w, hw'⟩
      · omega
      step with shift32 w (by omega) as ⟨power, hpow⟩
      have hpos : 0 < power.val := by rw [hpow]; exact Nat.two_pow_pos _
      step as ⟨m, hm⟩
      rw [hpow] at hm
      rw [hw', hu, hl, ← radix] at hm
      step as ⟨a, ha⟩
      step with sub_borrow_spec a m b hr.1 as ⟨d, b', hb', hd⟩
      simp only [lift, bind_ok]
      step as ⟨r', hr'⟩
      rw [ha, ← getElem!_pos, hm] at hd
      obtain ⟨hwrt, heq⟩ := limb_write r it.start (d &&& m) hi
      rw [UScalar.val_and, hm, radix, Nat.and_two_pow_sub_one_eq_mod, ← radix] at hwrt
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [hst, hr']
      exact hr.step (fun k hk => heq k (by omega) (by omega)) hb'
        (by rw [hwrt]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
        (by rw [hwrt]; exact borrow_digit _ _ _ _ _ (hx _ hi) hr.1 d.hBounds hd)
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 19 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · simp [Subtracted, digits, offset]

private abbrev restoreMask (b : U32) : U32 :=
  ⟨-(core.convert.num.FromU32U8.from (UScalar.cast .U8 b)).bv⟩

private theorem restoreMask_spec (b m : U32) (hb : b.val ≤ 1) :
    (m &&& restoreMask b).val = m.val * b.val := by
  have h : b = 0#u32 ∨ b = 1#u32 := by
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)
  rw [← UScalar.bv_toNat (m &&& restoreMask b), UScalar.bv_and]
  rcases h with rfl | rfl <;>
    simp [UScalar.cast_bv_eq, core.convert.num.FromU32U8.from_bv_eq]

private theorem restore_loop (d : Fe521) (b : U32) (hb : b.val ≤ 1)
    (hd : ∀ i < 19, limb d i < radix i) :
    p521.words_loop1 ⟨0#usize, 19#usize⟩ d (restoreMask b) 0#u32 ⦃ r =>
      ∃ c, Restored (limb d) (limb r) b.val 19 c ⦄ := by
  unfold p521.words_loop1
  apply loop.spec_decr_nat (fun q => 19 - q.1.start.val)
    (fun q => q.1.end.val = 19 ∧ q.1.start.val ≤ 19 ∧
      Restored (limb d) (limb q.2.1) b.val q.1.start.val q.2.2.val)
  · rintro ⟨it, r, c⟩ ⟨he, hs, hr⟩
    simp only at he hs hr ⊢
    unfold p521.words_loop1.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hi : it.start.val < 19 := by omega
      have hw := width it.start.val
      step as ⟨j, hj⟩
      step with offset_spec j (by omega) as ⟨u, hu⟩
      rw [hj] at hu
      step with offset_spec it.start (by omega) as ⟨l, hl⟩
      step as ⟨w, hw'⟩
      · omega
      step with shift32 w (by omega) as ⟨power, hpow⟩
      have hpos : 0 < power.val := by rw [hpow]; exact Nat.two_pow_pos _
      step as ⟨m, hm⟩
      rw [hpow] at hm
      rw [hw', hu, hl, ← radix] at hm
      step as ⟨a, ha⟩
      simp only [lift, bind_ok]
      let s := core.num.U32.wrapping_add
        (core.num.U32.wrapping_add a (m &&& restoreMask b)) c
      have hri : limb r it.start.val < radix it.start.val := by
        rw [hr.2.2.1 _ le_rfl hi]
        exact hd _ hi
      obtain ⟨hfit, hc, hp⟩ := carry_digit _ _ _ _ hri hb hr.1
      have hv : s.val = limb r it.start.val + (radix it.start.val - 1) * b.val + c.val := by
        simp only [s, core.num.U32.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits,
          restoreMask_spec b m hb, hm, ha, ← getElem!_pos, limb]
        unfold limb at hfit
        omega
      step as ⟨c', hc', _⟩
      · omega
      step as ⟨r', hr'⟩
      have hc'' : c'.val = s.val / radix it.start.val := by
        rw [hc', Nat.shiftRight_eq_div_pow, hw', hu, hl, radix]
      obtain ⟨hwrt, heq⟩ := limb_write r it.start (s &&& m) hi
      rw [UScalar.val_and, hm, radix, Nat.and_two_pow_sub_one_eq_mod, ← radix] at hwrt
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [hst, hr']
      apply hr.step heq hi
      · rwa [hc'', hv]
      · rw [hwrt]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · rw [hwrt, hc'', hv]; exact hp
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 19 by omega] at hr
      exact (WP.spec_ok _).mpr ⟨_, hr⟩
  · simp [Restored, digits, offset]

theorem normalize {x d r : Fe521} {b c : Nat} (hx : Tight x)
    (hd : Subtracted (limb x) (limb d) 19 b) (hr : Restored (limb d) (limb r) b 19 c) :
    digits (limb r) 19 = (value x).val := by
  rw [value, ZMod.val_natCast]
  change _ = digits (limb x) 19 % p521
  obtain ⟨hb, hd, hs⟩ := hd
  obtain ⟨hc, hr, _, ha⟩ := hr
  have hd' := digits_bound _ _ hd
  have hr' := digits_bound _ _ hr
  rw [show offset 19 = 521 by decide] at hs ha hd' hr'
  exact reduced _ _ _ b c (tight_bound (limb x) hx) hd' hr' hb hc
    (by unfold p521; omega) (by unfold p521; omega)


private theorem pack_loop (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
    (r : Fe521) (ht : it.iter.slice.val = r.val) (hi : it.iter.i = it.count.val) (hk : it.count.val = 0)
    (hr : ∀ i < 19, limb r i < radix i) :
    p521.words_loop2 it (Array.repeat 9#usize 0#u64) ⦃ z => wordsNat z.val = digits (limb r) 19 ⦄ := by
  unfold p521.words_loop2
  apply loop.spec_decr_nat (fun q => 19 - q.1.count.val)
    (fun q => q.1.iter.slice.val = r.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 19 ∧
      wordsNat q.2.val = digits (limb r) q.1.count.val)
  · rintro ⟨it, z⟩ ⟨ht, hi, hk, hz⟩
    simp only at ht hi hk hz ⊢
    unfold p521.words_loop2.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 19 := by simp [Slice.len, ht]
    split
    · rename_i hlt
      have hi' : it.count.val < 19 := by omega
      have hget : it.iter.slice[it.iter.i] = r.val[it.count.val]! := by
        rw [getElem!_pos _ _ (by simp; omega)]
        change it.iter.slice.val[it.iter.i] = _
        simp only [ht, hi]
      have ho : offset it.count.val ≤ 494 := by unfold offset; omega
      have hw := width it.count.val
      have hbound : wordsNat z.val < 2 ^ offset it.count.val := by
        rw [hz]; exact digits_bound _ _ (fun k hk => hr k (by omega))
      have hjoin := join_digit z.val _ _ hi' z.property hbound (hr _ hi')
      dsimp only at hjoin
      step as ⟨next, hn⟩
      step with offset_spec it.count (by omega) as ⟨start, hstart⟩
      step as ⟨k, hk'⟩
      step as ⟨s, hs⟩
      simp only [lift, bind_ok]
      step as ⟨lo, hlo, _⟩
      step as ⟨a, ha⟩
      step as ⟨_, back, _, hback⟩
      let z' := back (a ||| lo)
      have hz' : z' = z.set k (a ||| lo) := by unfold z'; rw [hback]
      have hset := wordsNat_set z.val k.val (a ||| lo) (by simp; omega)
      rw [← Std.Array.set_val_eq, ← hz', UScalar.val_or, ha, ← getElem!_pos, hlo,
        core.convert.num.FromU64U32.from_val_eq, hget] at hset
      rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]] at hset
      have hkv : k.val = offset it.count.val / 64 := by omega
      have hsv : s.val = offset it.count.val % 64 := by omega
      rw [← hkv, ← hsv] at hjoin
      step as ⟨j, hj⟩
      step with offset_spec j (by omega) as ⟨stop, he⟩
      rw [hj] at he
      step as ⟨w, hw'⟩
      · omega
      step as ⟨last, hl⟩
      have hnext : digits (limb r) next.val = wordsNat z.val + 2 ^ offset it.count.val * limb r it.count.val := by
        rw [hn, digits_succ, hz]
      split
      · rename_i hlt'
        change 64 < last.val at hlt'
        step as ⟨s', hs'⟩
        step as ⟨high, hhigh, _⟩
        · omega
        step as ⟨k', hk''⟩
        step as ⟨b, hb⟩
        step as ⟨out, hout⟩
        have hset' := wordsNat_set z'.val k'.val (b ||| high) (by simp; omega)
        rw [← Std.Array.set_val_eq, ← hout, UScalar.val_or, hb, ← getElem!_pos, hhigh,
          core.convert.num.FromU64U32.from_val_eq, hget, hs', hk''] at hset'
        have hunchanged : z'.val[k.val + 1]! = z.val[k.val + 1]! := by
          rw [hz', Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega),
            List.getElem_set, ite_eq_right (by omega), ← getElem!_pos]
        rw [hunchanged] at hset'
        rw [ite_eq_left (by omega)] at hjoin
        refine ⟨ht, by omega, by omega, ?_, by omega⟩
        rw [hnext]
        change _ = _ + _ * r.val[it.count.val]!.val
        unfold limb at hjoin
        omega
      · rename_i hlt'
        change ¬ 64 < last.val at hlt'
        rw [ite_eq_right (by omega)] at hjoin
        rw [WP.spec_ok]
        dsimp only
        refine ⟨ht, by omega, by omega, ?_, by omega⟩
        rw [hnext]
        change wordsNat z'.val = _
        unfold limb at hjoin ⊢
        omega
    · rw [show it.count.val = 19 by omega] at hz
      simpa [WP.spec_ok] using hz
  · refine ⟨ht, hi, by simp [hk], ?_⟩
    rw [hk]; rfl

theorem words_spec {x : Fe521} {a : ZMod p521} (hx : Encoded x a) :
    p521.words x ⦃ z => wordsNat z.val = a.val ⦄ := by
  unfold p521.words
  rw [fe_limbs]
  step with sub_loop x hx.bound as ⟨b, d, hd⟩
  simp only [core.num.U32.wrapping_neg, lift, bind_ok, opaque_u8]
  step with restore_loop d b hd.1 hd.2.1 as ⟨r, c, hr⟩
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  rw [← hx.val, ← normalize hx.bound hd hr]
  exact pack_loop _ r (by simp) rfl rfl hr.2.1

end rind.armv7.nist.P521
