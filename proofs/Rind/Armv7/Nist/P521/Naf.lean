module
public import Rind.Armv7.Nist.P521.PublicSum
public import Rind.Armv7.Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The first verification converts both tables to field limbs once,
then consumes one width-five NAF digit from each at every doubling. -/

namespace rind.armv7.nist.P521
open low.generic.limb32 rind.armv7.Naf
open rind.spec.nist (fromM)
set_option exponentiation.threshold 768

private abbrev OddTable := Std.Array Pair 8#usize
abbrev OddWords := Std.Array AffineWords 8#usize
abbrev NafDigits := Std.Array I8 522#usize

variable {X Y : p521Curve.Point}

def OddRows (X : p521Curve.Point) (t : OddWords) : Prop :=
  ∀ i < 8, p521Affine (fromM ((2 * i + 1 : Nat) • X)) t.val[i]!.val

private def OddLimbs (X : p521Curve.Point) (t : OddTable) : Prop :=
  ∀ i < 8, ∃ u v : F, Encoded t.val[i]!.val[0]! u ∧ Encoded t.val[i]!.val[1]! v ∧
    some (u.val, v.val) = fromM ((2 * i + 1 : Nat) • X)

private theorem affine_table {t : OddWords} (ht : OddRows X t) :
    p521.PublicSum.affine_table t ⦃ r => OddLimbs X r ⦄ := by
  unfold p521.PublicSum.affine_table
  apply rind.from_fn_spec 8#usize 8 rfl _ _ (fun i (a : Pair) => ∃ u v : F,
    Encoded a.val[0]! u ∧ Encoded a.val[1]! v ∧ some (u.val, v.val) = fromM ((2 * i + 1 : Nat) • X))
  intro i hi
  simp only [p521.PublicSum.affine_table.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayfiat_p521_tight_field_element2.call_mut]
  step as ⟨p, hp⟩
  rw [← getElem!_pos] at hp
  step with affine_spec p (hp.symm ▸ ht i.val hi) as ⟨a, u, v, hu, hv, he⟩
  exact ⟨u, v, hu, hv, he⟩

private theorem signed_y (d : I8) {u v : F} {y : Fe521} (hy : Encoded y v)
    (h : some (u.val, v.val) = fromM (d.val.natAbs • Y)) :
    (if d < 0#i8 then p521.fe_opp y else ok y) ⦃ r =>
      ∃ w : F, Encoded r w ∧ some (u.val, w.val) = fromM (d.val • Y) ⦄ := by
  split
  · rename_i hn
    have hn' : d.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hn
    step with fe_opp hy as ⟨r, hr⟩
    refine ⟨_, hr, ?_⟩
    rw [show d.val = -(d.val.natAbs : Int) by omega, neg_zsmul, natCast_zsmul,
      ← rind.spec.nist.neg_fromM, ← h]
    simp only [rind.spec.nist.neg, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_prime.pos), rind.spec.nist.natCast_neg_mod,
      ZMod.natCast_zmod_val]
  · rename_i hn
    have hn' : ¬ d.val < 0 := fun h => hn ((IScalar.lt_equiv _ _).mpr (by simpa using h))
    rw [WP.spec_ok]
    refine ⟨_, hy, ?_⟩
    rwa [← natCast_zsmul, show (d.val.natAbs : Int) = d.val by omega] at h

private theorem add_digit {s : Option Triple} (h : Accumulates s X)
    {t : OddTable} (ht : OddLimbs Y t) (d : I8) (hd : nafDigit 16 d.val) :
    p521.PublicSum.add_digit s t d ⦃ r => Accumulates r (X + d.val • Y) ⦄ := by
  unfold p521.PublicSum.add_digit
  split
  · rename_i he
    simp only [he, show (0#i8).val = 0 from rfl, zero_zsmul, add_zero, WP.spec_ok]
    exact h
  · rename_i hn
    have hd0 : d.val ≠ 0 := fun he => hn ((IScalar.eq_equiv _ _).mpr (by rw [he]; rfl))
    have hb : d.val.natAbs % 2 = 1 ∧ d.val.natAbs < 16 := by
      rcases hd with h | ⟨_, _, _⟩ <;> omega
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    simp only [lift, bind_ok]
    step as ⟨p, hp⟩
    rw [← getElem!_pos, core.convert.num.FromUsizeU8.from_val_eq] at hp
    obtain ⟨u, v, hu, hv, he⟩ := ht i.val (by omega)
    rw [show 2 * i.val + 1 = d.val.natAbs by omega] at he
    rw [← hp] at hu hv
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [← getElem!_pos] at hx hy
    rw [← hx] at hu
    rw [← hy] at hv
    step with signed_y d hv he as ⟨y', w, hw, he'⟩
    exact h.add_limbs hu hw he'

private theorem walk (g p : NafDigits) {tg tp : OddTable} (htg : OddLimbs X tg) (htp : OddLimbs Y tp)
    (hg : ∀ i < 522, nafDigit 16 (g.val[i]!).val) (hp : ∀ i < 522, nafDigit 16 (p.val[i]!).val) :
    p521.PublicSum.from_nafs_loop ⟨⟨0#usize, 522#usize⟩⟩ g p tg tp none ⦃ r =>
      Accumulates r (nafVal g.val • X + nafVal p.val • Y) ⦄ := by
  unfold p521.PublicSum.from_nafs_loop
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 522 ∧
      Accumulates q.2 (nafVal (g.val.drop q.1.iter.end.val) • X + nafVal (p.val.drop q.1.iter.end.val) • Y))
  · rintro ⟨it, s⟩ ⟨hs, he, h⟩
    simp only at hs he h ⊢
    unfold p521.PublicSum.from_nafs_loop.body
    step with rev_next_spec it as ⟨o, it', hs', ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hi⟩ := ho
      simp only
      have hn : it'.iter.end.val < 522 := by omega
      step with Accumulates.double h as ⟨d, hd⟩
      step as ⟨v, hv⟩
      rw [← getElem!_pos] at hv
      step with add_digit hd htp v (by rw [hv]; exact hp _ hn) as ⟨u, hu⟩
      step as ⟨w, hw⟩
      rw [← getElem!_pos] at hw
      step with add_digit hu htg w (by rw [hw]; exact hg _ hn) as ⟨r, hr⟩
      refine ⟨by rw [hs', hs], by omega, ?_, by omega⟩
      rw [nafVal_drop g.val _ (by simp; omega), nafVal_drop p.val _ (by simp; omega), hi, ← hv, ← hw,
        add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, two_zsmul, two_zsmul]
      convert hr using 1
      abel
    · rw [ho, WP.spec_ok]
      simpa [show it.iter.end.val = 0 by omega] using h
  · refine ⟨rfl, by decide, ?_⟩
    simp only [show (522#usize).val = 522 from rfl, List.drop_of_length_le (show g.val.length ≤ 522 by simp),
      List.drop_of_length_le (show p.val.length ≤ 522 by simp), nafVal, zero_zsmul, add_zero]
    exact infinity

theorem from_nafs_spec (g p : NafDigits) {tg tp : OddWords} (htg : OddRows X tg) (htp : OddRows Y tp)
    (hg : ∀ i < 522, nafDigit 16 (g.val[i]!).val) (hp : ∀ i < 522, nafDigit 16 (p.val[i]!).val) :
    p521.PublicSum.from_nafs g tg p tp ⦃ r => Accumulates r (nafVal g.val • X + nafVal p.val • Y) ⦄ := by
  unfold p521.PublicSum.from_nafs
  step with affine_table htg as ⟨a, ha⟩
  step with affine_table htp as ⟨b, hb⟩
  simp only [p521.PublicSum.infinity, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  exact walk g p ha hb hg hp

end rind.armv7.nist.P521
