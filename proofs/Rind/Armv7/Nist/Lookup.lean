module
public import Rind.Armv7.Nist.Booth
public import Rind.P256Multiples
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Table selection and signed multiples for the variable-base multiplier. -/

namespace rind.armv7.nist
open low.generic.limb32 rind.spec.comb384

abbrev Multiples := Std.Array Triple 16#usize
abbrev origin : Triple := Array.repeat 3#usize (Array.repeat 8#usize 0#u32)

def Represents (p : Triple) (P : P256Point) : Prop := ∃ a, Holds p a ∧ a.point = P

theorem origin_spec : Represents origin none := by
  have h : Encoded (Array.repeat 8#usize 0#u32) (0 : F) := by
    have he : eval256 (Array.repeat 8#usize 0#u32) = 0 := by rfl
    exact ⟨by rw [he]; exact p256_prime.pos, by rw [he, Nat.cast_zero, mul_zero]⟩
  exact ⟨⟨0,0,0⟩, ⟨h,h,h⟩, by simp [rind.spec.nist.Jacobian.point]⟩

variable {p q : Triple} {P Q : P256Point}

theorem Represents.double (hp : Represents p P) :
    p256.jdouble p ⦃ r => Represents r (p256Add P P) ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact WP.spec_mono (jdouble_spec ha) fun _ h => ⟨_, h, a.double_point⟩

theorem Represents.add (hp : Represents p P) (hq : Represents q Q) (hne : P = Q → Q = none) :
    p256.jadd p q ⦃ r => Represents r (p256Add P Q) ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact WP.spec_mono (jadd_spec ha hb) fun _ h => ⟨_, h, a.add_point b hne⟩

theorem Holds.neg {y : Limbs} {a : XYZ} (ha : Holds p a)
    (he : a.point = P) (hy : Encoded y (-a.y)) :
    Represents (p.set 1#usize y) (p256Neg P) := by
  subst P
  refine ⟨⟨a.x, -a.y, a.z⟩, ?_, ?_⟩
  · constructor <;> rw [Std.Array.set_val_eq, show (1#usize).val = 1 by rfl, getElem!_pos _ _ (by simp), List.getElem_set]
    · simpa only [↓reduceIte, Nat.one_ne_zero, ← getElem!_pos] using ha.x
    · exact hy
    · simpa only [↓reduceIte, show ¬ (1 : Nat) = 2 by decide, ← getElem!_pos] using ha.z
  · by_cases hz : a.z = 0
    · simp [rind.spec.nist.Jacobian.point, hz, p256Neg, rind.spec.nist.neg]
    simp only [rind.spec.nist.Jacobian.point, ite_eq_right hz, p256Neg, rind.spec.nist.neg, neg_div, Option.some.injEq,
      Prod.mk.injEq, true_and]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ p256_prime.pos), rind.spec.nist.natCast_neg_mod,
      ZMod.natCast_zmod_val]

private def picked (t : Multiples) (d i : Nat) : Triple :=
  if d = 0 ∨ i < d then origin else t.val[d - 1]!

private theorem hit (i : Usize) (hi : i.val ≤ 16) (d : U8) :
    p256.nonzero_u8 (UScalar.cast .U8 i ^^^ d) ⦃ x =>
      (core.num.U8.wrapping_sub 1#u8 x).val = if i.val = d.val then 1 else 0 ⦄ := by
  apply WP.spec_mono (nonzero_u8_spec _)
  intro x hx
  rw [UScalar.val_xor, UScalar.cast_val_eq, UScalarTy.numBits,
    Nat.mod_eq_of_lt (by omega)] at hx
  simp only [xor_eq_zero_iff] at hx
  rw [core.num.U8.wrapping_sub_val_eq, hx]
  split <;> simp [U8.size, U8.numBits]

private theorem lookup_loop (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Triple))
    (t : Multiples) (d : U8)
    (ht : it.iter.slice.val = t.val) (hi : it.iter.i = it.count.val) (hk : it.count.val = 0) :
    p256.lookup_loop it d origin ⦃ r => r = picked t d.val 16 ⦄ := by
  unfold p256.lookup_loop
  apply loop.spec_decr_nat (fun q => 16 - q.1.count.val)
    (fun q => q.1.iter.slice.val = t.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 16 ∧
      q.2 = picked t d.val q.1.count.val)
  · rintro ⟨it, r⟩ ⟨ht, hi, hk, hr⟩
    simp only at ht hi hk hr ⊢
    unfold p256.lookup_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 16 := by simp [Slice.len, ht]
    split
    · rename_i hlt
      have h16 : it.count.val < 16 := by omega
      step as ⟨i, hi'⟩
      step as ⟨j, hj⟩
      simp only [lift, bind_ok]
      step with hit j (by omega) d as ⟨x, hx⟩
      step with select_point_spec _ _ _ (by rw [hx]; split <;> decide) as ⟨s, hs⟩
      refine ⟨ht, by omega, by omega, ?_, by omega⟩
      rw [hs, hx, hr, hi', hj]
      unfold picked
      have he : it.iter.slice[it.iter.i] = t.val[it.count.val]! := by
        show it.iter.slice.val[it.iter.i]'(by simp [Slice.len] at hlt; omega) = _
        rw [← getElem!_pos, ht, hi]
      rw [he]
      by_cases hd' : it.count.val + 1 = d.val
      · rw [← hd']
        simp
      · by_cases he' : it.count.val < d.val
        · simp [hd', he', show it.count.val + 1 < d.val by omega]
        · simp [hd', he', show ¬ it.count.val + 1 < d.val by omega]
    · rename_i hlt
      rw [show it.count.val = 16 by omega] at hr
      simpa [WP.spec_ok] using hr
  · exact ⟨ht, hi, by simp [hk], by simp [picked, hk]⟩


def Tabulates (t : Multiples) (P : P256Point) (n : Nat) : Prop :=
  ∀ i < n, Represents t.val[i]! (p256ZPow P (i + 1 : Nat))

theorem lookup_spec {t : Multiples} (hP : p256OnCurve P) (ht : Tabulates t P 16)
    (d s : U8) (hd : d.val ≤ 16) (hs : s.val ≤ 1) :
    p256.lookup t d s ⦃ r => Represents r (p256ZPow P (signed d.val s.val)) ⦄ := by
  have hpt : Represents (picked t d.val 16) (p256ZPow P d.val) := by
    unfold picked
    split
    · rw [show d.val = 0 by omega, P256Laws.zpow_natCast, p256Laws.pow_zero]
      exact origin_spec
    · have h := ht (d.val - 1) (by omega)
      rwa [show d.val - 1 + 1 = d.val by omega] at h
  unfold p256.lookup
  simp only [lift, bind_ok, core.slice.Slice.iter]
  step as ⟨it, hi, hj⟩
  step with lookup_loop it t d (by simp [hi]) (by simp [hi, hj]) (by simp [hj]) as ⟨r, hr⟩
  rw [← hr] at hpt
  obtain ⟨a, ha, he⟩ := hpt
  step as ⟨y, hy⟩
  have ey := ha.y
  rw [← getElem!_pos] at hy
  rw [← hy] at ey
  step with fe_opp ey as ⟨y', ey'⟩
  step with select_spec s y y' hs as ⟨z, hz⟩
  step as ⟨p, hp⟩
  rw [hp, hz, signed]
  split
  · have heq : r.set 1#usize y = r := by
      apply Std.Array.ext
      rw [Std.Array.set_val_eq, hy, show (1#usize).val = 1 by rfl, List.set_getElem!]
    rw [heq]
    exact ⟨_, ha, he⟩
  · rw [← p256Laws.neg_zpow P hP]
    exact ha.neg he ey'

end rind.armv7.nist
