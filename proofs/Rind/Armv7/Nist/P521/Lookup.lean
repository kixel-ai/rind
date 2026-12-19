module
public import Rind.Armv7.Nist.P521.Booth
public import Rind.Armv7.Nist.P521.Group
public import Rind.Armv7.Nist.P521.Prefix
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Table selection and signed multiples for the variable-base multiplier. -/

namespace rind.armv7.nist.P521
open low.generic.limb32 rind.spec.comb521
set_option exponentiation.threshold 768

abbrev Multiples := Std.Array Triple 16#usize
abbrev origin : Triple := Array.repeat 3#usize (Array.repeat 19#usize 0#u32)

def Represents (p : Triple) (P : rind.spec.nist.Point) : Prop := ∃ a, Holds p a ∧ a.point = P

theorem origin_spec : Represents origin none := by
  have hz (i : Nat) (hi : i < 19) : (Array.repeat 19#usize 0#u32).val[i]!.val = 0 := by
    rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
    rfl
  have h : Encoded (Array.repeat 19#usize 0#u32) (0 : F) := by
    constructor
    · intro i hi
      rw [hz i hi]
      exact Nat.zero_le _
    · unfold value fePrefix digits
      rw [Finset.sum_eq_zero (by intro i hi; dsimp only; rw [hz i (Finset.mem_range.mp hi), mul_zero]), Nat.cast_zero]
  exact ⟨⟨0,0,0⟩, ⟨h,h,h⟩, by simp [rind.spec.nist.Jacobian.point]⟩

variable {p q : Triple} {P Q : rind.spec.nist.Point}

theorem Represents.double (hp : Represents p P) :
    p521.jdouble p ⦃ r => Represents r (p521Add P P) ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact WP.spec_mono (jdouble_spec ha) fun _ h => ⟨_, h, a.double_point⟩

theorem Represents.add (hp : Represents p P) (hq : Represents q Q)
    (hP : P ≠ none) (hQ : Q ≠ none) (hne : P ≠ Q) :
    p521.jadd p q ⦃ r => Represents r (p521Add P Q) ⦄ := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  have h1 : a.z ≠ 0 := by simpa [rind.spec.nist.Jacobian.point] using hP
  have h2 : b.z ≠ 0 := by simpa [rind.spec.nist.Jacobian.point] using hQ
  exact WP.spec_mono (jadd_spec ha hb) fun _ h => ⟨_, h, a.add_point b h1 h2 hne⟩

theorem Holds.neg {y : Fe521} {a : XYZ} (ha : Holds p a)
    (he : a.point = P) (hy : Encoded y (-a.y)) :
    Represents (p.set 1#usize y) (p521Neg P) := by
  subst P
  refine ⟨⟨a.x, -a.y, a.z⟩, ?_, ?_⟩
  · constructor <;> rw [Std.Array.set_val_eq, show (1#usize).val = 1 by rfl, getElem!_pos _ _ (by simp), List.getElem_set]
    · simpa only [↓reduceIte, Nat.one_ne_zero, ← getElem!_pos] using ha.x
    · exact hy
    · simpa only [↓reduceIte, show ¬ (1 : Nat) = 2 by decide, ← getElem!_pos] using ha.z
  · by_cases hz : a.z = 0
    · simp [rind.spec.nist.Jacobian.point, hz, p521Neg, rind.spec.nist.neg]
    simp only [rind.spec.nist.Jacobian.point, ite_eq_right hz, p521Neg, rind.spec.nist.neg, neg_div, Option.some.injEq,
      Prod.mk.injEq, true_and]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_prime.pos), rind.spec.nist.natCast_neg_mod,
      ZMod.natCast_zmod_val]

private def picked (t : Multiples) (d i : Nat) : Triple :=
  if d = 0 ∨ i < d then origin else t.val[d - 1]!

theorem nonzero_u8_spec (x : U8) :
    p521.nonzero_u8 x ⦃ r => r.val = if x.val = 0 then 0 else 1 ⦄ := by
  simp only [p521.nonzero_u8, core.num.U32.wrapping_neg, low.ct.opaque,
    U32.Insts.RindLowCtOpaque.opaque, U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  step as ⟨y, _, hy⟩
  have hh := hy.trans (nonzero_bit (core.convert.num.FromU32U8.from x).bv)
  have hx : (core.convert.num.FromU32U8.from x).bv = 0#32 ↔ x.val = 0 := by
    rw [BitVec.toNat_eq, UScalar.bv_toNat, core.convert.num.FromU32U8.from_val_eq, BitVec.toNat_zero]
  rw [BitVec.toNat_eq, UScalar.bv_toNat] at hh
  simp only [hx] at hh
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, hh]
  split <;> rfl

private theorem hit (i : Usize) (hi : i.val ≤ 16) (d : U8) :
    p521.nonzero_u8 (UScalar.cast .U8 i ^^^ d) ⦃ x =>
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
    p521.lookup_loop it d origin ⦃ r => r = picked t d.val 16 ⦄ := by
  unfold p521.lookup_loop
  apply loop.spec_decr_nat (fun q => 16 - q.1.count.val)
    (fun q => q.1.iter.slice.val = t.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 16 ∧
      q.2 = picked t d.val q.1.count.val)
  · rintro ⟨it, r⟩ ⟨ht, hi, hk, hr⟩
    simp only at ht hi hk hr ⊢
    unfold p521.lookup_loop.body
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


def Tabulates (t : Multiples) (X : p521Curve.Point) (n : Nat) : Prop :=
  ∀ i < n, Represents t.val[i]! (multiple X (i + 1 : Nat))

theorem lookup_spec {t : Multiples} {X : p521Curve.Point} (ht : Tabulates t X 16)
    (d s : U8) (hd : d.val ≤ 16) (hs : s.val ≤ 1) :
    p521.lookup t d s ⦃ r => Represents r (multiple X (signed d.val s.val)) ⦄ := by
  have hpt : Represents (picked t d.val 16) (multiple X d.val) := by
    unfold picked
    split
    · rw [show d.val = 0 by omega, Nat.cast_zero, multiple, zero_zsmul]
      exact origin_spec
    · have h := ht (d.val - 1) (by omega)
      rwa [show d.val - 1 + 1 = d.val by omega] at h
  unfold p521.lookup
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
  · rw [multiple, neg_zsmul, ← rind.spec.nist.neg_fromM]
    exact ha.neg he ey'

end rind.armv7.nist.P521
