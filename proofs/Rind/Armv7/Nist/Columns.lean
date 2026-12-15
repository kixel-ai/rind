module
public import Rind.Armv7.Nist.Limbs
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Signed columns in the armv7 field reduction. A step makes five
updates, each adding or subtracting at most one radix. Even charging all
five to every column leaves ample room in the signed 64-bit accumulator. -/

namespace rind.armv7.nist.columns
open low.generic.limb32

abbrev B : ℤ := 2 ^ 32
abbrev Cols := Std.Array I64 16#usize

def value : List I64 → ℤ
  | [] => 0
  | a :: l => a.val + B * value l

def bounded {w : Usize} (a : Std.Array I64 w) (n : ℤ) : Prop :=
  ∀ k < w.val, -(n * B) ≤ a.val[k]!.val ∧ a.val[k]!.val ≤ n * B

@[step]
theorem widen (x : U32) :
    I64.Insts.CoreConvertFromU32.from x ⦃ v => v.val = (x.val : ℤ) ⦄ := by
  change ok (UScalar.hcast .I64 x) ⦃ v => v.val = (x.val : ℤ) ⦄
  rw [WP.spec_ok, UScalar.hcast_val_eq]
  have hx : x.val < 2 ^ 32 := x.hBounds
  exact Int.bmod_eq_of_le (by norm_num [IScalarTy.numBits]) (by norm_num [IScalarTy.numBits]; omega)

theorem low (x : I64) : ((IScalar.hcast .U32 x).val : ℤ) = x.val % B := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl

theorem of_words (l : List I64) (w : List U32)
    (h : l.map (·.val) = w.map (fun x => (x.val : ℤ))) : value l = limbsNat w := by
  induction l generalizing w with
  | nil => cases w <;> simp_all [value, limbsNat]
  | cons v l ih =>
    cases w with
    | nil => simp at h
    | cons x w =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [value, h.1, ih w h.2]
      simp [limbsNat, Nat.ofDigits_cons, B]

theorem init (t : Std.Array U32 16#usize) :
    p256_mul.reduce_p_loop0 ⟨0#usize, 16#usize⟩ t (Array.repeat 16#usize 0#i64)
      ⦃ a => bounded a 1 ∧ value a.val = limbsNat t.val ⦄ := by
  unfold p256_mul.reduce_p_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ q.1.start.val ≤ 16 ∧
      ∀ k < q.1.start.val, q.2.val[k]!.val = (t.val[k]!.val : ℤ))
  · rintro ⟨it, a⟩ ⟨he, hs, h⟩
    simp only at he hs h ⊢
    unfold p256_mul.reduce_p_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step with widen x as ⟨v, hv⟩
      step as ⟨r, hr⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      intro k hk
      rw [hr, Std.Array.set_val_eq, getElem!_pos _ k (by simp; omega), List.getElem_set]
      split
      · subst k
        rw [hv, hx, ← getElem!_pos]
      · rw [← getElem!_pos, h k (by omega)]
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 16 by omega] at h
      rw [WP.spec_ok]
      constructor
      · intro k hk
        rw [h k hk]
        have hx : t.val[k]!.val < 2 ^ 32 := t.val[k]!.hBounds
        unfold B
        omega
      · apply of_words
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_map, List.getElem_map, ← getElem!_pos, ← getElem!_pos]
        exact h k (by simp at hk; omega)
  · simp

private theorem value_set (l : List I64) (k : Nat) (v : I64) (hk : k < l.length) :
    value (l.set k v) = value l + B ^ k * (v.val - l[k].val) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero => simp [value]; ring
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, value, ih k (by simpa using hk), pow_succ]
      ring

/-- One signed update in the live suffix. Charge one radix per addend.
P-384 adds both the carry and m at offset one. Its twelve steps charge
five radices each on top of an initial one. -/
theorem update {w : Usize} (a r : Std.Array I64 w) (i j : Nat) (k : Usize) (x v : I64) (d n cost : ℤ)
    (hk : k.val = i + j) (hk' : k.val < w.val) (hx : x = a.val[k.val]!)
    (hr : r = a.set k v) (ha : bounded a n) (hn : n + cost ≤ 61)
    (hd : -(cost * B) ≤ d ∧ d ≤ cost * B) (hv : v.val = Int.bmod (x.val + d) (2 ^ 64)) :
    bounded r (n + cost) ∧ value (r.val.drop i) = value (a.val.drop i) + B ^ j * d := by
  have hx' := ha k.val hk'
  rw [← hx] at hx'
  have he : v.val = x.val + d := by
    rw [hv]
    apply Int.bmod_eq_of_le <;> unfold B at hx' hd <;> norm_num <;> omega
  rw [hr]
  constructor
  · intro l hl
    rw [Std.Array.set_val_eq, getElem!_pos _ l (by simp; omega), List.getElem_set]
    have hb := ha l hl
    split
    · rw [he]; unfold B at hx' hd ⊢; omega
    · rw [← getElem!_pos]; unfold B at hb hd ⊢; omega
  · rw [Std.Array.set_val_eq, hk, List.drop_set, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      value_set _ _ _ (by simp; omega), List.getElem_drop, he, hx, hk, ← getElem!_pos]
    ring

end rind.armv7.nist.columns
