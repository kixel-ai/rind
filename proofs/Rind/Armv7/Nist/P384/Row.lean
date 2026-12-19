module
public import Rind.Armv7.Nist.Mux
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The comb and the variable-base precomputation both have 16 rows.
The same scan selects either 12 affine words or 18 Jacobian words.
A zero or out-of-range index selects all zeroes. -/

namespace rind.armv7.nist.P384
open low.generic.limb32

variable {w : Usize}

private def entry (w : Usize) (t : Slice U64) (d i j : Nat) : U64 :=
  if d = 0 ∨ i < d then 0#u64 else t.val[w.val * (d - 1) + j]!

private def mask (i d : Nat) : U64 :=
  if i + 1 = d then ~~~ 0#u64 else 0#u64

private theorem next_entry (w : Usize) (t : Slice U64) (d i j : Nat) :
    entry w t d i j ||| (t.val[i * w.val + j]! &&& mask i d) = entry w t d (i + 1) j := by
  apply UScalar.eq_of_val_eq
  rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
  by_cases h : i + 1 = d
  · subst d
    simp [entry, mask, UScalar.bv_and, Nat.mul_comm i]
  · have he : (d = 0 ∨ i < d) ↔ (d = 0 ∨ i + 1 < d) := by omega
    simp [entry, mask, h, he]

private def Scanned (t : Slice U64) (d i : Nat) (z : Std.Array U64 w) : Prop :=
  ∀ j < w.val, z.val[j]! = entry w t d i j

private theorem scan_words (t : Slice U64) (d : Nat) (z : Std.Array U64 w) (i : Usize)
    (hi : i.val < 16) (hlen : t.length = 16 * w.val) (hz : Scanned t d i.val z) :
    p384.row_select_loop0_loop0 ⟨0#usize, w⟩ z t i (mask i.val d) ⦃ r => Scanned t d (i.val + 1) r ⦄ := by
  unfold p384.row_select_loop0_loop0
  apply loop.spec_decr_nat (fun q => w.val - q.1.start.val)
    (fun q => q.1.end.val = w.val ∧ q.1.start.val ≤ w.val ∧ ∀ j < w.val,
      q.2.val[j]! = entry w t d (if j < q.1.start.val then i.val + 1 else i.val) j)
  · rintro ⟨it, r⟩ ⟨he, hu, hr⟩
    simp only at he hu hr ⊢
    unfold p384.row_select_loop0_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hs⟩ := ho
      simp only
      have hend : i.val * w.val + w.val ≤ t.length := by
        rw [hlen, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step as ⟨y, hy⟩
      step as ⟨s, hs'⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      intro j hj
      rw [hs', Std.Array.set_val_eq, getElem!_pos _ j (by simp; omega), List.getElem_set]
      split
      · subst j
        rw [← getElem!_pos] at hx hy
        rw [hx, hy, hb, ha, hr _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact next_entry _ _ _ _ _
      · rw [← getElem!_pos, hr _ hj]
        split_ifs <;> first | rfl | omega
    · obtain ⟨rfl, -⟩ := ho
      refine (WP.spec_ok _).mpr fun j hj => ?_
      rw [hr j hj, ite_eq_left (by omega)]
  · refine ⟨rfl, by simp, fun j hj => ?_⟩
    simpa using hz j hj

private theorem row_select_spec (z : Std.Array U64 w) (t : Slice U64) (d : U8)
    (hw : 0 < w.val) (ht : t.length = 16 * w.val) :
    p384.row_select z t d ⦃ r =>
      r.val = if 1 ≤ d.val ∧ d.val ≤ 16 then (t.val.drop (w.val * (d.val - 1))).take w.val
        else List.replicate w.val 0#u64 ⦄ := by
  unfold p384.row_select
  step as ⟨n, hn⟩
  have hn' : n.val = 16 := by rw [hn, Slice.len_val, ht, Nat.mul_div_cancel _ hw]
  unfold p384.row_select_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ q.1.start.val ≤ 16 ∧ Scanned t d.val q.1.start.val q.2)
  · rintro ⟨it, r⟩ ⟨he, hu, hr⟩
    simp only at he hu hr ⊢
    unfold p384.row_select_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hs⟩ := ho
      simp only
      step as ⟨i, hi⟩
      simp only [lift, bind_ok]
      step with mask_spec _ as ⟨x, hx⟩
      rw [UScalar.val_xor, UScalar.cast_val_eq, UScalarTy.numBits,
        Nat.mod_eq_of_lt (by omega), hi] at hx
      simp only [ne_eq, xor_eq_zero_iff, core.convert.num.FromU64U8.from, UScalarTy.numBits] at hx
      have hm : ~~~ x = mask it.start.val d.val := by
        rw [hx, mask]
        split_ifs <;> first | rfl | contradiction
      rw [hm]
      step with scan_words t d.val r it.start (by omega) ht hr as ⟨s, hs'⟩
      exact ⟨by rw [he', he], by omega, hs ▸ hs', by omega⟩
    · obtain ⟨rfl, -⟩ := ho
      apply (WP.spec_ok _).mpr
      have hl : r.val.length = w.val := r.property
      unfold Scanned entry at hr
      simp only
      split
      · rename_i h
        have hend : w.val * (d.val - 1) + w.val ≤ t.val.length := by
          change _ ≤ t.length
          rw [ht, Nat.mul_comm 16, ← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ (by omega)
        apply List.ext_getElem (by simp [hl]; omega)
        intro j hj hj'
        rw [← getElem!_pos, hr j (by omega), ite_eq_right (by omega),
          List.getElem_take, List.getElem_drop, ← getElem!_pos]
      · rename_i h
        apply List.ext_getElem (by simp [hl])
        intro j hj hj'
        rw [← getElem!_pos, hr j (by omega), ite_eq_left (by omega), List.getElem_replicate]
  · refine ⟨hn', by simp, fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simp; omega), entry, ite_eq_left (by simp; omega)]
    simp [Array.repeat_val]

theorem bignum_aff_point_select_p384_rows16 (z : Std.Array U64 12#usize) (table : Slice U64)
    (index : U8) (h : table.length = 192) :
    p384.bignum_aff_point_select_p384 z table index ⦃ r =>
      r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
        else List.replicate 12 0#u64 ⦄ :=
  row_select_spec z table index (by decide) h

theorem bignum_jac_point_select_p384_spec (z : Std.Array U64 18#usize) (table : Slice U64)
    (index : U8) (h : table.length = 288) :
    p384.bignum_jac_point_select_p384 z table index ⦃ r =>
      r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
        else List.replicate 18 0#u64 ⦄ :=
  row_select_spec z table index (by decide) h

end rind.armv7.nist.P384
