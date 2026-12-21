module
public import Rind.Armv7.Nist.Lookup
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! A row lookup scans 32 entries of eight words apiece. The inner loop
has processed one more entry for the words before the cursor. -/

namespace rind.armv7.nist
open low.generic.limb32

abbrev Row := Std.Array U64 256#usize

private def entry (t : Row) (d i j : Nat) : U64 :=
  if d = 0 ∨ i < d then 0#u64 else t.val[8 * (d - 1) + j]!

private def mask (i d : Nat) : U64 :=
  if i + 1 = d then ~~~ 0#u64 else 0#u64

private theorem next_entry (t : Row) (d i j : Nat) :
    entry t d i j ||| (t.val[8 * i + j]! &&& mask i d) = entry t d (i + 1) j := by
  apply UScalar.eq_of_val_eq
  rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
  by_cases h : i + 1 = d
  · subst d
    simp [entry, mask, UScalar.bv_and]
  · have he : (d = 0 ∨ i < d) ↔ (d = 0 ∨ i + 1 < d) := by omega
    simp [entry, mask, h, he]

private def Scanned (t : Row) (d i : Nat) (z : AffineWords) : Prop :=
  ∀ j < 8, z.val[j]! = entry t d i j

private theorem scan_words (t : Row) (d : Nat) (z : AffineWords) (i : Usize) (hi : i.val < 32)
    (hz : Scanned t d i.val z) :
    p256.row_select_loop0_loop0 ⟨0#usize, 8#usize⟩ z t i (mask i.val d) ⦃ r => Scanned t d (i.val + 1) r ⦄ := by
  unfold p256.row_select_loop0_loop0
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧ ∀ j < 8,
      q.2.val[j]! = entry t d (if j < q.1.start.val then i.val + 1 else i.val) j)
  · rintro ⟨it, r⟩ ⟨he, hu, hr⟩
    simp only at he hu hr ⊢
    unfold p256.row_select_loop0_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hs⟩ := ho
      simp only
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
        exact next_entry _ _ _ _
      · rw [← getElem!_pos, hr _ hj]
        split_ifs <;> first | rfl | omega
    · obtain ⟨rfl, -⟩ := ho
      refine (WP.spec_ok _).mpr fun j hj => ?_
      rw [hr j hj, ite_eq_left (by omega)]
  · refine ⟨rfl, by simp, fun j hj => ?_⟩
    simpa using hz j hj

theorem row_select_spec (z : AffineWords) (t : Row) (d : U8) (hd : d.val ≤ 32) :
    p256.row_select z t d ⦃ r => pairNat r.val =
      if d.val = 0 then (0, 0) else pairNat (t.val.drop (8 * (d.val - 1))) ⦄ := by
  unfold p256.row_select p256.row_select_loop0
  apply loop.spec_decr_nat (fun q => 32 - q.1.start.val)
    (fun q => q.1.end.val = 32 ∧ q.1.start.val ≤ 32 ∧ Scanned t d.val q.1.start.val q.2)
  · rintro ⟨it, r⟩ ⟨he, hu, hr⟩
    simp only at he hu hr ⊢
    unfold p256.row_select_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hs⟩ := ho
      simp only
      step as ⟨i, hi⟩
      simp only [lift, bind_ok]
      step with nonzero_u8_spec _ as ⟨x, hx⟩
      rw [UScalar.val_xor, UScalar.cast_val_eq, UScalarTy.numBits,
        Nat.mod_eq_of_lt (by omega), hi] at hx
      simp only [xor_eq_zero_iff] at hx
      have hm : core.num.U64.wrapping_sub (core.convert.num.FromU64U8.from x) 1#u64 =
          mask it.start.val d.val := by
        unfold mask
        split_ifs at hx ⊢
        · rw [UScalar.eq_of_val_eq (show x.val = (0#u8).val from hx)]; rfl
        · rw [UScalar.eq_of_val_eq (show x.val = (1#u8).val from hx)]; rfl
      rw [hm]
      step with scan_words t d.val r it.start (by omega) hr as ⟨s, hs'⟩
      exact ⟨by rw [he', he], by omega, hs ▸ hs', by omega⟩
    · obtain ⟨rfl, -⟩ := ho
      apply (WP.spec_ok _).mpr
      have hl : r.val.length = 8 := r.property
      have ht : t.val.length = 256 := t.property
      unfold Scanned entry at hr
      simp only
      split
      · rename_i h
        have hz : r.val = List.replicate 8 0#u64 := by
          apply List.ext_getElem (by simp [hl])
          intro j hj hj'
          rw [← getElem!_pos, hr j (by omega), ite_eq_left (Or.inl h), List.getElem_replicate]
        rw [hz]; rfl
      · rename_i h
        have hx : r.val = (t.val.drop (8 * (d.val - 1))).take 8 := by
          apply List.ext_getElem (by simp [hl, ht]; omega)
          intro j hj hj'
          rw [← getElem!_pos, hr j (by omega), ite_eq_right (by omega),
            List.getElem_take, List.getElem_drop, ← getElem!_pos]
        rw [hx]
        simp [pairNat, List.take_take, List.drop_take]
  · refine ⟨rfl, by simp, fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simp; omega), entry, ite_eq_left (by simp; omega)]
    change (List.replicate 8 (0#u64))[j] = _
    rw [List.getElem_replicate]

end rind.armv7.nist
