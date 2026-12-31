module
public import Rind.X86_64.MlDsa.Funs
public import Rind.X86_64.MlDsaTables
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mldsa

/-! # The AVX2 ML-DSA tables agree with s2n-bignum's -/

namespace rind.x86_64.MlDsaRoutines

open MlDsaTables

theorem q_data_eq :
    (low.x86_64.mldsa.qdata.QDATA : Std.Array I32 624#usize).val.map (·.val) = completeQdata := by
  decide +kernel

theorem pointwise_qdata_eq :
    (low.x86_64.mldsa.POINTWISE_QDATA : Std.Array I32 16#usize).val.map (·.val) = pointwiseConsts := by
  decide +kernel

/-- `rej_uniform_table`'s inner loop for mask `m`, on the table's numbers: bit
`i`'s index goes to the row's next free entry. -/
private def rowStep (m : ℕ) (st : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  if m.testBit i then (st.1.set (8 * m + st.2) i, st.2 + 1) else st

/-- Mask `m`'s row, written over `t`. -/
private def rowFill (m : ℕ) (t : List ℕ) : List ℕ := ((List.range 8).foldl (rowStep m) (t, 0)).1

/-- The table `rej_uniform_table` builds, on its numbers. -/
private def tableFill : List ℕ :=
  (List.range 256).foldl (fun t m => rowFill m t) (List.replicate 2048 0)

/-- `rowStep` on the row alone, as its entries' own list. -/
private def rowStepL (m : ℕ) (st : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  if m.testBit i then (st.1.set st.2 i, st.2 + 1) else st

/-- Mask `m`'s row on its own, starting from zeros. -/
private def rowLocal (m : ℕ) : List ℕ := ((List.range 8).foldl (rowStepL m) (List.replicate 8 0, 0)).1

/-- Each of `rowStepL`'s writes keeps the row's 8 entries, and the first `k`
bits fill at most `k` of them. -/
private theorem rowStepL_inv (m : ℕ) (B : List ℕ) (hB : B.length = 8) :
    ∀ k, ((List.range k).foldl (rowStepL m) (B, 0)).1.length = 8 ∧
      ((List.range k).foldl (rowStepL m) (B, 0)).2 ≤ k
  | 0 => by simp [hB]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := rowStepL_inv m B hB k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (rowStepL m) (B, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L, n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStepL, hb, ite_true, List.length_set, h1]
      exact ⟨trivial, by omega⟩
    · simp only [rowStepL, hb, Bool.false_eq_true, ite_false, h1]
      exact ⟨trivial, by omega⟩

/-- Mask `m`'s inner loop over the table, with its row's entries `B` at `8 * m`,
is `rowStepL` on `B` alone: each entry it writes lands in the row. -/
private theorem rowStep_local (m : ℕ) (A B C : List ℕ) (hA : A.length = 8 * m) (hB : B.length = 8) :
    ∀ k, k ≤ 8 → (List.range k).foldl (rowStep m) (A ++ B ++ C, 0) =
        (A ++ ((List.range k).foldl (rowStepL m) (B, 0)).1 ++ C, ((List.range k).foldl (rowStepL m) (B, 0)).2)
  | 0, _ => by simp
  | k + 1, hk => by
    have h3 := rowStep_local m A B C hA hB k (by omega)
    obtain ⟨h1, h2⟩ := rowStepL_inv m B hB k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h3]
    generalize List.foldl (rowStepL m) (B, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L, n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStep, rowStepL, hb, ite_true]
      rw [List.append_assoc, List.set_append_right _ _ (by omega), hA, Nat.add_sub_cancel_left,
        List.set_append_left _ _ (by omega), List.append_assoc]
    · simp only [rowStep, rowStepL, hb, Bool.false_eq_true, ite_false]

private theorem rowLocal_length (m : ℕ) : (rowLocal m).length = 8 :=
  (rowStepL_inv m (List.replicate 8 0) (by simp) 8).1

private theorem rowFill_local (m : ℕ) (A C : List ℕ) (hA : A.length = 8 * m) :
    rowFill m (A ++ List.replicate 8 0 ++ C) = A ++ rowLocal m ++ C := by
  rw [rowFill, rowStep_local m A (List.replicate 8 0) C hA (by simp) 8 le_rfl]
  rfl

private theorem rows_length : ∀ k, ((List.range k).flatMap rowLocal).length = 8 * k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, rows_length k, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rowLocal_length]
    omega

/-- The first `k` masks fill the table's first `k` rows and leave the rest zero. -/
private theorem tableFill_rows : ∀ k, k ≤ 256 →
    (List.range k).foldl (fun t m => rowFill m t) (List.replicate 2048 0) =
      (List.range k).flatMap rowLocal ++ List.replicate (2048 - 8 * k) 0
  | 0, _ => by simp only [List.range_zero, List.foldl_nil, List.flatMap_nil, List.nil_append, Nat.mul_zero,
      Nat.sub_zero]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, tableFill_rows k (by omega),
      show 2048 - 8 * k = 8 + (2048 - 8 * (k + 1)) by omega, List.replicate_add, ← List.append_assoc,
      rowFill_local k _ _ (rows_length k), List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The rows, each built on its own, are s2n-bignum's table: a check on 256 rows
of 8 entries rather than on 2048 writes into the whole table. -/
private theorem tableRows_eq : (List.range 256).flatMap rowLocal = rejUniformTable := by decide +kernel

private theorem tableFill_eq : tableFill = rejUniformTable := by
  rw [tableFill, tableFill_rows 256 le_rfl, tableRows_eq, show 2048 - 8 * 256 = 0 from rfl,
    List.replicate_zero, List.append_nil]

/-- A row's first `k` bits fill at most `k` entries and keep the table's length. -/
private theorem rowStep_le (m : ℕ) (L : List ℕ) : ∀ k, ((List.range k).foldl (rowStep m) (L, 0)).2 ≤ k ∧
    ((List.range k).foldl (rowStep m) (L, 0)).1.length = L.length
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := rowStep_le m L k
    generalize List.foldl (rowStep m) (L, 0) (List.range k) = st at h1 h2 ⊢
    obtain ⟨L', n⟩ := st
    simp only at h1 h2
    by_cases hb : m.testBit k
    · simp only [rowStep, hb, ite_true, List.length_set]
      exact ⟨by omega, h2⟩
    · simp only [rowStep, hb, Bool.false_eq_true, ite_false]
      exact ⟨by omega, h2⟩

/-- The inner loop, from bit `i`, finishes mask `m`'s row. -/
private theorem inner_spec (m : Usize) (hm : m.val < 256) (L : List ℕ)
    (t : Std.Array U8 2048#usize) (n : Usize) (i : I32) (hi0 : 0 ≤ i.val) (hi8 : i.val ≤ 8)
    (ht : t.val.map (·.val) = ((List.range i.val.toNat).foldl (rowStep m.val) (L, 0)).1)
    (hn : n.val = ((List.range i.val.toNat).foldl (rowStep m.val) (L, 0)).2) :
    low.x86_64.mldsa.rej_uniform_table_loop0_loop0 t m n i ⦃ r => r.val.map (·.val) = rowFill m.val L ⦄ := by
  unfold low.x86_64.mldsa.rej_uniform_table_loop0_loop0
  apply loop.spec_decr_nat (fun x : Std.Array U8 2048#usize × Usize × I32 => 8 - x.2.2.val.toNat)
    (fun x => 0 ≤ x.2.2.val ∧ x.2.2.val ≤ 8 ∧
      x.1.val.map (·.val) = ((List.range x.2.2.val.toNat).foldl (rowStep m.val) (L, 0)).1 ∧
      x.2.1.val = ((List.range x.2.2.val.toNat).foldl (rowStep m.val) (L, 0)).2)
  · rintro ⟨t, n, i⟩ ⟨hi0, hi8, ht, hn⟩
    simp only at hi0 hi8 ht hn
    unfold low.x86_64.mldsa.rej_uniform_table_loop0_loop0.body
    simp only
    split_ifs with hlt
    · have hlt' : i.val < 8 := by scalar_tac
      obtain ⟨hle, hlen⟩ := rowStep_le m.val L i.val.toNat
      step with UScalar.ShiftRight_IScalar_spec m i hi0 (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega) as ⟨i1, hi1, _⟩
      simp only [lift, bind_ok]
      have hfold : List.foldl (rowStep m.val) (L, 0) (List.range (i.val + 1).toNat) =
          rowStep m.val (List.foldl (rowStep m.val) (L, 0) (List.range i.val.toNat)) i.val.toNat := by
        rw [show (i.val + 1).toNat = i.val.toNat + 1 by omega, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      generalize hst : List.foldl (rowStep m.val) (L, 0) (List.range i.val.toNat) = st at ht hn hle hlen hfold
      obtain ⟨L', n'⟩ := st
      simp only at ht hn hle hlen
      have hbit : (i1 &&& 1#usize).val = if m.val.testBit i.val.toNat then 1 else 0 := by
        rw [UScalar.val_and, hi1, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow,
          show (1#usize).val = 1 from rfl, Nat.and_one_is_mod]
        have := Nat.mod_two_eq_zero_or_one (m.val >>> i.val.toNat)
        split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
      by_cases hb : m.val.testBit i.val.toNat
      · rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [hbit, ite_eq_left hb]; rfl))]
        have hn8 : n.val < 8 := by omega
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with Array.update_spec t i4 _ (by simp; omega) as ⟨a, ha⟩
        step as ⟨n2, hn2⟩
        step as ⟨i5, hi5⟩
        have hcast : (IScalar.hcast UScalarTy.U8 i).val = i.val.toNat := by
          rw [IScalar.hcast_val_eq]
          simp only [UScalarTy.numBits]
          omega
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hi5, hfold, ha, Std.Array.set_val_eq, List.map_set, ht, hcast, hi4, hi3, hn]
          simp [rowStep, hb, Nat.mul_comm]
        · rw [hi5, hfold, hn2, hn]
          simp [rowStep, hb]
      · rw [ite_eq_right (fun h => by
          have := congrArg UScalar.val h; rw [hbit, ite_eq_right hb] at this; simp at this)]
        step as ⟨i3, hi3⟩
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hi3, hfold, ht]; simp [rowStep, hb]
        · rw [hi3, hfold, hn]; simp [rowStep, hb]
    · simp only [WP.spec_ok]
      have : i.val = 8 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hi0, hi8, ht, hn⟩

/-- The outer loop, from mask `m`, finishes the table. -/
private theorem outer_spec (t : Std.Array U8 2048#usize) (m : Usize) (hm : m.val ≤ 256)
    (ht : t.val.map (·.val) = (List.range m.val).foldl (fun t m => rowFill m t) (List.replicate 2048 0)) :
    low.x86_64.mldsa.rej_uniform_table_loop0 t m ⦃ r => r.val.map (·.val) = tableFill ⦄ := by
  unfold low.x86_64.mldsa.rej_uniform_table_loop0
  apply loop.spec_decr_nat (fun x : Std.Array U8 2048#usize × Usize => 256 - x.2.val)
    (fun x => x.2.val ≤ 256 ∧
      x.1.val.map (·.val) = (List.range x.2.val).foldl (fun t m => rowFill m t) (List.replicate 2048 0))
  · rintro ⟨t, m⟩ ⟨hm, ht⟩
    simp only at hm ht
    unfold low.x86_64.mldsa.rej_uniform_table_loop0.body
    simp only
    split_ifs with hlt
    · have hlt' : m.val < 256 := by scalar_tac
      step with inner_spec m hlt' (t.val.map (·.val)) t 0#usize 0#i32 (by simp) (by simp) (by simp)
        (by simp) as ⟨t1, ht1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hm1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ht1, ht]
    · have : m.val = 256 := by scalar_tac
      rw [this] at ht
      simp only [WP.spec_ok]
      exact ht
  · exact ⟨hm, ht⟩

/-- The `const fn` that builds `MLDSA_REJ_UNIFORM_TABLE` builds s2n-bignum's
`mldsa_rej_uniform_table`. -/
theorem rej_uniform_table_spec :
    low.x86_64.mldsa.MLDSA_REJ_UNIFORM_TABLE ⦃ t => t.val.map (·.val) = rejUniformTable ⦄ := by
  unfold low.x86_64.mldsa.MLDSA_REJ_UNIFORM_TABLE low.x86_64.mldsa.rej_uniform_table
  apply WP.spec_mono (outer_spec _ 0#usize (by simp) (by rw [Std.Array.repeat_val, List.map_replicate]; rfl))
  intro r hr
  rw [hr, tableFill_eq]

end rind.x86_64.MlDsaRoutines
