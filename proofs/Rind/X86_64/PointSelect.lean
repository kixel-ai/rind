module
public import Rind.X86_64.CopyRowSpec
public import Rind.X86_64.PointSelectModel
public import Rind.X86_64.S2nRsa
public import Rind.RsaLemmas
public import Rind.RowSelect
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.select
set_option linter.dupNamespace false

/-!
# x86_64 point selection

The one-based index is converted to a safe zero-based index before
dispatch. Invalid indices read row zero and the final mask clears it.
The quote covers the slice wrapper shared with RSA and the three
fixed-size point tables.

```rust
pub(crate) fn copy_row(
    z: &mut [u64],
    table: &[u64],
    height: u64,
    idx: u64,
    _token: super::cpu::HaveAvx2,
) {
    assert!(height.checked_mul(z.len() as u64) == Some(table.len() as u64));
    // SAFETY: the slices satisfy the routine's exact row-layout contract.
    unsafe { copy_row_avx2(z.as_mut_ptr(), table.as_ptr(), height, z.len() as u64, idx) }
}

fn select<const N: usize>(z: &mut [u64; N], table: &[u64], height: u64, index: u8) {
    // Derive all-ones exactly when the one-based index is in range. The
    // arithmetic is branchless so malformed indices cannot affect control flow.
    let index64 = u64::from(index);
    let nonzero_mask = 0u64.wrapping_sub((index64 | index64.wrapping_neg()) >> 63);
    let le_mask = 0u64.wrapping_sub(1 ^ (height.wrapping_sub(index64) >> 63));
    let mask = nonzero_mask & le_mask;
    let safe_idx = u64::from(index.wrapping_sub(1)) & mask;
    if N < 16 {
        bignum_copy_row_from_table(z, table, height, N as u64, safe_idx);
    } else if let Some(token) = HaveAvx2::check() {
        copy_row(z, table, height, safe_idx, token);
    } else {
        bignum_copy_row_from_table(z, table, height, N as u64, safe_idx);
    }
    for word in z {
        *word &= mask;
    }
}

pub(crate) fn bignum_aff_point_select_p384(z: &mut [u64; 12], table: &[u64], index: u8) {
    select(z, table, 16, index)
}

pub(crate) fn bignum_aff_point_select_p256(z: &mut [u64; 8], table: &[u64], index: u8) {
    select(z, table, 64, index)
}

pub(crate) fn bignum_aff_point_select_p521(z: &mut [u64; 18], table: &[u64], index: u8) {
    select(z, table, 16, index)
}

```
-/

namespace rind.x86_64

def RunsSelect : Prop := ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t

private def MaskOK (h : U64) (i : U8) : Prop :=
  pointMask h i = (if 1 ≤ i.val ∧ i.val ≤ h.val then BitVec.allOnes 64 else 0) ∧
  (pointIndex h i).val = (if 1 ≤ i.val ∧ i.val ≤ h.val then i.val - 1 else 0)

-- The complete input space of the Rust u8, at both table heights.
set_option maxHeartbeats 4000000 in
private theorem masks (h : U64) (hh : h = 16#u64 ∨ h = 64#u64) (i : U8) : MaskOK h i := by
  have all : ∀ j : Fin 256, MaskOK 16#u64 ⟨⟨j⟩⟩ ∧ MaskOK 64#u64 ⟨⟨j⟩⟩ := by
    unfold MaskOK
    decide +kernel
  rcases hh with rfl | rfl
  · exact (all i.bv.toFin).1
  · exact (all i.bv.toFin).2

private theorem select_spec (cpu : RunsSelect) (N : Std.Usize) (z : Std.Array U64 N)
    (table : Slice U64) (height : U64) (index : U8) (hh : height = 16#u64 ∨ height = 64#u64)
    (pos : 0 < N.val) (size : table.length = height.val*N.val) (small : 8*table.length < 2^64) :
    low.x86_64.bignum_point_select.select N z table height index ⦃ r =>
      r.val = tableRow N.val table.val index.val ⦄ := by
  have nz : 0 < height.val := by rcases hh with rfl | rfl <;> decide
  have bound := Nat.mul_le_mul_right N.val nz
  rw [Nat.one_mul] at bound
  have len : z.to_slice.length = N.val := by simp
  have hs : 8*z.to_slice.length < 2^64 := by omega
  have ht : table.length = height.val * z.to_slice.length := by rw [len, size]
  let i := pointIndex height index
  have hi_def : pointIndex height index = i := rfl
  obtain ⟨hm, hi⟩ := masks height hh index
  have safe : i.val < height.val := by unfold i; rw [hi]; split <;> omega
  obtain ⟨t, check⟩ := cpu
  have row : (if N.val < 16 then
      low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
        z.to_slice table height ⟨BitVec.ofNat 64 N.val⟩ i
    else match t with
      | some token => low.x86_64.bignum_copy_row_from_table_avx2.copy_row z.to_slice table height i token
      | none =>
        low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
          z.to_slice table height ⟨BitVec.ofNat 64 N.val⟩ i) ⦃ r =>
      r.val.length = N.val ∧ r.val = (table.val.drop (i.val*N.val)).take N.val ⦄ := by
    by_cases hn : N.val < 16
    · simp [hn]
      let w : U64 := ⟨BitVec.setWidth 64 N.bv⟩
      have hw : w.val = N.val := by
        show (BitVec.setWidth 64 N.bv).toNat = N.val
        rw [BitVec.toNat_setWidth]
        rw [UScalar.bv_toNat]
        apply Nat.mod_eq_of_lt
        have h := N.hBounds
        rcases System.Platform.numBits_eq with hbits | hbits <;>
          simp only [UScalarTy.numBits, hbits] at h ⊢ <;> omega
      apply WP.spec_mono (bignum_copy_row_from_table_unchecked_spec z.to_slice table height w i
        (len.trans hw.symm) (by rw [hw, size]) (by omega) safe)
      rintro r ⟨hr, hv⟩
      have hr' : r.val.length = N.val := hr.trans len
      refine ⟨hr', rind.spec.rsa.wordsNat_inj _ _ ?_ (by rwa [hw] at hv)⟩
      have enough := Nat.mul_le_mul_right N.val safe
      rw [Nat.succ_mul] at enough
      change table.val.length = _ at size
      rw [hr', List.length_take, List.length_drop, size]; omega
    · simp [hn]
      cases t with
      | some token =>
        apply WP.spec_mono (copy_row_spec _ _ _ _ token check ht hs small)
        intro r h
        exact ⟨h.1.trans len, by rw [h.2, ite_eq_left safe, len]⟩
      | none =>
        let w : U64 := ⟨BitVec.setWidth 64 N.bv⟩
        have hw : w.val = N.val := by
          show (BitVec.setWidth 64 N.bv).toNat = N.val
          rw [BitVec.toNat_setWidth]
          rw [UScalar.bv_toNat]
          apply Nat.mod_eq_of_lt
          have h := N.hBounds
          rcases System.Platform.numBits_eq with hbits | hbits <;>
            simp only [UScalarTy.numBits, hbits] at h ⊢ <;> omega
        apply WP.spec_mono (bignum_copy_row_from_table_unchecked_spec z.to_slice table height w i
          (len.trans hw.symm) (by rw [hw, size]) (by omega) safe)
        rintro r ⟨hr, hv⟩
        have hr' : r.val.length = N.val := hr.trans len
        refine ⟨hr', rind.spec.rsa.wordsNat_inj _ _ ?_ (by rwa [hw] at hv)⟩
        have enough := Nat.mul_le_mul_right N.val safe
        rw [Nat.succ_mul] at enough
        change table.val.length = _ at size
        rw [hr', List.length_take, List.length_drop, size]; omega
  unfold low.x86_64.bignum_point_select.select
  by_cases hn : N.val < 16
  · simp only [hn, ↓reduceIte, hi_def] at row ⊢
    apply WP.spec_bind row
    rintro r ⟨hr, hv⟩
    have hr0 : r.val.length = N.val := hr
    simp [hr0, WP.spec_ok, Std.Array.from_val]
    change table.val.length = _ at size
    rw [tableRow, size, Nat.mul_div_cancel _ pos, hm]
    by_cases valid : 1 ≤ index.val ∧ index.val ≤ height.val
    · rw [ite_eq_left valid, ite_eq_left valid, hv]
      simp [i, hi, valid, Nat.mul_comm]
    · simp [valid, List.map_const', hr]
      exact .inr rfl
  · simp only [hn, ↓reduceIte, hi_def] at row ⊢
    rw [check, bind_ok]
    cases t <;> simp only [↓reduceIte] at row ⊢ <;>
      apply WP.spec_bind row <;>
      rintro r ⟨hr, hv⟩
    all_goals
      have hr0 : r.val.length = N.val := hr
      change (if h : r.val.length = N.val then _ else _) ⦃_⦄
      rw [dite_eq_left hr0]
      simp only [WP.spec_ok, Std.Array.from_val]
      change table.val.length = _ at size
      rw [tableRow, size, Nat.mul_div_cancel _ pos, hm]
      by_cases valid : 1 ≤ index.val ∧ index.val ≤ height.val
      · rw [ite_eq_left valid, ite_eq_left valid, hv]
        simp [i, hi, valid, Nat.mul_comm]
      · simp [valid, List.map_const', hr]
        exact .inr rfl

/-- `bignum_aff_point_select_p256` returns row `index` of P-256's table of
8-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p256_spec (cpu : RunsSelect) (z : Std.Array U64 8#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 512) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p256 z table index ⦃ r =>
      r.val = tableRow 8 table.val index.val ⦄ := by
  exact select_spec cpu 8#usize z table 64#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p384` returns row `index` of P-384's table of
12-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p384_spec (cpu : RunsSelect) (z : Std.Array U64 12#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 192) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
      r.val = tableRow 12 table.val index.val ⦄ := by
  exact select_spec cpu 12#usize z table 16#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p521` returns row `index` of P-521's table of
18-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p521_spec (cpu : RunsSelect) (z : Std.Array U64 18#usize)
    (table : Slice U64) (index : U8) (hrows : table.length = 288) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
      r.val = tableRow 18 table.val index.val ⦄ := by
  exact select_spec cpu 18#usize z table 16#u64 index (by decide) (by decide) hrows
    (by rw [hrows]; decide)

/-- `bignum_aff_point_select_p384` on P-384's 16-row table. -/
theorem bignum_aff_point_select_p384_rows16 (cpu : RunsSelect) :
    ∀ (z : Std.Array U64 12#usize) (table : Slice U64) (index : U8), table.length = 192 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
          else List.replicate 12 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p384_spec cpu z table index h
  simpa [tableRow, h] using this

/-- `bignum_aff_point_select_p521` on P-521's 16-row table. -/
theorem bignum_aff_point_select_p521_rows16 (cpu : RunsSelect) :
    ∀ (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8), table.length = 288 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
          else List.replicate 18 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p521_spec cpu z table index h
  simpa [tableRow, h] using this

end rind.x86_64
