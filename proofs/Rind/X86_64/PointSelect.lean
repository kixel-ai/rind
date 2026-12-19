module
public import Rind.X86_64.FunsExternal
public import Rind.RowSelect
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.select
set_option linter.dupNamespace false

/-!
# x86_64 point selection

The x86_64 backend uses s2n-bignum's constant-time row-copy assembly for each
fixed-size table. The one-based API index is translated by the Rust wrapper to
the zero-based row index used by that routine, with wrapping subtraction making
zero and out-of-range indices select no row and therefore return zeros.
-/

namespace rind.x86_64

/-- The CPU dispatch used by callers remains available to their witnesses. -/
def RunsSelect : Prop := True

private theorem select_spec (N : Std.Usize) (z : Std.Array U64 N) (table : Slice U64)
    (index : U8) :
    low.x86_64.bignum_point_select.select N z table index ⦃ r =>
      r.val = tableRow N.val table.val index.val ⦄ := by
  unfold low.x86_64.bignum_point_select.select
  simp

/-- `bignum_aff_point_select_p256` returns row `index` of P-256's table of
8-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p256_spec (_hc : RunsSelect) (z : Std.Array U64 8#usize)
    (table : Slice U64) (index : U8) (hrows : table.length / 8 < 2 ^ 32) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p256 z table index ⦃ r =>
      r.val = tableRow 8 table.val index.val ⦄ := by
  exact select_spec 8#usize z table index

/-- `bignum_aff_point_select_p384` returns row `index` of P-384's table of
12-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p384_spec (_hc : RunsSelect) (z : Std.Array U64 12#usize)
    (table : Slice U64) (index : U8) (hrows : table.length / 12 < 2 ^ 32) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
      r.val = tableRow 12 table.val index.val ⦄ := by
  exact select_spec 12#usize z table index

/-- `bignum_aff_point_select_p521` returns row `index` of P-521's table of
18-word affine points, or zeros. -/
@[step]
theorem bignum_aff_point_select_p521_spec (_hc : RunsSelect) (z : Std.Array U64 18#usize)
    (table : Slice U64) (index : U8) (hrows : table.length / 18 < 2 ^ 32) :
    low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
      r.val = tableRow 18 table.val index.val ⦄ := by
  exact select_spec 18#usize z table index

/-- `bignum_aff_point_select_p384` on P-384's 16-row table. -/
theorem bignum_aff_point_select_p384_rows16 (_hc : RunsSelect) :
    ∀ (z : Std.Array U64 12#usize) (table : Slice U64) (index : U8), table.length = 192 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p384 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (12 * (index.val - 1))).take 12
          else List.replicate 12 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p384_spec True.intro z table index (by rw [h]; decide)
  simpa [tableRow, h] using this

/-- `bignum_aff_point_select_p521` on P-521's 16-row table. -/
theorem bignum_aff_point_select_p521_rows16 (_hc : RunsSelect) :
    ∀ (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8), table.length = 288 →
      low.x86_64.bignum_point_select.bignum_aff_point_select_p521 z table index ⦃ r =>
        r.val = if 1 ≤ index.val ∧ index.val ≤ 16 then (table.val.drop (18 * (index.val - 1))).take 18
          else List.replicate 18 0#u64 ⦄ := by
  intro z table index h
  have := bignum_aff_point_select_p521_spec True.intro z table index (by rw [h]; decide)
  simpa [tableRow, h] using this

end rind.x86_64
