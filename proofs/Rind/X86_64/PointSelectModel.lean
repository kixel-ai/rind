module
public import Rind.X86_64.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-! Aeneas leaves the low-level x86 dispatcher opaque because its `crate::low`
module is intentionally excluded from the base translation. This small model
quotes the plain Rust selector and is accounted for as a non-trivial hand model.

```rust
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

/-- The branchless one-based range test in bignum_point_select::select. -/
def pointMask (height : Std.U64) (index : Std.U8) : BitVec 64 :=
  let i := index.bv.setWidth 64
  (0 - ((i ||| (0 - i)) >>> 63)) &&& (0 - (1 ^^^ ((height.bv - i) >>> 63)))

def pointIndex (height : Std.U64) (index : Std.U8) : Std.U64 :=
  ⟨(index.bv - 1).setWidth 64 &&& pointMask height index⟩

def low.x86_64.bignum_point_select.select (N : Std.Usize) (z : Array Std.U64 N)
    (table : Slice Std.U64) (height : Std.U64) (index : Std.U8) : Result (Array Std.U64 N) := do
  let i := pointIndex height index
  let row ← if N.val < 16 then
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
      z.to_slice table height ⟨BitVec.ofNat 64 N.val⟩ i
  else do
    let cpu ← low.x86_64.cpu.HaveAvx2.check
    match cpu with
    | some token => low.x86_64.bignum_copy_row_from_table_avx2.copy_row z.to_slice table height i token
    | none =>
        low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
          z.to_slice table height ⟨BitVec.ofNat 64 N.val⟩ i
  if h : row.val.length = N.val then
    ok (Std.Array.from (row.val.map fun w => (⟨(show BitVec 64 from w.bv) &&& pointMask height index⟩ : Std.U64))
      (by rw [List.length_map, h]))
  else fail .panic

/-- `bignum_aff_point_select_p256`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p256 (z : Array Std.U64 8#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 8#usize) :=
  low.x86_64.bignum_point_select.select 8#usize z table 64#u64 index

/-- `bignum_aff_point_select_p384`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p384 (z : Array Std.U64 12#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 12#usize) :=
  low.x86_64.bignum_point_select.select 12#usize z table 16#u64 index

/-- `bignum_aff_point_select_p521`. -/
def low.x86_64.bignum_point_select.bignum_aff_point_select_p521 (z : Array Std.U64 18#usize)
    (table : Slice Std.U64) (index : Std.U8) : Result (Array Std.U64 18#usize) :=
  low.x86_64.bignum_point_select.select 18#usize z table 16#u64 index

end rind.x86_64
