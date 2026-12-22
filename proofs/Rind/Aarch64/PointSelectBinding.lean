module
public import Rind.Abi
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.PointSelectLayout
public import Rind.Aarch64.SailCallLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open Aeneas Aeneas.Std VG rind.aarch64.asm

/-!
# P-521's comb select, as Rust calls it

`bignum_aff_point_select_p521` asserts the table's 288 words, then passes the
routine the output's address in X0, the table's in X1, and the index,
zero-extended, in X2. `admin/prove` fails unless this quote is still that
Rust:

```rust
pub(crate) fn bignum_aff_point_select_p521(z: &mut [u64; 18], table: &[u64], index: u8) {
    assert!(table.len() == 288);
    // SAFETY: `z` is the 18 words the routine writes and `table` the 288 it
    // reads, and rind requires NEON.
    unsafe {
        asm_call!(unsafe extern "C" bignum_aff_point_select_p521_neon(z, table.as_ptr(), u64::from(index)))
    }
}

```
-/

namespace rind.aarch64.pointSelect

/-- The little-endian words `xs` from `a`. -/
def Words (m : Mem) (a : Addr) (xs : List U64) : Prop :=
  ∀ i (hi : i < xs.length), m.read (a + BitVec.ofNat 64 (8 * i)) 8 = xs[i].bv

/-- The entry the call makes: the table readable and `z` writable, as the
borrows give them, the table's words from X1, and the index in X2. -/
structure Arguments (table : Slice U64) (index : U8) (s : S) : Prop where
  pre : Pre s
  table : Words s.vg.mem (s.vg.gpr .x1) table.val
  index : s.vg.gpr .x2 = index.bv.setWidth 64

/-- Rust reads `z` back from X0's 18 words. -/
def call (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8) :
    ArmPilot.Routine.SailCall (Std.Array U64 18#usize) where
  rust := low.aarch64.bignum_point_select.bignum_aff_point_select_p521 z table index
  code := Rind.AArch64.PointSelect.prog
  entry := Arguments table index
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧ abi.Outside [out s] s.vg.mem u.vg.mem
  output s u r := Words u.vg.mem (s.vg.gpr .x0) r.val

end rind.aarch64.pointSelect
