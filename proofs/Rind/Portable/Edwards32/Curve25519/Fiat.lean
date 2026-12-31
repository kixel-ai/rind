module
public import Rind.Portable.Edwards32.Funs
public import Rind.Radix25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Curve25519's fiat-crypto contracts on 32-bit limbs

Copyright (c) 2015-2020 the fiat-crypto authors (see the AUTHORS file).
SPDX-License-Identifier: MIT OR Apache-2.0 OR BSD-1-Clause

At the revision below, each operation's correctness lemma assumes synthesis
succeeds. It applies to the interpreted expression, via `BoundsPipeline_correct`
in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/BoundsPipeline.v.
The Rust printer and preservation of semantics by `admin/import-fiat` are
trusted. `admin/prove quotes` checks each contract and the imported text.

The field's two types share an array representation. Bounds include the
endpoint, so even a tight element need not be reduced.
-/

namespace rind.portable.edwards32

/-- A limb of a field element. -/
abbrev Limb := U32

/-- The limbs of a field element. -/
abbrev nLimbs : Nat := 10

/-- A field element's limbs, tight or loose. -/
abbrev Fe := Std.Array Limb 10#usize

/-- The limbs of a comb table's row: `y + x`, `y - x`, and `2dxy`. -/
abbrev Row := Std.Array Limb 30#usize

/-- One of the comb's eight tables: four blocks of eight rows. -/
abbrev Comb := Std.Array Limb 960#usize

/-- A verification table: 64 rows of odd multiples. -/
abbrev BaseTable := Std.Array Limb 1920#usize

/-- The number that limbs hold: the generated `eval`. -/
def limbsNat (l : List Limb) : Nat := evalRadix nLimbs 0 (l.map (·.val))

/-- The residue of a field element. -/
def fe (x : Fe) : ZMod p25519 := limbsNat x.val

/-- The exact inclusive bounds of `fiat_25519_tight_field_element`. -/
def Tight (x : Fe) : Prop := ∀ i < nLimbs, x.val[i]!.val ≤ tight25519 nLimbs i

/-- The exact inclusive bounds of `fiat_25519_loose_field_element`. -/
def Loose (x : Fe) : Prop := ∀ i < nLimbs, x.val[i]!.val ≤ 3 * tight25519 nLimbs i

theorem Tight.loose {x : Fe} (h : Tight x) : Loose x := fun i hi => (h i hi).trans (by omega)

/-- `add_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_add adds two field elements.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 + eval arg2) mod m
///
#[inline]
pub fn fiat_25519_add(mut out1: &mut fiat_25519_loose_field_element, arg1: &fiat_25519_tight_field_element, arg2: &fiat_25519_tight_field_element) {
```
-/
@[step]
axiom fiat_25519_add_spec (z x y : Fe) (hx : Tight x) (hy : Tight y) :
    low.portable.curve25519.field.fiat_25519_add z x y ⦃ r =>
      Loose r ∧ fe r = fe x + fe y ⦄

/-- `sub_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_sub subtracts two field elements.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 - eval arg2) mod m
///
#[inline]
pub fn fiat_25519_sub(mut out1: &mut fiat_25519_loose_field_element, arg1: &fiat_25519_tight_field_element, arg2: &fiat_25519_tight_field_element) {
```
-/
@[step]
axiom fiat_25519_sub_spec (z x y : Fe) (hx : Tight x) (hy : Tight y) :
    low.portable.curve25519.field.fiat_25519_sub z x y ⦃ r =>
      Loose r ∧ fe r = fe x - fe y ⦄

/-- `opp_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_opp negates a field element.
///
/// Postconditions:
///   eval out1 mod m = -eval arg1 mod m
///
#[inline]
pub fn fiat_25519_opp(mut out1: &mut fiat_25519_loose_field_element, arg1: &fiat_25519_tight_field_element) {
```
-/
@[step]
axiom fiat_25519_opp_spec (z x : Fe) (hx : Tight x) :
    low.portable.curve25519.field.fiat_25519_opp z x ⦃ r =>
      Loose r ∧ fe r = -fe x ⦄

/-- `carry_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_carry reduces a field element.
///
/// Postconditions:
///   eval out1 mod m = eval arg1 mod m
///
#[inline]
pub fn fiat_25519_carry(mut out1: &mut fiat_25519_tight_field_element, arg1: &fiat_25519_loose_field_element) {
```
-/
@[step]
axiom fiat_25519_carry_spec (z x : Fe) (hx : Loose x) :
    low.portable.curve25519.field.fiat_25519_carry z x ⦃ r =>
      Tight r ∧ fe r = fe x ⦄

/-- `carry_mul_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_carry_mul multiplies two field elements and reduces the result.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 * eval arg2) mod m
///
#[inline]
pub fn fiat_25519_carry_mul(mut out1: &mut fiat_25519_tight_field_element, arg1: &fiat_25519_loose_field_element, arg2: &fiat_25519_loose_field_element) {
```
-/
@[step]
axiom fiat_25519_carry_mul_spec (z x y : Fe) (hx : Loose x) (hy : Loose y) :
    low.portable.curve25519.field.fiat_25519_carry_mul z x y ⦃ r =>
      Tight r ∧ fe r = fe x * fe y ⦄

/-- `carry_square_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_carry_square squares a field element and reduces the result.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 * eval arg1) mod m
///
#[inline]
pub fn fiat_25519_carry_square(mut out1: &mut fiat_25519_tight_field_element, arg1: &fiat_25519_loose_field_element) {
```
-/
@[step]
axiom fiat_25519_carry_square_spec (z x : Fe) (hx : Loose x) :
    low.portable.curve25519.field.fiat_25519_carry_square z x ⦃ r =>
      Tight r ∧ fe r = fe x * fe x ⦄

/-- `carry_scmul_const_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000], [0x0 ~> 0xc000000], [0x0 ~> 0x6000000]] */
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_carry_scmul_121666 multiplies a field element by 121666 and reduces the result.
///
/// Postconditions:
///   eval out1 mod m = (121666 * eval arg1) mod m
///
#[inline]
pub fn fiat_25519_carry_scmul_121666(mut out1: &mut fiat_25519_tight_field_element, arg1: &fiat_25519_loose_field_element) {
```
-/
@[step]
axiom fiat_25519_carry_scmul_121666_spec (z x : Fe) (hx : Loose x) :
    low.portable.curve25519.field.fiat_25519_carry_scmul_121666 z x ⦃ r =>
      Tight r ∧ fe r = 121666 * fe x ⦄

/-- `to_bytes_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_to_bytes serializes a field element to bytes in little-endian order.
///
/// Postconditions:
///   out1 = map (λ x, ⌊((eval arg1 mod m) mod 2^(8 * (x + 1))) / 2^(8 * x)⌋) [0..31]
///
/// Output Bounds:
///   out1: [[0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0x7f]]
#[inline]
pub fn fiat_25519_to_bytes(mut out1: &mut [u8; 32], arg1: &fiat_25519_tight_field_element) {
```
-/
@[step]
axiom fiat_25519_to_bytes_spec (z : Std.Array U8 32#usize) (x : Fe) (hx : Tight x) :
    low.portable.curve25519.field.fiat_25519_to_bytes z x ⦃ r =>
      leNat r.val = (fe x).val ⦄

/-- `from_bytes_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^255 - [(1, 19)] (from "2^255 - 19")
/** The type fiat_25519_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000], [0x0 ~> 0x4000000], [0x0 ~> 0x2000000]] */
/// The function fiat_25519_from_bytes deserializes a field element from bytes in little-endian order.
///
/// Postconditions:
///   eval out1 mod m = bytes_eval arg1 mod m
///
/// Input Bounds:
///   arg1: [[0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0x7f]]
#[inline]
pub fn fiat_25519_from_bytes(mut out1: &mut fiat_25519_tight_field_element, arg1: &[u8; 32]) {
```
-/
@[step]
axiom fiat_25519_from_bytes_spec (z : Fe) (x : Std.Array U8 32#usize) (hx : x.val[31]!.val ≤ 0x7f) :
    low.portable.curve25519.field.fiat_25519_from_bytes z x ⦃ r =>
      Tight r ∧ fe r = (leNat x.val : ZMod p25519) ⦄

end rind.portable.edwards32
