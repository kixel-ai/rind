module
public import Rind.Curve448
public import Rind.Bytes
public import Rind.X86_64.P448.Funs
@[expose] public section
open rind.x86_64.p448
open Aeneas Aeneas.Std Result rind.spec

/-!
# Curve448's fiat-crypto contracts on 64-bit limbs

Copyright (c) 2015-2020 the fiat-crypto authors (see the AUTHORS file).
SPDX-License-Identifier: MIT OR Apache-2.0 OR BSD-1-Clause

At the revision below, each operation's correctness lemma assumes synthesis
succeeds. It applies to the interpreted expression, via `BoundsPipeline_correct`
in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/BoundsPipeline.v.
The Rust printer and preservation of semantics by `admin/import-fiat` are
trusted. `admin/prove quotes` checks each contract and the imported text.
-/

namespace rind.x86_64.curve448
open low.p448.fiat

/-- Tight 8×56-bit Curve448 field element (`low::p448::Field`). -/
abbrev Field := fiat_p448_tight_field_element

/-- Loose 8×56-bit Curve448 field element (`low::p448::Loose`). -/
abbrev Loose := fiat_p448_loose_field_element

/-- Natural-number value of an 8×56-bit limb array (fiat-crypto's `eval`). -/
def feNat (a : Std.Array U64 8#usize) : Nat :=
  (a.val[0]!).val +
  2 ^ 56  * (a.val[1]!).val +
  2 ^ 112 * (a.val[2]!).val +
  2 ^ 168 * (a.val[3]!).val +
  2 ^ 224 * (a.val[4]!).val +
  2 ^ 280 * (a.val[5]!).val +
  2 ^ 336 * (a.val[6]!).val +
  2 ^ 392 * (a.val[7]!).val

/-- Value of an 8×56-bit field element in `ZMod p448`. -/
def feVal (a : Std.Array U64 8#usize) : ZMod p448 := (feNat a : ZMod p448)

/-- Tight limb bound matching fiat-crypto's `[0x0 ~> 0x100000000000000]`. -/
def FeTight (a : Field) : Prop :=
  ∀ i : Nat, i < 8 → (a.val[i]!).val ≤ 2 ^ 56

/-- Loose limb bound matching fiat-crypto's `[0x0 ~> 0x300000000000000]`. -/
def FeLoose (a : Loose) : Prop :=
  ∀ i : Nat, i < 8 → (a.val[i]!).val ≤ 3 * 2 ^ 56

/-- `add_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000]] */
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_add adds two field elements.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 + eval arg2) mod m
///
#[inline]
pub fn fiat_p448_add(mut out1: &mut fiat_p448_loose_field_element, arg1: &fiat_p448_tight_field_element, arg2: &fiat_p448_tight_field_element) {
```
-/
@[step]
axiom fiat_p448_add_spec (z : Loose) (x y : Field) (hx : FeTight x) (hy : FeTight y) :
    low.p448.fiat.fiat_p448_add z x y ⦃ r =>
      FeLoose r ∧ feVal r = feVal x + feVal y ⦄

/-- `sub_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000]] */
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_sub subtracts two field elements.
///
/// Postconditions:
///   eval out1 mod m = (eval arg1 - eval arg2) mod m
///
#[inline]
pub fn fiat_p448_sub(mut out1: &mut fiat_p448_loose_field_element, arg1: &fiat_p448_tight_field_element, arg2: &fiat_p448_tight_field_element) {
```
-/
@[step]
axiom fiat_p448_sub_spec (z : Loose) (x y : Field) (hx : FeTight x) (hy : FeTight y) :
    low.p448.fiat.fiat_p448_sub z x y ⦃ r =>
      FeLoose r ∧ feVal r = feVal x - feVal y ⦄

/-- `opp_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000]] */
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_opp negates a field element.
///
/// Postconditions:
///   eval out1 mod m = -eval arg1 mod m
///
#[inline]
pub fn fiat_p448_opp(mut out1: &mut fiat_p448_loose_field_element, arg1: &fiat_p448_tight_field_element) {
```
-/
@[step]
axiom fiat_p448_opp_spec (z : Loose) (x : Field) (hx : FeTight x) :
    low.p448.fiat.fiat_p448_opp z x ⦃ r =>
      FeLoose r ∧ feVal r = -feVal x ⦄

/-- `carry_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000]] */
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_carry reduces a field element.
///
/// Postconditions:
///   eval out1 mod m = eval arg1 mod m
///
#[inline]
pub fn fiat_p448_carry(mut out1: &mut fiat_p448_tight_field_element, arg1: &fiat_p448_loose_field_element) {
```
-/
@[step]
axiom fiat_p448_carry_spec (z : Field) (x : Loose) (hx : FeLoose x) :
    low.p448.fiat.fiat_p448_carry z x ⦃ r =>
      FeTight r ∧ feVal r = feVal x ⦄

/-- `relax_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_loose_field_element is a field element with loose bounds. */
/** Bounds: [[0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000], [0x0 ~> 0x300000000000000]] */
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_relax is the identity function converting from tight field elements to loose field elements.
///
/// Postconditions:
///   out1 = arg1
///
#[inline]
pub fn fiat_p448_relax(mut out1: &mut fiat_p448_loose_field_element, arg1: &fiat_p448_tight_field_element) {
```
-/
@[step]
axiom fiat_p448_relax_spec (z : Loose) (x : Field) (hx : FeTight x) :
    low.p448.fiat.fiat_p448_relax z x ⦃ r =>
      r = x ∧ FeLoose r ⦄

/-- `selectznz_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/// The function fiat_p448_selectznz is a multi-limb conditional select.
///
/// Postconditions:
///   out1 = (if arg1 = 0 then arg2 else arg3)
///
/// Input Bounds:
///   arg1: [0x0 ~> 0x1]
///   arg2: [[0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff]]
///   arg3: [[0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff]]
/// Output Bounds:
///   out1: [[0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff], [0x0 ~> 0xffffffffffffffff]]
#[inline]
pub fn fiat_p448_selectznz(mut out1: &mut [u64; 8], arg1: fiat_p448_u1, arg2: &[u64; 8], arg3: &[u64; 8]) {
```
-/
@[step]
axiom fiat_p448_selectznz_spec (z : Std.Array U64 8#usize) (flag : U8) (x y : Std.Array U64 8#usize)
    (hflag : flag.val ≤ 1) :
    low.p448.fiat.fiat_p448_selectznz z flag x y ⦃ r =>
      r = if flag.val = 0 then x else y ⦄

/-- `from_bytes_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_from_bytes deserializes a field element from bytes in little-endian order.
///
/// Postconditions:
///   eval out1 mod m = bytes_eval arg1 mod m
///
/// Input Bounds:
///   arg1: [[0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff]]
#[inline]
pub fn fiat_p448_from_bytes(mut out1: &mut fiat_p448_tight_field_element, arg1: &[u8; 56]) {
```
-/
@[step]
axiom fiat_p448_from_bytes_spec (z : Field) (x : Std.Array U8 56#usize) :
    low.p448.fiat.fiat_p448_from_bytes z x ⦃ r =>
      FeTight r ∧ feVal r = (leNat x.val : ZMod p448) ⦄

/-- `to_bytes_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/UnsaturatedSolinas.v

```rust
//! s-c = 2^448 - [(2^224, 1), (1, 1)] (from "2^448 - 2^224 - 1")
/** The type fiat_p448_tight_field_element is a field element with tight bounds. */
/** Bounds: [[0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000], [0x0 ~> 0x100000000000000]] */
/// The function fiat_p448_to_bytes serializes a field element to bytes in little-endian order.
///
/// Postconditions:
///   out1 = map (λ x, ⌊((eval arg1 mod m) mod 2^(8 * (x + 1))) / 2^(8 * x)⌋) [0..55]
///
/// Output Bounds:
///   out1: [[0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff], [0x0 ~> 0xff]]
#[inline]
pub fn fiat_p448_to_bytes(mut out1: &mut [u8; 56], arg1: &fiat_p448_tight_field_element) {
```
-/
@[step]
axiom fiat_p448_to_bytes_spec (z : Std.Array U8 56#usize) (x : Field) (hx : FeTight x) :
    low.p448.fiat.fiat_p448_to_bytes z x ⦃ r =>
      leNat r.val = feNat x % p448 ⦄

end rind.x86_64.curve448
