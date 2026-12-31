module
public import Rind.Portable.Edwards32.Funs
public import Rind.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Ed25519's scalar fiat-crypto contracts on 32-bit limbs

Copyright (c) 2015-2020 the fiat-crypto authors (see the AUTHORS file).
SPDX-License-Identifier: MIT OR Apache-2.0 OR BSD-1-Clause

At the revision below, each operation's correctness lemma assumes synthesis
succeeds. It applies to the interpreted expression, via `BoundsPipeline_correct`
in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/BoundsPipeline.v.
The Rust printer and preservation of semantics by `admin/import-fiat` are
trusted. `admin/prove quotes` checks each contract and the imported text.

These are the contracts on the stored residues modulo the base point's order,
which Montgomery's product leaves 2²⁵⁶ times too small.
-/

namespace rind.portable.edwards32

/-- A scalar's 8 saturated limbs, in the Montgomery domain. -/
abbrev Mont := Std.Array U32 8#usize

/-- The generated `eval` of a scalar: its little-endian 32-bit limbs. -/
def montNat (x : Mont) : Nat := Nat.ofDigits (2 ^ 32) (x.val.map (·.val))

/-- `add_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed (from "2^252 + 27742317777372353535851937790883648493")
/** The type fiat_25519_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_25519_scalar_add adds two field elements in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
///   0 ≤ eval arg2 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = (eval (from_montgomery arg1) + eval (from_montgomery arg2)) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_25519_scalar_add(mut out1: &mut fiat_25519_scalar_montgomery_domain_field_element, arg1: &fiat_25519_scalar_montgomery_domain_field_element, arg2: &fiat_25519_scalar_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_25519_scalar_add_spec (z x y : Mont) (hx : montNat x < n25519) (hy : montNat y < n25519) :
    low.portable.curve25519.scalar.fiat_25519_scalar_add z x y ⦃ r =>
      montNat r = (montNat x + montNat y) % n25519 ⦄

/-- `mul_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed (from "2^252 + 27742317777372353535851937790883648493")
/** The type fiat_25519_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_25519_scalar_mul multiplies two field elements in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
///   0 ≤ eval arg2 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = (eval (from_montgomery arg1) * eval (from_montgomery arg2)) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_25519_scalar_mul(mut out1: &mut fiat_25519_scalar_montgomery_domain_field_element, arg1: &fiat_25519_scalar_montgomery_domain_field_element, arg2: &fiat_25519_scalar_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_25519_scalar_mul_spec (z x y : Mont) (hx : montNat x < n25519) (hy : montNat y < n25519) :
    low.portable.curve25519.scalar.fiat_25519_scalar_mul z x y ⦃ r =>
      montNat r < n25519 ∧ 2 ^ 256 * montNat r % n25519 = montNat x * montNat y % n25519 ⦄

end rind.portable.edwards32
