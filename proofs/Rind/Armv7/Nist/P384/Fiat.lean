module
public import Rind.Armv7.Nist.Funs
public import Rind.Nist
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# P-384's fiat-crypto contracts on 32-bit limbs

Copyright (c) 2015-2020 the fiat-crypto authors (see the AUTHORS file).
SPDX-License-Identifier: MIT OR Apache-2.0 OR BSD-1-Clause

At the revision below, each operation's correctness lemma assumes synthesis
succeeds. It applies to the interpreted expression, via `BoundsPipeline_correct`
in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/BoundsPipeline.v.
The Rust printer and preservation of semantics by `admin/import-fiat` are
trusted. `admin/prove quotes` checks each contract and the imported text.

These are the contracts on the stored residues. Decoding multiplies by the
inverse of 2³⁸⁴ modulo the odd modulus. It commutes with addition, subtraction
and negation, and preserves and reflects zero. The select's Coq lemma takes
only `saturated_bounds`, even for the unreduced words of a subtraction.
-/

namespace rind.armv7.nist.P384
open low.generic.limb32

/-- The generated `eval` reads twelve little-endian 32-bit limbs. -/
def eval384 (x : Limbs384) : Nat := Nat.ofDigits (2 ^ 32) (x.val.map (·.val))

/-- `add_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_add adds two field elements in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
///   0 ≤ eval arg2 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = (eval (from_montgomery arg1) + eval (from_montgomery arg2)) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_add(mut out1: &mut fiat_p384_montgomery_domain_field_element, arg1: &fiat_p384_montgomery_domain_field_element, arg2: &fiat_p384_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_add_spec (z x y : Limbs384) (hx : eval384 x < p384) (hy : eval384 y < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_add z x y ⦃ r =>
      eval384 r = (eval384 x + eval384 y) % p384 ⦄

/-- `sub_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_sub subtracts two field elements in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
///   0 ≤ eval arg2 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = (eval (from_montgomery arg1) - eval (from_montgomery arg2)) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_sub(mut out1: &mut fiat_p384_montgomery_domain_field_element, arg1: &fiat_p384_montgomery_domain_field_element, arg2: &fiat_p384_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_sub_spec (z x y : Limbs384) (hx : eval384 x < p384) (hy : eval384 y < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_sub z x y ⦃ r =>
      eval384 r = (eval384 x + p384 - eval384 y) % p384 ⦄

/-- `opp_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_opp negates a field element in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = -eval (from_montgomery arg1) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_opp(mut out1: &mut fiat_p384_montgomery_domain_field_element, arg1: &fiat_p384_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_opp_spec (z x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_opp z x ⦃ r =>
      eval384 r = (p384 - eval384 x) % p384 ⦄

/-- `from_montgomery_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/** The type fiat_p384_non_montgomery_domain_field_element is a field element NOT in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_from_montgomery translates a field element out of the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   eval out1 mod m = (eval arg1 * ((2^32)⁻¹ mod m)^12) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_from_montgomery(mut out1: &mut fiat_p384_non_montgomery_domain_field_element, arg1: &fiat_p384_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_from_montgomery_spec (z x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_from_montgomery z x ⦃ r =>
      eval384 r < p384 ∧ 2 ^ 384 * eval384 r % p384 = eval384 x ⦄

/-- `to_montgomery_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/** The type fiat_p384_non_montgomery_domain_field_element is a field element NOT in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_to_montgomery translates a field element into the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = eval arg1 mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_to_montgomery(mut out1: &mut fiat_p384_montgomery_domain_field_element, arg1: &fiat_p384_non_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_to_montgomery_spec (z x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_to_montgomery z x ⦃ r =>
      eval384 r = 2 ^ 384 * eval384 x % p384 ⦄

/-- `nonzero_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/// The function fiat_p384_nonzero outputs a single non-zero word if the input is non-zero and zero otherwise.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   out1 = 0 ↔ eval (from_montgomery arg1) mod m = 0
///
/// Input Bounds:
///   arg1: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]]
/// Output Bounds:
///   out1: [0x0 ~> 0xffffffff]
#[inline]
pub fn fiat_p384_nonzero(out1: &mut u32, arg1: &[u32; 12]) {
```
-/
@[step]
axiom fiat_p384_nonzero_spec (z : U32) (x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.fiat_p384.fiat_p384_nonzero z x ⦃ r =>
      r.val = 0 ↔ eval384 x = 0 ⦄

/-- `selectznz_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/// The function fiat_p384_selectznz is a multi-limb conditional select.
///
/// Postconditions:
///   out1 = (if arg1 = 0 then arg2 else arg3)
///
/// Input Bounds:
///   arg1: [0x0 ~> 0x1]
///   arg2: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]]
///   arg3: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]]
/// Output Bounds:
///   out1: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]]
#[inline]
pub fn fiat_p384_selectznz(mut out1: &mut [u32; 12], arg1: fiat_p384_u1, arg2: &[u32; 12], arg3: &[u32; 12]) {
```
-/
@[step]
axiom fiat_p384_selectznz_spec (z : Limbs384) (flag : U8) (x y : Limbs384) (hf : flag.val ≤ 1) :
    low.generic.limb32.fiat_p384.fiat_p384_selectznz z flag x y ⦃ r =>
      r = if flag.val = 0 then x else y ⦄

/-- `one_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff (from "2^384 - 2^128 - 2^96 + 2^32 - 1")
/** The type fiat_p384_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_set_one returns the field element one in the Montgomery domain.
///
/// Postconditions:
///   eval (from_montgomery out1) mod m = 1 mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_set_one(mut out1: &mut fiat_p384_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_set_one_spec (z : Limbs384) :
    low.generic.limb32.fiat_p384.fiat_p384_set_one z ⦃ r =>
      eval384 r = 2 ^ 384 % p384 ⦄

/-- `add_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 (from "2^384 - 1388124618062372383947042015309946732620727252194336364173")
/** The type fiat_p384_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_scalar_add adds two field elements in the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
///   0 ≤ eval arg2 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = (eval (from_montgomery arg1) + eval (from_montgomery arg2)) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_scalar_add(mut out1: &mut fiat_p384_scalar_montgomery_domain_field_element, arg1: &fiat_p384_scalar_montgomery_domain_field_element, arg2: &fiat_p384_scalar_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_scalar_add_spec (z x y : Limbs384) (hx : eval384 x < n384) (hy : eval384 y < n384) :
    low.generic.limb32.fiat_p384_scalar.fiat_p384_scalar_add z x y ⦃ r =>
      eval384 r = (eval384 x + eval384 y) % n384 ⦄

/-- `from_montgomery_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 (from "2^384 - 1388124618062372383947042015309946732620727252194336364173")
/** The type fiat_p384_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/** The type fiat_p384_scalar_non_montgomery_domain_field_element is a field element NOT in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_scalar_from_montgomery translates a field element out of the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   eval out1 mod m = (eval arg1 * ((2^32)⁻¹ mod m)^12) mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_scalar_from_montgomery(mut out1: &mut fiat_p384_scalar_non_montgomery_domain_field_element, arg1: &fiat_p384_scalar_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_scalar_from_montgomery_spec (z x : Limbs384) (hx : eval384 x < n384) :
    low.generic.limb32.fiat_p384_scalar.fiat_p384_scalar_from_montgomery z x ⦃ r =>
      eval384 r < n384 ∧ 2 ^ 384 * eval384 r % n384 = eval384 x ⦄

/-- `to_montgomery_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 (from "2^384 - 1388124618062372383947042015309946732620727252194336364173")
/** The type fiat_p384_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/** The type fiat_p384_scalar_non_montgomery_domain_field_element is a field element NOT in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_scalar_to_montgomery translates a field element into the Montgomery domain.
///
/// Preconditions:
///   0 ≤ eval arg1 < m
/// Postconditions:
///   eval (from_montgomery out1) mod m = eval arg1 mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_scalar_to_montgomery(mut out1: &mut fiat_p384_scalar_montgomery_domain_field_element, arg1: &fiat_p384_scalar_non_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_scalar_to_montgomery_spec (z x : Limbs384) (hx : eval384 x < n384) :
    low.generic.limb32.fiat_p384_scalar.fiat_p384_scalar_to_montgomery z x ⦃ r =>
      eval384 r = 2 ^ 384 * eval384 x % n384 ⦄

/-- `one_correct` in https://github.com/mit-plv/fiat-crypto/blob/67316f05d771f7f2db62beede59e9b56406a9efd/src/PushButtonSynthesis/WordByWordMontgomery.v

```rust
//! m = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 (from "2^384 - 1388124618062372383947042015309946732620727252194336364173")
/** The type fiat_p384_scalar_montgomery_domain_field_element is a field element in the Montgomery domain. */
/** Bounds: [[0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff], [0x0 ~> 0xffffffff]] */
/// The function fiat_p384_scalar_set_one returns the field element one in the Montgomery domain.
///
/// Postconditions:
///   eval (from_montgomery out1) mod m = 1 mod m
///   0 ≤ eval out1 < m
///
#[inline]
pub fn fiat_p384_scalar_set_one(mut out1: &mut fiat_p384_scalar_montgomery_domain_field_element) {
```
-/
@[step]
axiom fiat_p384_scalar_set_one_spec (z : Limbs384) :
    low.generic.limb32.fiat_p384_scalar.fiat_p384_scalar_set_one z ⦃ r =>
      eval384 r = 2 ^ 384 % n384 ⦄

end rind.armv7.nist.P384
