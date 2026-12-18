// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind's low layer: the assembly, tables, and arithmetic every rind
//! primitive runs on, and the only `unsafe` code rind has.
//!
//! An internal crate of [rind](https://crates.io/crates/rind), released with
//! it at the same version, which rind pins exactly. Its items are hidden and
//! may change in any release: depend on rind instead.
//!
//! It is its own crate so that an edit to rind's pure-Rust layers rebuilds
//! none of this one.
// Unit tests, and rind's through `__test`, run on hosted targets and keep
// `std`'s prelude: the test hooks read the environment and keep thread-locals.
#![cfg_attr(not(any(test, feature = "__test")), no_std)]
#![allow(
    clippy::too_many_arguments,
    reason = "assembly ports take their operands flat, as the C sources do"
)]
// Lints on the shape and docs of an API other crates build on. This crate's
// items are `pub` only so rind, which pins it exactly, can call them.
#![allow(
    clippy::len_without_is_empty,
    clippy::missing_safety_doc,
    clippy::new_without_default,
    clippy::should_implement_trait,
    reason = "rind-low's items are rind's internal interface, hidden from docs"
)]
#![forbid(unused_must_use)]
#![warn(
    clippy::alloc_instead_of_core,
    clippy::let_underscore_must_use,
    clippy::ptr_as_ptr,
    clippy::ptr_cast_constness,
    clippy::std_instead_of_core,
    clippy::undocumented_unsafe_blocks,
    clippy::upper_case_acronyms,
    clippy::use_self,
    elided_lifetimes_in_paths,
    trivial_numeric_casts,
    unused_import_braces,
    unused_extern_crates,
    unused_qualifications
)]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
#![cfg_attr(target_arch = "xtensa", feature(asm_experimental_arch))]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used
)]
#![cfg_attr(not(test), warn(clippy::arithmetic_side_effects))]

extern crate alloc;

// Only where a build needs an operating system: aarch64's run-time CPU
// detection and the `RIND_CPU_DISABLE_*` switches of debug builds.
// `rind_std` (build.rs) marks the targets that have it.
#[cfg(all(
    not(any(test, feature = "__test")),
    rind_std,
    any(
        debug_assertions,
        rind_cpu_disable,
        rind_abi_check,
        rind_backend = "aarch64"
    )
))]
extern crate std;

/// Low level operations, which only rind calls.
///
/// Examples: elliptic curve field operations, bignum arithmetic.
#[doc(hidden)]
pub mod low;

/// Test infrastructure.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
