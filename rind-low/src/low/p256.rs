// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! P-256's generator table, here rather than in `rind::mid::p256`, which
//! re-exports it, so that `x86_64::vg::vg_p256_mul_base_adx` links the same
//! copy without a dependency on rind. Charon translates it, so Lean's
//! `P256Table.lean` proves the entries `admin/p256-precomp` writes.

/// 37 rows of the 64 multiples `i * 2^(7 * j) * G`, one row per 7-bit window.
///
/// 37 := 256 / 7 + 1, as Booth recoding carries into a window above the top bit.
///
/// On a cache line's boundary: pyca/verified-garbage's `d·G` reads the table
/// too, 32 bytes at a time, and measured 1.3% slower where those loads
/// crossed lines.
#[cfg(rind_backend = "x86_64")]
#[repr(C, align(64))]
pub(crate) struct AffineMontPointTable(pub(crate) [[u64; 512]; 37]);

/// 43 rows of the 32 multiples `i * 2^(6 * j) * G`, one row per 6-bit window.
///
/// 43 := 256 / 6 + 1, as Booth recoding carries into a window above the top bit.
#[cfg(not(rind_backend = "x86_64"))]
pub(crate) type AffineMontPointTable = [[u64; 256]; 43];

pub(crate) mod precomp;
