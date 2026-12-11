# [S] Externalize verified-garbage byte tables into include_bytes! blobs if measured faster

## Goal

Measure the actual compile-time and peak-RSS share of `rind`'s ~144k lines of `verified-garbage` byte-string constant tables (`vg_*_table.rs`), and if externalizing them to raw `.bin` files via `include_bytes!()` measurably reduces `rind --lib` parse/expand time or RSS, convert them while leaving `mid/p{256,384,521}/precomp.rs` untouched as Rust literals so Lean's `decide +kernel` `tabulated` theorems remain proven without axioms.

Non-goals: converting `mid/p{256,384,521}/precomp.rs` (whose Rust `u64` literals are proven directly by `proofs/Rind/X86_64/P{256,384,521}Table.lean` and `Aarch64/P256Table.lean` via `decide +kernel`), altering any table's bytes or alignment, or adding `.bin`/license machinery if profiling shows negligible speedup.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan` + review): ✅ limit table externalization strictly to `vg_*` byte tables (keeping `mid/p{256,384,521}/precomp.rs` as Rust literals in a crate Charon translates so `tabulated` remains a Lean theorem), and verify actual `-Z time-passes` / peak-RSS payoff before converting.

Measured baseline (2026-12-10):
- Whole-crate `macro_expand_crate` + parsing on `rind --lib` takes **1.40s and +463 MiB RSS** (x86_64 builds parse only x86_64's copy of `vg_*_table.rs`, ~72k lines of `*b"..."` byte strings, not aarch64's).
- Because each `vg_*_table.rs` is already a single `*b"..."` byte-string literal token (`vg_p384_comb_table.rs:9`), its real parse/RSS share must be measured directly rather than estimated from line count.

Implementation guidance:
1. **Measure first (gate):** in a throwaway experiment, temporarily replace `vg_*_table.rs` on x86_64 with `include_bytes!` `.bin` files and compare `RUSTC_BOOTSTRAP=1 rustc -Z time-passes` wall time, CPU time, and peak RSS on `rind --lib` (plus `rustfmt` / `rustdoc` / `rust-analyzer` overhead). If the conversion saves less than ~15% of `rind --lib` parse/expand time or RSS, record the measured refusal in `benchmarks/` or the PR and close this quest without adding `.bin` complexity.
2. **If the measurement justifies converting `vg_*_table.rs`:**
   - `Table<N>` is already `#[repr(C, align(64))] pub struct Table<const N: usize>(pub [u8; N]);`. Update `admin/import-vg` to emit each large constant table as a sibling `.bin` file with `pub static VG_P384_COMB: Table<337920> = Table(*include_bytes!("vg_p384_comb.bin"));`.
   - Keep `mid/p256/precomp.rs`, `mid/p384/precomp.rs`, and `mid/p521/precomp.rs` untouched as Rust literals so `P256Table.lean`, `P384Table.lean`, `P521Table.lean`, and `Aarch64/P256Table.lean` keep proving `tabulated` with `decide +kernel` (and [p384-comb-recdepth](/quest/m2/p384-comb-recdepth.md) remains unblocked).
   - Update `admin/upstream-licenses.toml`, `admin/scan-license`, `admin/check-upstream-license`, `admin/regenerate`, and `.gitattributes` for the `.bin` files, and verify `admin/prove bytes` and `admin/vg-bytes` emit byte-for-byte identical symbols.
3. **Validation:** record before/after `-Z time-passes` and peak RSS in the PR body, and run `just check`, `just ci`, and `admin/prove bytes`.
