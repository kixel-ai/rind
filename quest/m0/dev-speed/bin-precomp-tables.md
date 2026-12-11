# [M] Externalize 202k LOC of precomputed tables into include_bytes! binary blobs

## Goal

Replace the ~202,881 lines of Rust array and byte-string precomputed table literals in `rind/src/` with raw `.bin` files embedded via `include_bytes!()` inside aligned `#[repr(C, align(64))]` structs, cutting ~30% of `rind`'s Rust source lines from lexing, parsing, macro expansion, `clippy`, `rustfmt`, `rustdoc`, and `rust-analyzer` with zero change to emitted object bytes or runtime performance.

Non-goals: altering any table's mathematical contents, alignment, or section layout; changing `naked_asm!(.byte ...)` assembly routines (deferred unless still needed after the workspace split).

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ externalize precomp tables to `include_bytes!()` `.bin` blobs as part of the full workspace split (rejected: leaving 202k LOC of hex literals as Rust source).

Measured baseline (2026-12-10):
- Precomputed table files account for **202,881 of 672,550 LOC (30.2%)** in `rind/src/`:
  - `rind/src/low/x86_64/vg/vg_p384_comb_table.rs` (42,250 LOC) and `low/aarch64/vg/vg_p384_comb_table.rs` (42,250 LOC)
  - `rind/src/mid/p256/precomp.rs` (30,371 LOC)
  - `rind/src/low/x86_64/vg/vg_p256_comb_table.rs` (18,954 LOC) and `low/aarch64/vg/vg_p256_comb_table.rs` (18,954 LOC)
  - `rind/src/mid/p521/precomp.rs` (7,862 LOC)
  - `rind/src/low/x86_64/vg/vg_ed25519_comb_table.rs` (5,066 LOC)
  - `rind/src/mid/p384/precomp.rs` (3,928 LOC)
  - `rind/src/low/{x86_64,aarch64}/vg/vg_p384_gtab_table.rs` (3,082 LOC each)
  - plus smaller generated tables matching `*table*.rs` / `*precomp*.rs`.
- `macro_expand_crate` + parsing on `rind --lib` currently takes 1.40s and +463 MiB RSS (2.20s / +697 MiB on `--lib --test`).

Implementation guidance:
1. **Verified-garbage byte tables (`vg_*_table.rs`):** `Table<N>` is already `#[repr(C, align(64))] pub struct Table<const N: usize>(pub [u8; N]);`. Update `admin/import-vg` to write each large constant table as a sibling `.bin` file and emit `pub static VG_P384_COMB: Table<337920> = Table(*include_bytes!("vg_p384_comb.bin"));`. Keep exact upstream license headers and `admin/upstream-licenses.toml` coverage for the `.bin` files.
2. **Word-typed precomp tables (`mid/p{256,384,521}/precomp.rs`):** note endianness (`mid/p{256,384,521}/precomp.rs` uses `u64` or `u32` arrays, and `rind` supports big-endian `s390x`/`powerpc`). Store little-endian `.bin` files and convert with zero-cost `#[repr(C, align(64))]` + safe `from_le_bytes` at compile time (`const fn`) or `cfg(target_endian = "little")` `#[repr(C)]` layout (keeping `#![deny(unsafe_code)]` in `mid/`; verify `const` conversion does not trigger slow CTFE; if `const` loop over 30k `u64`s is slow in CTFE, store a tiny `low::tables` safe wrapper using aligned `u64` transmute on little-endian and `u64::from_le_bytes` on big-endian, or keep `[u8; N]` directly where callers read bytes). Measure compile time and peak RSS to confirm CTFE stays near zero.
3. **Proof and license compatibility:** check how `admin/prove` (Charon/Aeneas, `admin/prove bytes`, `admin/vg-bytes`, `admin/p256-precomp`, `admin/p384-precomp`, `admin/p521-precomp`) reads these tables. For `mid/p256/precomp.rs`, `CURVE_GENERATOR_PRECOMP` is also referenced by `vg_p256_mul_base_adx.rs` and Lean proofs: confirm whether Charon translates `include_bytes!` or needs a tiny opaque/model stub matching the existing Lean table axioms, and ensure `admin/prove bytes` and `admin/prove lean` pass.
4. **Update `admin/scan-license`, `admin/check-upstream-license`, `admin/regenerate`, and `.gitattributes`:** mark `.bin` tables appropriately so git diffs and license checks handle them cleanly.
5. **Validation:** verify byte-for-byte identical symbol contents in compiled `.rlib`s (`llvm-objdump` / `admin/prove bytes`), verify `just check`, `just ci`, `just qemu s390x` (big-endian check), and measure before/after `rind --lib` parse/expand time and peak RSS in the PR body.
