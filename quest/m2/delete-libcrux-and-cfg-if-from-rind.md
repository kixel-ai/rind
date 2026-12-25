# [M] Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind

## Goal

Remove `libcrux-hacl-rs`, `libcrux-macros`, and `cfg-if` from `rind/Cargo.toml` by inlining the 3 endian helpers, 2-variant `error_code`, and 3 small ARM ChaCha20 setup loops and replacing the 4 `cfg_if!` sites with standard `#[cfg(...)]`, eliminating the only proc-macro (`syn 3` + `quote`) in `rind`'s portable/armv7/wasm build, deleting 2 `cargo-vet` exemptions, and preserving every existing Lean proof without weakening theorems or adding `HUMAN_REVIEWED_FOUNDATIONS`.

Non-goals: rewriting HACL* Poly1305's core block math in `rind/src/low/portable/mac_poly1305.rs`, changing `libcrux-*` dev/bench versions (covered by [trim-workspace-dev-and-bench-deps](/quest/m4/trim-workspace-dev-and-bench-deps.md)), or touching `HUMAN_REVIEWED_FOUNDATIONS`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit): ✅ inline the minimal HACL* helper surface (`load32_le`, `load64_le`, `store64_le`, `error_code`, and 3 `chacha20_init` loops) and replace the 4 `cfg_if!` blocks so `rind` drops `libcrux-hacl-rs`, `libcrux-macros`, and `cfg-if` while keeping all existing ARMv7/portable Lean proofs green (rejected: keeping `libcrux-hacl-rs`/`libcrux-macros` for 5 tiny items).

Implementation:

1. **Inline the HACL* helpers and ARM ChaCha20 setup loops**:
   - Replace `libcrux_hacl_rs::lowstar::endianness::{load32_le, load64_le, store64_le}` and `libcrux_hacl_rs::streaming_types::error_code` (`Success`, `MaximumLengthExceeded`) used in `rind/src/low/portable/mac_poly1305.rs`, `rind/src/low/portable/poly1305.rs`, and `rind/src/low/arm/chacha20.rs` with tiny local panic-free `#[inline]` helpers / enum definitions matching Aeneas translation expectations.
   - Replace the 3 `krml::unroll_for!` loops in `rind/src/low/arm/chacha20.rs:41-61` with plain Rust loops (matching `rind/src/low/generic/chacha20.rs:78-100`, which is already dep-free and Lean-proven).
2. **Replace `cfg-if` at its 4 sites**:
   - Rewrite `cfg_if::cfg_if!` in `rind/src/low/ct.rs:4`, `rind/src/low/ct.rs:142`, `rind/src/low/ct_qemu.rs:49`, and `rind/src/low/mod.rs:483` with plain `#[cfg(...)]` attributes.
3. **Manifest, audit, and tooling cleanup**:
   - Remove `libcrux-hacl-rs`, `libcrux-macros`, and `cfg-if` from `rind/Cargo.toml`.
   - Remove the `libcrux-hacl-rs` and `libcrux-macros` exemptions from `supply-chain/config.toml` (only `[policy.rind]` has `criteria = "safe-to-deploy"`; dev/bench/fuzz crates have `criteria = []`, so removing these crates from `rind` retires their `cargo-vet` exemptions even while `rind-tests`/`rind-bench`/`fuzz` still pull `libcrux-*`; verify with `cargo vet` and `cargo deny`).
   - Remove the 4 `--include libcrux_hacl_rs::...` flags (`admin/prove:5737,5751-5753`) and the `cfg_if` Charon workaround (`admin/prove:4919`) once no crate in `rind`'s Charon translation uses `cfg-if`.
   - Retire the `libcrux-macros` ESP32-S3 LLVM crash workaround note in `UPSTREAM.md`.
4. **Update proofs and verify**:
   - Update `proofs/Rind/Armv7/ChaCha20Poly1305.lean`, `proofs/Rind/Armv7/HaclPoly1305Block.lean`, and any portable Poly1305/ChaCha20 Lean modules referencing `libcrux_hacl_rs` paths so every theorem replays cleanly with zero new axioms or `HUMAN_REVIEWED_FOUNDATIONS` edits.
   - Run `just prove lean --changed` (and full `admin/prove lean` if `--changed` requests it), `just ci`, `just portable`, `just armv7`, `just wasm`, and `just powerset`.

## Related

- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - complementary `rind` TCB and `cargo-vet` exemption cut
- [Spike fiat-crypto Curve25519/Ed25519 speed and Aeneas translatability](/quest/m3/verified/fiat-curve25519-spike.md) - removes `rind`'s remaining portable dependency (`curve25519-dalek`)
- [Trim and deduplicate workspace dev, bench, and test dependencies](/quest/m4/trim-workspace-dev-and-bench-deps.md) - aligns `libcrux-*` in `rind-bench`/`rind-tests`/`fuzz`
