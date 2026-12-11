# [L] Split rind assembly backends into target-gated internal crates

## Goal

Extract `rind`'s low-level platform assembly and `unsafe` primitives (`rind-core` for shared error/ct/cpu/entry primitives plus target-gated `rind-asm-x86_64`, `rind-asm-aarch64`, and `rind-asm-arm` crates holding the ~330k LOC of `verified-garbage` and `s2n-bignum` assembly wrappers and `.bin` tables) out of `rind`, so edits to pure-Rust `mid/` and `high/` code never re-parse, re-macro-expand, or re-assemble 538k LOC of platform assembly.

Non-goals: changing any emitted assembly bytes, weakening `unsafe` confinement (still confined strictly to the low/asm crates), changing `rind`'s public API, or packing assembly into pre-assembled `.o`/`.a` archives.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ full workspace split publishing internal crates re-exported by `rind` rather than keeping a single monolithic published crate (rejected: keeping generated asm inside `rind`; deferring crate split to a second stage).

Measured baseline (2026-12-10):
- `low/x86_64` (350,057 LOC) + `low/aarch64` (188,518 LOC) + `low/arm` (3,013 LOC) account for **80% of `rind/src/`**.
- `rind --lib` currently spends 5.62s wall / 13.02s CPU / 1.10 GiB peak RSS on every single edit to `mid/` or `high/`, because `rustc` re-parses and re-expands the entire active architecture's assembly every time.

Implementation guidance:
1. **Crate boundaries (`no_std` + `alloc`, matching `rind`'s `rust-version`):**
   - `rind-core`: shared `Error`, `KeyRejected`, `cpu` feature detection/dispatch flags (`RIND_CPU_DISABLE_*`, `Dit`), `ct`, `entry`, `zeroise`, `WaitOnce`, and shared `low::generic` helpers needed by both asm crates and higher layers.
   - Target-gated internal asm crates (`rind-asm-x86_64`, `rind-asm-aarch64`, `rind-asm-arm`) selected via `[target.'cfg(...)'.dependencies]` in `rind` (mirroring `rind/build.rs`'s backend selection so only the active target's crate ever compiles, preserving `AGENTS.md`'s "exactly one backend compiles per target" rule; `--cfg rind_portable` leaves them unlinked/unused).
   - Move `mid/p256/precomp.rs`'s shared `CURVE_GENERATOR_PRECOMP` `.bin` table to `rind-core` (or `rind-asm-x86_64` / shared table module) so `vg_p256_mul_base_adx.rs` no longer needs the single layer-violation exception in `admin/structure`.
2. **Preserve `admin/prove` and `admin/structure` invariants:**
   - Update `admin/prove bytes`, `admin/vg-bytes`, `admin/apple-bytes`, and `admin/ct-vartime` to inspect the new `rind-asm-*` `.rlib`s (or final linked `rind` symbols) so every HOL Light, Lean, and VG byte-matching theorem checks the exact same emitted machine code.
   - Update `admin/prove lean` (Charon invocations) so Charon treats `rind-asm-*` as opaque FFI boundaries and never parses the 330k LOC of `naked_asm!` / `global_asm!`.
   - Update `admin/structure`, `admin/audit` (`unsafe` table), `admin/scan-license`, `admin/upstream-licenses.toml`, and `cargo vet` / `cargo deny` config.
3. **Wire `.release-plz.toml` and `Cargo.toml` versions:** add versioned path dependencies and release-plz entries for the new internal crates, noting that initial crates.io creation is tracked by [publish-internal-crates](/quest/m0/dev-speed/publish-internal-crates.md) before the next release PR merges.
4. **Validation:** run `just check`, `just ci`, `just portable`, `admin/structure`, `admin/prove bytes`, `admin/ct-vartime`, and measure before/after wall time, CPU time, and peak RSS of an incremental edit to `rind/src/mid/` and `rind/src/high/`, recording the numbers in the PR body.

## Required

- [Externalize 202k LOC of precomputed tables into include_bytes! binary blobs](/quest/m0/dev-speed/bin-precomp-tables.md) - moves precomp tables to `.bin` before moving asm crates
- [Extract rind tests and heavy differential oracles into unpublished crates](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - removes heavy dev-deps and inline test coupling from `rind` first

## Related

- [Split rind mid and high layers into family crates behind the rind facade](/quest/m0/dev-speed/split-rind-family-crates.md) - next step isolating primitive families and adapters
- [Publish new internal rind workspace crates on crates.io](/quest/m0/dev-speed/publish-internal-crates.md) - one-time manual crates.io creation before releasing
