# [M] Polish docs.rs feature badges, crate docs, metadata, and adapter examples

## Goal

Make all nine published workspace crates (`rind`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) render accurate, self-contained, warning-free documentation and metadata on `docs.rs` and `crates.io`:

- Enable `rustdoc-args = ["--cfg", "docsrs"]` and `#![cfg_attr(docsrs, feature(doc_cfg))]` on every feature-gated published crate so `docs.rs` actually displays feature badges.
- Replace `#![doc = include_str!("../README.md")]` in `rind/src/lib.rs` with dedicated crate-root `//!` rustdoc while keeping `rind/README.md -> ../README.md` as the `crates.io` landing page, and refresh stale Graviola prose in `rind::doc::inline_assembly_safety`.
- Unify the seven drifted adapters on `#![doc = include_str!("../README.md")]`, remove stale `"a fork of Graviola"` framing and broken relative parent links from adapter READMEs, add `keywords`, clear `description`s, `#![warn(missing_docs)]`, and `exclude = ["proptest-regressions/**"]` on `rind`.
- Ship CI-compiled runnable `examples/` in `rind-rcgen`, `rind-jsonwebtoken`, and `rind-dimpl`.
- Enforce `docs.rs` metadata, `doc_cfg` wiring, and `crates.io`/`docs.rs`-safe links in `just ci` (`admin/audit` and `RUSTDOCFLAGS="--cfg docsrs -D warnings"`).

Non-goals: adding `rind/examples/` (deferred to [rind-examples](/quest/m4/rind-examples.md) behind pre-1.0 API cleanup), editing `.github/CODEOWNERS`-owned files, changing public Rust APIs, or deduplicating `rind/src/low/{x86_64,aarch64}/vg/vg_p384_comb_table.rs` (confirmed distinct arch-specific tables).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit):
- ✅ Replace `rind/src/lib.rs`'s `include_str!("../README.md")` with dedicated crate-root `//!` rustdoc while keeping the `rind/README.md -> ../README.md` symlink for `crates.io` (rejected: unlinking `rind/README.md` into a second README; keeping `include_str!("../README.md")` on `docs.rs`).
- ✅ Ship runnable adapter `examples/` (`rind-rcgen`, `rind-jsonwebtoken`, `rind-dimpl`) now in this quest and defer `rind/examples/` behind [api-cleanup](/quest/m4/api-cleanup/README.md) (rejected: deferring all examples until after API cleanup; skipping `examples/` binaries).

Implementation scope:

1. **Fix `docs.rs` `doc_cfg` metadata across published crates:**
   - Add `rustdoc-args = ["--cfg", "docsrs"]` under `[package.metadata.docs.rs]` on every feature-gated published crate (`rind`, `rind-aws-lc-rs`, `rind-rcgen`, `rind-ring`, `rind-rustls`) — adding the missing `[package.metadata.docs.rs]` table on `rind-rustls` (`all-features = true`, `rustdoc-args = ["--cfg", "docsrs"]`) and matching metadata across the remaining adapters as appropriate.
   - Add `#![cfg_attr(docsrs, feature(doc_cfg))]` in `rind/src/lib.rs`, `rind-ring/src/lib.rs`, and `rind-rustls/src/lib.rs` (joining `rind-aws-lc-rs` and `rind-rcgen`, whose existing `cfg_attr` attributes become active once `rustdoc-args` is set). Note that on current Rust nightly, `feature(doc_cfg)` includes automatic `cfg(feature = ...)` badge tagging.
2. **Dedicated `rind/src/lib.rs` rustdoc and stale inline-assembly doc cleanup:**
   - Replace `#![doc = include_str!("../README.md")]` in `rind/src/lib.rs` with focused crate-root `//!` documentation: a clickable module map using intra-doc links (`aead`, `agreement`, `cipher`, `digest`, `ecdsa`, `ed25519`, `hkdf`, `hmac`, `hpke`, `kem`, `key_wrap`, `ml_dsa`, `pbkdf2`, `rsa`, `cpu`, `encoding`, `constant_time`), Cargo feature overview, `no_std + alloc` / randomness / Arm `Dit::hold()` / drop-zeroing contracts, and a minimal verified quickstart, while keeping `rind/README.md -> ../README.md` intact for `crates.io`.
   - Keep a doctest-only include in `rind/src/lib.rs` (`#[cfg(doctest)] #[doc = include_str!("../README.md")] struct ReadmeDoctests;`) so `cargo test --doc` continues compiling and verifying the Rust quickstart examples in `README.md` after switching crate-root rustdoc off `README.md`.
   - Rewrite the stale Graviola prose in `rind/src/low/inline_assembly_safety.rs` (`rind::doc::inline_assembly_safety`, claiming assembly safety is merely an open research topic and describing manual feature checks) so it accurately describes Rind's `#[cfg]` backend selection, `admin/prove-bytes` / `admin/apple-bytes`, and Lean ISA-model verification.
3. **Unify adapter crate docs and fix registry metadata:**
   - Switch the seven adapters with duplicated `//!` docs (`rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) to `#![doc = include_str!("../README.md")]` so `docs.rs` receives the same `What rind cannot back`, `Behaves differently`, `Without std`, `WebAssembly`, and `Small records on Apple silicon` sections as `crates.io`.
   - Remove stale `"a fork of Graviola"` prose and raw right-floated `<img width="40%" align="right" src="https://rind.kixel.me/logo.png">` HTML from adapter READMEs/crate docs where present, and replace `rind-aws-lc-rs/README.md:37`'s broken relative parent link `([sh/patch.sh](../sh/patch.sh))` with an absolute GitHub blob URL so it resolves on both `crates.io` and `docs.rs`.
   - Add targeted `keywords` (up to 5 per crate) and crisp, consistent `description` strings across all eight adapters, enable `#![warn(missing_docs)]` on the six adapters missing it (`rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-rustls`, `rind-str0m`) and document any bare public exports, and add `exclude = ["proptest-regressions/**"]` to `rind/Cargo.toml`.
4. **Runnable adapter examples:**
   - Add concise, self-contained examples compiled in CI for `rind-rcgen` (generating a self-signed certificate), `rind-jsonwebtoken` (installing Rind's crypto provider and signing/verifying a JWT), and `rind-dimpl` (initializing a DTLS endpoint with Rind's provider), joining `rind-rustls/examples/{client,server}.rs`.
5. **Mechanical CI enforcement (`admin/audit`, `sh/dispatch.sh`):**
   - Add checks in `admin/audit` (with unit tests in `admin/audit-test`) that fail when:
     - any published crate declaring Cargo features omits `[package.metadata.docs.rs] rustdoc-args = ["--cfg", "docsrs"]` or `#![cfg_attr(docsrs, feature(doc_cfg))]`;
     - any published crate's `README.md` contains a relative parent link (`](../`) that breaks on `crates.io` or `docs.rs`.
   - Verify `RUSTDOCFLAGS="--cfg docsrs -D warnings"` builds cleanly across workspace crates (on nightly where `doc_cfg` is active, and standard `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --workspace` on stable), plus `cargo test --examples` and `just ci`.

## Related

- [Add runnable examples for the core rind crate](/quest/m4/rind-examples.md) - adds `rind/examples/` after pre-1.0 API cleanup lands
- [Explicit additive std, alloc, and wasm_js Cargo features and cfg-gated ctgrind](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - switches `rind`'s `docs.rs` config to `all-features = true` once `__ctgrind` leaves Cargo features
- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - removes stale `rind-aws-lc-rs` `tls_prf` prose from `rind-aws-lc-rs/README.md`
