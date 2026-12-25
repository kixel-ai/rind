# [M] Polish docs.rs and registry metadata, and give rind its own crate page

## Goal

Make all nine published workspace crates (`rind`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) render accurate, self-contained, warning-free documentation and metadata across `crates.io`, `docs.rs`, and `/from/<slug>`:

- Enable `rustdoc-args = ["--cfg", "docsrs"]` and `#![cfg_attr(docsrs, feature(doc_cfg))]` on every feature-gated published crate so `docs.rs` displays feature badges, and enforce `docs.rs` metadata and link hygiene in `just ci` (`admin/audit` and `RUSTDOCFLAGS="--cfg docsrs -D warnings"`).
- Replace `#![doc = include_str!("../README.md")]` in `rind/src/lib.rs` with dedicated crate-root `//!` rustdoc (keeping `rind/README.md -> ../README.md` for `crates.io` and a `#[cfg(doctest)]` README include), refresh stale Graviola prose in `rind::doc::inline_assembly_safety`, and add `exclude = ["proptest-regressions/**"]` on `rind`.
- Drop the stale Graviola framing and raw `logo.png` HTML from the eight adapter READMEs, and add `keywords`, clear `description`s, and `#![warn(missing_docs)]`.

Non-goals: editing the `rind-aws-lc-rs 1.0.3` `tls_prf` warnings ([core-prose-and-stale-fixes](/quest/m0/prose-diet/core-prose-and-stale-fixes.md)), updating `docs/architecture.md`'s `cipher` bullet ([adapter-zeroing-and-ct-doc-sync](/quest/m2/adapter-zeroing-and-ct-doc-sync.md)), changing `rind-rustls`'s cipher-suite order ([rustls-suite-order-and-ticketer](/quest/m0/rustls-suite-order-and-ticketer.md)), adding `rind/examples/` (deferred to [rind-examples](/quest/m4/rind-examples.md) behind pre-1.0 API cleanup), adding runnable adapter examples (hosted in the isolated zero-legacy-crypto `examples/` workspace in [doctested-cookbook-and-isolated-examples](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md)), creating standalone `docs/migrating/from-*.md` files that duplicate adapter READMEs, editing `.github/CODEOWNERS`-owned files, or changing public Rust APIs.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` consumer-docs & positioning/DX audits; consolidated across waves):
- ✅ Single-source drop-in migration instructions inside adapter `README.md` files (shared with `docs.rs` via `#![doc = include_str!("../README.md")]` and with `/from/<slug>` via `site/src/lib/from.ts`) and consolidate the deleted `quest/m4/docs-rs-and-crates-io-polish.md` scope here for all `docs.rs`/registry metadata, crate-root rustdoc, and `admin/audit` checks, while hosting all runnable adapter examples in the isolated zero-legacy-crypto `examples/` workspace ([doctested-cookbook-and-isolated-examples](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md)) (rejected: adding standalone `docs/migrating/from-*.md` files; keeping two overlapping `m4` adapter-doc quests; adding examples inside adapter crates whose `[dev-dependencies]` pull `aws-lc-rs`).
- ✅ Replace `rind/src/lib.rs`'s `include_str!("../README.md")` with dedicated crate-root `//!` rustdoc while keeping the `rind/README.md -> ../README.md` symlink for `crates.io` and a `#[cfg(doctest)]` README include (rejected: unlinking `rind/README.md` into a second README; keeping `include_str!("../README.md")` on `docs.rs`).

The adapters already share their READMEs with docs.rs, and the swap guides, safer doctests, and stale-doc fixes are done.

Implementation steps:

1. **Fix `docs.rs` `doc_cfg` metadata and `rind` crate-root rustdoc:**
   - Add `rustdoc-args = ["--cfg", "docsrs"]` under `[package.metadata.docs.rs]` on every feature-gated published crate (`rind`, `rind-aws-lc-rs`, `rind-rcgen`, `rind-ring`, `rind-rustls`) — adding the missing `[package.metadata.docs.rs]` table on `rind-rustls` (`all-features = true`, `rustdoc-args = ["--cfg", "docsrs"]`) and matching metadata across the remaining adapters as appropriate. Keep `rind`'s existing `features` list until [delete-crabgrind](/quest/m2/delete-crabgrind.md) removes `__ctgrind` and switches `rind` to `all-features = true`.
   - Add `#![cfg_attr(docsrs, feature(doc_cfg))]` in `rind/src/lib.rs`, `rind-ring/src/lib.rs`, and `rind-rustls/src/lib.rs` (joining `rind-aws-lc-rs` and `rind-rcgen`, whose existing `cfg_attr` attributes become active once `rustdoc-args` is set). Note that on current Rust nightly, `feature(doc_cfg)` includes automatic `cfg(feature = ...)` badge tagging.
   - Replace `#![doc = include_str!("../README.md")]` in `rind/src/lib.rs` with focused crate-root `//!` documentation: a clickable module map using intra-doc links (`aead`, `agreement`, `cipher`, `digest`, `ecdsa`, `ed25519`, `hkdf`, `hmac`, `hpke`, `kem`, `key_wrap`, `ml_dsa`, `pbkdf2`, `rsa`, `cpu`, `encoding`, `constant_time`), Cargo feature overview, `no_std + alloc` / randomness / Arm `Dit::hold()` / drop-zeroing contracts, and a minimal verified quickstart, while keeping `rind/README.md -> ../README.md` intact for `crates.io` and keeping a `#[cfg(doctest)] #[doc = include_str!("../README.md")] struct ReadmeDoctests;` include so `cargo test --doc` continues verifying `README.md` snippets.
   - Rewrite the stale Graviola prose in `rind/src/low/inline_assembly_safety.rs` (`rind::doc::inline_assembly_safety`, claiming assembly safety is merely an open research topic and describing manual feature checks) so it accurately describes Rind's `#[cfg]` backend selection, `admin/prove-bytes` / `admin/apple-bytes`, and Lean ISA-model verification.
   - Add `exclude = ["proptest-regressions/**"]` to `rind/Cargo.toml`.
2. **Fix the adapters' registry metadata:**
   - Remove stale `"a fork of Graviola"` prose and raw right-floated `<img width="40%" align="right" src="https://rind.kixel.me/logo.png">` HTML from adapter READMEs/crate docs where present. Keep `site/src/lib/readme.ts`'s structural invariants intact (`parse()` checks the title, badges, `## What rind cannot back`, a versioned TOML dependency, and no raw HTML in the body).
   - Add targeted `keywords` (up to 5 per crate) and crisp, consistent `description` strings across all eight adapters, and enable `#![warn(missing_docs)]` on the six adapters missing it (`rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-rustls`, `rind-str0m`), documenting any bare public exports.
3. **Mechanical CI enforcement and verification (`admin/audit`, `sh/dispatch.sh`):**
   - Add checks in `admin/audit` (with unit tests in `admin/audit-test`) that fail when:
     - any published crate declaring Cargo features omits `[package.metadata.docs.rs] rustdoc-args = ["--cfg", "docsrs"]` or `#![cfg_attr(docsrs, feature(doc_cfg))]`;
     - any published crate's `README.md` contains a relative parent link (`](../`) that breaks on `crates.io` or `docs.rs`.
   - Verify `RUSTDOCFLAGS="--cfg docsrs -D warnings"` builds cleanly across workspace crates (on nightly where `doc_cfg` is active, and standard `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --workspace` on stable), and run `just ci` (`rs`, `rs-extended` including doctests, `site`, `adapters`, `shell`, `audit`).

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - owns the `rind-aws-lc-rs 1.0.3` `tls_prf` doc fixes
- [Enforce adapter KeyPair drop zeroing and sync CT/platform docs](/quest/m2/adapter-zeroing-and-ct-doc-sync.md) - owns `docs/architecture.md`'s `AES-CBC` bullet
- [Align rind-rustls cipher suites, signature order, and empty-ticket decryption with upstream](/quest/m0/rustls-suite-order-and-ticketer.md) - updates `rind-rustls` suite ordering and `iroh` doc row
- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - removes `__ctgrind` from `rind`'s Cargo features and switches `rind`'s `docs.rs` config to `all-features = true`
- [Generate /api.md from rustdoc JSON, expose API map and compat matrix, and upgrade /llms.txt](/quest/m4/consumer-docs/generated-api-and-llms-txt.md) - consumes these READMEs and `guide.md` on the site
- [Ship doctested docs/cookbook.md and an isolated zero-legacy-crypto examples/ workspace](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md) - hosts runnable adapter examples in a zero-legacy-crypto workspace linked from adapter READMEs
- [Add runnable examples for the core rind crate](/quest/m4/rind-examples.md) - adds `rind/examples/` after pre-1.0 API cleanup lands and links them from `rind/src/lib.rs`
