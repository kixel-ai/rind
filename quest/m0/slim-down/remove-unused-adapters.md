# [S] Remove rind-openmls and the five RustCrypto trait bridges

## Goal

`rind-openmls` and the five RustCrypto trait bridge crates (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`), along with `patch/RUSTCRYPTO.md`, `fuzz/fuzzer/rustcrypto.rs`, and `build.yml`'s `openmls` job, are removed from the workspace, leaving only `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, and MoQ's adapters (`rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`).

Non-goals: removing `rind`'s `hpke` module (still required by `rind-rustls` ECH) or marking the already-published crates.io packages deprecated (handled by [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove `rind-openmls` and all five RustCrypto trait bridges (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`), keeping only `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, and MoQ's adapters (rejected: keeping `rind-openmls` or the RustCrypto trait bridges).

Steps:

- Remove `rind-openmls/`, `rind-digest/`, `rind-aead/`, `rind-kem/`, `rind-signature/`, and `rind-rand-core/` and drop them from `Cargo.toml`'s workspace members (plus `Cargo.lock` refresh, and drop the `[profile.dev.package.crypto-bigint]` note if only `rind-signature` needed it, verifying no remaining crate pulls `crypto-bigint` into ctgrind).
- Remove `patch/RUSTCRYPTO.md` (and `patch/` if empty), `fuzz/fuzzer/rustcrypto.rs` (and its `fuzz/Cargo.toml` / `fuzz.yml` / `sh/fuzz-*.sh` entries), `sh/openmls.sh`, and the `openmls` job from `.github/workflows/build.yml`.
- Clean up all references in `sh/dispatch.sh`, `sh/armv7.sh`, `sh/portable.sh`, `sh/qemu.sh`, `sh/select.sh`, `sh/select-jobs.sh`, `admin/ctgrind`, `admin/adapter-api`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `supply-chain/config.toml`, `deny.toml`, `.release-plz.toml`, `justfile`, `README.md`, `MIGRATING.md`, `MIGRATE.md`, `TESTING.md`, `AUDIT-SCOPE.md`, and `site/`.
- Delete the remote `rustcrypto-prev` maintenance branch once confirmed unused and close [kixel-ai/dotfiles#553](https://github.com/kixel-ai/dotfiles/issues/553) with a comment explaining that the RustCrypto trait adapters were retired.
- Update remaining open quests that mention `rind-openmls` or the RustCrypto adapters (`quest/m0/nightly-green/one-nightly.md`, `quest/m0/release-checks/release-gate.md`, `quest/m1/release-checks-speed.md`, `quest/m2/repo-layout/`, `quest/m3/hpke-pq.md`).
- Verify with `just ci` and `quest check`.

## Closes

- [#1369](https://github.com/kixel-ai/rind/issues/1369)
- [#1628](https://github.com/kixel-ai/rind/issues/1628)
