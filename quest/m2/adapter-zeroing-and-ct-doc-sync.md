# [S] Enforce adapter KeyPair drop zeroing and sync CT/platform docs

## Goal

Enforce `AGENTS.md`'s FIPS 140-3 whole-value drop-zeroing rule on `rind-ring::rsa::KeyPair` and `rind-aws-lc-rs::rsa::KeyPair` (wiping their copied `PublicKey` fields on drop and adding adapter drop-zeroing tests across adapters), and fix the four verified CT/platform documentation inaccuracies in `TESTING.md`, `docs/audit/overview.md`, `docs/platforms.md`, and `docs/architecture.md`.

Non-goals: changing `rind`'s own drop-glue proofs (already covering all 68 `rind` types in `admin/drop-manifest`) or duplicating `thumbv6m` whole-operation work in [kixel-ai/rind#2733](https://github.com/kixel-ai/rind/pull/2733).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ wipe the copied `public: PublicKey` on `KeyPair::drop` in `rind-ring` and `rind-aws-lc-rs` and add adapter zeroing tests so adapters match `AGENTS.md`'s FIPS 140-3 rule (rejected: exempting adapter `PublicKey` caches in `AGENTS.md`).

Implementation steps:
1. **Adapter `KeyPair` whole-value drop zeroing and tests**:
   - Wipe the copied `public: PublicKey` field when `rind-ring/src/rsa.rs::KeyPair` and `rind-aws-lc-rs/src/rsa.rs::KeyPair` drop (using `Wiped` / `Drop` wiping the `PublicKey`'s DER byte buffers without breaking `Clone` on `rind-aws-lc-rs::rsa::KeyPair` or moving keys out). Check all other key-pair structs across all 8 `rind-*` adapters for unwiped copied key material.
   - Add drop-zeroing tests (reusing `rind-tests/tests/freed/` as the adapters already do in `quest.toml`'s `[tests.rs.unit_inputs]`) covering `rind-ring`, `rind-aws-lc-rs`, `rind-rustls`, `rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`, and `rind-object-store` key types.
2. **Sync the four verified CT/platform doc inaccuracies**:
   - `TESTING.md` (ML-DSA signing row) and `docs/audit/overview.md` (`admin/ct-binsec` bullet): disclose that `rind/src/low/{x86_64,aarch64}/mldsa.rs`'s `rej_eta!` macro declassifies `buf` via `into_public(*buf)` under `#[cfg(all(test, not(feature = "__ctgrind")))]` (BINSEC), leaving `mldsa_rej_uniform_eta{2,4}_vartime` checked by ctgrind's `Public!` marks rather than BINSEC.
   - `docs/platforms.md` (`thumbv6m` `admin/ct-vartime` bullet): disclose that `admin/ct-vartime.toml` matches loaded-value branches by count only (`N loaded`, as `admin/ct-vartime` comments), so a secret branch replacing a public loaded-value branch would pass that check alone (reconciling cleanly with [kixel-ai/rind#2733](https://github.com/kixel-ai/rind/pull/2733) if already merged).
   - `docs/platforms.md` (`-Z cf-protection=branch` / `-Z branch-protection=bti` bullet): widen the attribution from only *"aws-lc's x86_64 and aarch64 routines"* to all imported naked/asm routines (`aws-lc`, `verified-garbage`, `BoringSSL`, `OpenSSL`, `HACL*`/Vale, `s2n-bignum` where `bti c` is stripped, and rind's own naked routines).
   - `docs/architecture.md` (`cipher` module bullet): add `AES-CBC` alongside bare AES, AES-CTR, and ChaCha20.
3. **Validation**:
   - Run `just ci` (`rs`, `rs-extended`, `testing`, `audit`, `adapters`, `semver`) and confirm every adapter's new zeroing test passes.
