# [M] Ship doctested docs/cookbook.md, rind/examples/, and an isolated zero-legacy-crypto examples/ workspace

## Goal

Provide complete, copy-paste-safe, mechanically compiled examples for both direct `rind` usage and drop-in ecosystem stacks—with CI proving that the migration examples link zero `ring`, `aws-lc-rs`, `aws-lc-sys`, or `aws-lc-fips-sys` crates:

- Add `docs/cookbook.md` with 8 minimal end-to-end recipes (AEAD `RandomizedNonceKey` + `Nonce::from_sequence` + `open_in_place` slice truncation, X25519 + HKDF `extract`/`expand`/`fill`, multi-algorithm signing/verification + `rind::KeyPair::from_pkcs8`/`Boxed`, Argon2id + PBKDF2 password hashing/verification, `rustls` + `reqwest`/`hyper-rustls`/`tokio-rustls` + test-safe `install_default`, `rcgen` `serial_number` + `KeyIdMethod::PreSpecified`, `no_std` + custom `getrandom 0.4` backend, and `wasm32-unknown-unknown` browser manifest), doctested in CI and published at `/cookbook` (`/cookbook.md`) + `/llms.txt`.
- Add runnable `rind/examples/` (`aead_and_nonce.rs`, `kdf_and_agreement.rs`, `signatures_and_keys.rs`, `hpke_and_kem.rs`, `passwords.rs`).
- Add a standalone isolated `examples/` workspace (separate `[workspace]`, pointing to local `path = "../rind*"` with zero `ring`/`aws-lc-rs` dev-dependencies, matching `patch/fixture/`) containing runnable `reqwest` (`rustls-no-provider`), `hyper-rustls` (`with_provider_and_native_roots` / providerless), `tokio-rustls` server, and `rcgen` self-signed cert examples, plus compile-checked `no_std` custom-RNG (`x86_64-unknown-none`) and `wasm32-unknown-unknown` crates; retire `rind-rustls/examples/{client,server}.rs` (which currently unify `rind-rustls`'s `aws-lc-rs`/`ring` dev-deps).
- Add a CI check verifying `examples/` builds/tests cleanly and asserting via `cargo metadata` that `ring`, `aws-lc-rs`, `aws-lc-sys`, and `aws-lc-fips-sys` never appear in its resolved normal/build dependency graph.

Non-goals: adding a live LLM eval harness (dropped by maintainer decision 2026-12-25), duplicating `patch/fixture/`'s `[patch.crates-io]` tests (`sh/patch.sh`), or changing any public API of `rind` or its adapters.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` consumer-docs & migration audit):
- ✅ Ship a doctested `docs/cookbook.md` now so every `m1`/`m4` API PR keeps recipes compiled and current automatically (rejected: deferring cookbook until after `m4/api-cleanup`; unverified Markdown-only snippets).
- ✅ Add an isolated standalone `examples/` workspace (zero `ring`/`aws-lc-sys` dev-deps, CI-checked via `cargo metadata`/`cargo tree`) plus `rind/examples/` (rejected: keeping examples inside `rind-rustls`'s legacy-leaking dev-dep graph; snippet-only docs).

Implementation steps:

1. **Doctested `docs/cookbook.md` and `/cookbook` site page:**
   - Write `docs/cookbook.md` covering the 8 high-signal recipes, emphasizing every common footgun (`open_in_place` return slice / `Vec::truncate`, `Nonce::from_sequence`, `constant_time::verify` for truncated HMAC tags, `PublicKey::from_spki` vs `new`/`from_pkcs1`, `ml_dsa` context argument, `Boxed` deref, `pbkdf2`/`argon2` minimum verify lengths, parallel-test `let _ = ...install_default();`, `RUSTFLAGS` precedence warning for custom `getrandom 0.4`, `x86_64-unknown-none` `curve25519_dalek_backend="serial"`).
   - Include `docs/cookbook.md` in `rind/src/lib.rs` via `#[cfg(doctest)] #[doc = include_str!("../../docs/cookbook.md")] mod cookbook_doctests {}` (strictly `cfg(doctest)`, never `cfg(doc)`, so `docs.rs` and downstream `cargo doc` never read outside the published `rind` package, while `cargo test -p rind --doc` in `rs-extended` compiles and runs every direct `rind` recipe). Add `docs/cookbook.md` to both `[tests.rs]` and `[tests.rs-extended]` (`paths` and `unit_inputs` `rind = ["docs/cookbook.md"]`) in `quest.toml` so `sh/test_affected.py`'s `Agreement.test_rust_tasks` stays green and cookbook-only edits trigger doctests. Mark multi-crate/cross-target snippets (`rustls`, `rcgen`, `no_std`, `wasm`) as `rust,ignore` in `docs/cookbook.md` and keep their live compiled versions in the `examples/` workspace below.
   - Register `/cookbook` (`/cookbook.md`) in `site/src/lib/pages.ts`, `site/inputs.txt`, `quest.toml` (`[tests.site].paths`), `.github/workflows/site-deploy.yml` (`push.paths`), and `sh/test_affected.py`'s `test_site` prose set.
2. **Direct `rind/examples/`:**
   - Add small, focused runnable examples under `rind/examples/`: `aead_and_nonce.rs`, `kdf_and_agreement.rs`, `signatures_and_keys.rs` (with `required-features = ["ml-dsa", "slh-dsa"]` in `rind/Cargo.toml` so `--no-default-features` stays green), `hpke_and_kem.rs`, and `passwords.rs` (checked by `cargo build --all-targets` under `clippy_wrapper` in `rs-extended`).
3. **Standalone isolated `examples/` workspace & zero-legacy-crypto CI check:**
   - Create `examples/` with its own `[workspace]` and `Cargo.lock` (matching `patch/fixture/Cargo.toml`), depending on local `../rind`, `../rind-rustls`, and `../rind-rcgen` with zero `ring` or `aws-lc-rs` dependencies.
   - Include runnable examples: `reqwest-client` (`reqwest` `rustls-no-provider`), `hyper-client` (`hyper-rustls` `default-features = false` + providerless builder), `tokio-server` (`tokio-rustls` + `rcgen` `default-features = false` with explicit `serial_number` and `KeyIdMethod::PreSpecified`), plus an integration test exercising a real local TLS handshake between them in parallel tests.
   - Include compile-checked target fixtures in `examples/`: `nostd-custom-rng` (`#![no_std]` + `alloc` + `__getrandom_v03_custom` on `x86_64-unknown-none` with `.cargo/config.toml` setting `curve25519_dalek_backend="serial"` and `getrandom_backend="custom"`) and `wasm-browser` (`wasm32-unknown-unknown` with `getrandom 0.4` `wasm_js` + `rustls-pki-types/web` + `rind-rustls`).
   - Retire `rind-rustls/examples/{client,server}.rs` (and trim any dev-deps in `rind-rustls/Cargo.toml` used solely by those two examples, coordinating with [trim-workspace-dev-and-bench-deps](/quest/m4/trim-workspace-dev-and-bench-deps.md)).
   - Add a check script (`sh/examples.sh`, wired into `sh/dispatch.sh` and `quest.toml`) that inspects `cargo metadata --manifest-path examples/Cargo.toml --format-version 1` to fail if `ring`, `aws-lc-rs`, `aws-lc-sys`, or `aws-lc-fips-sys` ever appears in the resolved packages, runs `cargo clippy` + `cargo test` on `examples/`, and checks the `wasm32-unknown-unknown` / `x86_64-unknown-none` targets where installed.
4. **Verify:** run `just ci` (`rs`, `rs-extended`, `site`, `shell`, `deny`, `vet`, and the new `examples` check).

## Related

- [Generate /api.md from rustdoc JSON, expose API map and compat matrix, and upgrade /llms.txt](/quest/m4/consumer-docs/generated-api-and-llms-txt.md) - indexes `/cookbook.md` in `/llms.txt`
- [Single-source adapter rustdoc, enrich swap READMEs, and fix unsafe doctests and stale docs](/quest/m4/consumer-docs/single-source-adapter-docs-and-fixes.md) - links runnable examples from adapter READMEs
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - updates `docs/cookbook.md` and `rind/examples/` automatically via CI doctests/builds when landed
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - updates `docs/cookbook.md` and `rind/examples/` automatically via CI doctests/builds when landed
- [Explicit additive std, alloc, and wasm_js Cargo features and cfg-gated ctgrind](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - simplifies the `no_std` and `wasm-browser` examples once landed
- [Trim workspace dev-dependencies and benchmark crate dependencies](/quest/m4/trim-workspace-dev-and-bench-deps.md) - aligns with retiring `rind-rustls/examples/` dev-deps
