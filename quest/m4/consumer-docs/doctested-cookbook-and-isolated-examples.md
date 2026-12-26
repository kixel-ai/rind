# [S] Ship doctested docs/cookbook.md and publish /cookbook on the site

## Goal

Provide complete, copy-paste-safe, CI-doctested recipes for direct `rind` usage in one compact `docs/cookbook.md` published at `/cookbook` (`/cookbook.md`):

- Add `docs/cookbook.md` with minimal end-to-end direct `rind` recipes (AEAD `RandomizedNonceKey` + `Nonce::from_sequence` + `open_in_place` slice truncation, X25519 + HKDF `extract`/`expand`/`fill`, multi-algorithm signing/verification + `rind::KeyPair::from_pkcs8`/`Boxed`, and password hashing/verification with PBKDF2 and Argon2id if still present), linking to existing CI-tested adapter READMEs and target fixtures (`rind-rustls/README.md`, `rind-rcgen/README.md`, `admin/wasm-fixture/Cargo.toml`, `patch/fixture/`, `docs/platforms.md`) for ecosystem stacks, `no_std`, and WASM rather than duplicating unverified snippets.
- Include `docs/cookbook.md` in `rind/src/lib.rs` under `#[cfg(doctest)]` so `cargo test -p rind --doc` in `rs-extended` compiles and runs every code block in `docs/cookbook.md` (zero `rust,ignore` blocks) across pre-1.0 API changes, and publish `/cookbook` (`/cookbook.md`) on `rind.kixel.me`.

Non-goals: creating a separate 7-crate `examples/` workspace with its own `Cargo.lock` (`reqwest`/`hyper`/`tokio` maintenance burden and extra `sh/examples.sh` CI task — trimmed in W8-P7, since `patch/fixture/`, `sh/wasm.sh`, `sh/tasks/nostd.sh`, and adapter tests already verify builds), embedding unverified `rust,ignore` multi-crate snippets in `docs/cookbook.md`, adding `rind/examples/` binaries, adding a live LLM eval harness, or changing any public API of `rind` or its adapters.

## Plan

Trimmed 2026-12-26 (W8-P7 adversarial audit, narrowing the 2026-12-25 consumer-docs audit): ✅ ship a 100%-doctested direct-`rind` `docs/cookbook.md` + `/cookbook` site page (linking ecosystem/`no_std`/WASM setup to existing CI-tested docs and fixtures), dropping the standalone 7-crate `examples/` workspace, its separate `Cargo.lock`, and `sh/examples.sh` (rejected: maintaining a parallel `reqwest`/`hyper`/`tokio` workspace and extra CI gate alongside `patch/fixture/` and adapter tests; unverified `rust,ignore` Markdown snippets).

Implementation steps:

1. **Write `docs/cookbook.md`:**
   - Cover direct `rind` recipes (AEAD `RandomizedNonceKey` + `Nonce::from_sequence` + `open_in_place` return slice / `Vec::truncate`, X25519 + HKDF `extract`/`expand`/`fill`, `constant_time::verify` for truncated HMAC tags, multi-algorithm signing/verification + `PublicKey::from_spki` vs `from_pkcs1` + `ml_dsa` context argument + `rind::KeyPair::from_pkcs8`/`Boxed`, and PBKDF2 / Argon2id minimum verify lengths). Omit `argon2` or `slh_dsa` snippets if [PR #2737](https://github.com/kixel-ai/rind/pull/2737) or [PR #2739](https://github.com/kixel-ai/rind/pull/2739) has already removed them.
   - Keep **every** code block in `docs/cookbook.md` compiled and executed by `cargo test -p rind --doc` (no `rust,ignore` blocks). For `rustls`/`reqwest`/`rcgen`/`no_std`/WASM integration, link directly to the existing CI-tested docs and fixtures (`rind-rustls/README.md`, `rind-rcgen/README.md`, `docs/platforms.md`, `docs/randomness.md`, `admin/wasm-fixture/Cargo.toml`, `patch/fixture/`).
2. **Wire doctests and site page:**
   - Include `docs/cookbook.md` in `rind/src/lib.rs` via `#[cfg(doctest)] #[doc = include_str!("../../docs/cookbook.md")] mod cookbook_doctests {}` (strictly `cfg(doctest)`, never `cfg(doc)`, so `docs.rs` and downstream `cargo doc` never read outside the published `rind` package).
   - Add `docs/cookbook.md` to `[tests.rs]` and `[tests.rs-extended]` (`paths` and `unit_inputs` `rind = ["docs/cookbook.md"]`) in `quest.toml` so `sh/test_affected.py` stays green and cookbook edits trigger doctests.
   - Register `/cookbook` (`/cookbook.md`) in `site/src/lib/pages.ts`, `site/inputs.txt`, `quest.toml` (`[tests.site].paths`), `.github/workflows/site-deploy.yml` (`push.paths`), and `sh/test_affected.py`'s `test_site` prose set.
3. **Verify:** run `just ci` (`rs`, `rs-extended`, `site`, `shell`).

## Related

- [Expose API map and platforms pages on the site and upgrade /llms.txt](/quest/m4/consumer-docs/generated-api-and-llms-txt.md) - indexes `/cookbook.md` in `/llms.txt`
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - updates `docs/cookbook.md` automatically via CI doctests when landed
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - updates `docs/cookbook.md` automatically via CI doctests when landed
- [Explicit additive alloc and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - simplifies the `no_std` and `wasm` links/docs once landed
