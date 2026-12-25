# [S] Single-source adapter rustdoc, enrich swap READMEs, and fix unsafe doctests and stale docs

## Goal

Eliminate `docs.rs`-vs-`README.md` drift across every published adapter, make the three primary drop-in adapter READMEs (`rind-ring`, `rind-aws-lc-rs`, `rind-rustls`) self-contained 5-minute swap guides (automatically shared across crates.io, `docs.rs`, and `/from/<slug>`), replace unsafe doctests, and fix verified stale/contradictory migration and API docs not already owned by other quests.

Non-goals: editing the `rind-aws-lc-rs 1.0.3` `tls_prf` warnings ([core-prose-and-stale-fixes](/quest/m0/prose-diet/core-prose-and-stale-fixes.md)), updating `docs/architecture.md`'s `cipher` bullet ([adapter-zeroing-and-ct-doc-sync](/quest/m2/adapter-zeroing-and-ct-doc-sync.md)), changing `rind-rustls`'s cipher-suite order ([rustls-suite-order-and-ticketer](/quest/m0/rustls-suite-order-and-ticketer.md)), or creating standalone `docs/migrating/from-*.md` files that duplicate adapter READMEs.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` consumer-docs & migration audit): ✅ single-source drop-in migration instructions inside adapter `README.md` files (shared with `docs.rs` via `#![doc = include_str!("../README.md")]` and with `/from/<slug>` via `site/src/lib/from.ts`) instead of adding standalone `from-*.md` files (rejected: adding three standalone `docs/migrating/from-*.md` files; keeping current drifted rustdoc).

Implementation steps:

1. **Single-source adapter crate docs via `#![doc = include_str!("../README.md")]`:**
   - Replace hand-duplicated crate-level doc comments in `rind-ring/src/lib.rs`, `rind-rustls/src/lib.rs`, `rind-rcgen/src/lib.rs`, `rind-dimpl/src/lib.rs`, `rind-jsonwebtoken/src/lib.rs`, `rind-str0m/src/lib.rs`, and `rind-object-store/src/lib.rs` with `#![doc = include_str!("../README.md")]` (matching `rind` and `rind-aws-lc-rs`). Ensure all fenced Rust blocks in those READMEs pass `cargo test --doc` cleanly (using `no_run` or hidden `# fn main()` only where needed without breaking `site/src/lib/readme.ts` parsing).
   - Update `quest.toml` (`[tests.wasm]`, `[tests.nostd]`, `[tests.msrv]`) so `rind-*/README.md` is tracked alongside `rind-aws-lc-rs/README.md` as a compile input for rustc's `include_str!`.
2. **Enrich primary drop-in adapter READMEs (`rind-ring/README.md`, `rind-aws-lc-rs/README.md`, `rind-rustls/README.md`):**
   - Add a concise 30-second route picker at the top of each: binary with transitive callers (`[patch.crates-io]` via `rind-patch` + `cargo update -p ...`) vs single-crate rename vs library opt-in feature (`extern crate rind_ring as ring;` / `builder_with_provider(Arc::new(rind_rustls::default_provider()))`), plus the exact `cargo tree --target all -e normal,build -i ...` verification command.
   - In `rind-rustls/README.md` (and root `README.md`): note that `.install_default().unwrap()` panics on the second call in a shared test process (use `let _ = ...install_default();` in a test helper, or pass `builder_with_provider` in libraries), and add compact copy-paste `Cargo.toml` snippets for the top stacks (`reqwest` `rustls-no-provider`, `hyper-rustls` `default-features = false` + `with_provider_and_*`, `tokio-rustls` `default-features = false`, TLS 1.3-only `rind-rustls` with `default-features = false, features = ["std"]`).
   - Keep `site/src/lib/readme.ts`'s structural invariants intact (`parse()` checks title/badges, `## What rind cannot back`, versioned TOML dependency, no raw HTML in body).
3. **Fix unsafe doctests and add targeted 2-line `# Pitfalls` / `# Security` notes:**
   - `rind/src/lib.rs`: replace the AEAD module doctest's `let nonce = || Nonce::assume_unique_for_key([0; 12]);` with `Nonce::from_sequence(&iv, 0)` (or `RandomizedNonceKey`) so LLMs never copy a zero-nonce closure.
   - `README.md`: note that `rind::cpu::Dit::hold()` is `!Send` and cannot be held across `.await` in multi-threaded async runtimes (matching `rind-rustls/README.md`).
   - Add concise pitfall callouts on high-footgun rustdoc entries: `aead::Key::open_in_place` and `RandomizedNonceKey::open_in_place` (returns `&mut [u8]` prefix without truncating `Vec<u8>`), `ecdsa::KeyPair::sign` (hedged RFC 6979 drawing 16 random bytes from `getrandom`, not deterministic), `pbkdf2::Secret::derive` & `argon2::Secret::derive` (minimum stored length required by `verify`: HMAC output length / 16 bytes), and `digest::Digest` / `hmac::Tag` (deliberately no `PartialEq`—verify with `hmac::verify` or `constant_time::verify`, never `.as_ref() ==`).
4. **Fix verified stale/contradictory docs:**
   - `docs/migrating/guide.md`:
     - Update the `webpki 0.22` row: remove the false claim that "`rind-ring` leaves out ring's `io` DER reader" (`rind-ring/src/io.rs` and `rind-ring/src/io/der.rs` implement `io::Positive` and `io::der`); state the verified status accurately.
     - Update the `snow` row and `Adapters` bullet: remove the false claim that `rind` "cannot yet load a static X25519 key" (`agreement::PrivateKey::from_scalar` supports X25519; only BLAKE2 remains absent from the public API).
     - Add a one-line version note at the top clarifying that `main`'s guide reflects `main` (including unreleased `0.7` items like `argon2::Config` and `slh_dsa` context) while `docs.rs` / `/from/<slug>` reflect the latest crates.io release.
   - `rind-object-store/README.md`: replace `reqwest = { features = ["native-tls"] }` with `reqwest` on `rustls-no-provider` + `rind-rustls` so it agrees with `docs/migrating/guide.md`.
   - `rind/src/high/digest.rs`: change `SHA1`'s doc line from "No signature algorithm accepts it" to clarify that no signing algorithm accepts it while legacy RSA verification lives under `rsa::verify::legacy`.
   - `docs/architecture.md`: add `Prk` and `Prk::fill` to the `hkdf` module bullet.
5. **Verify:** run `just ci` (`rs`, `rs-extended` including doctests, `site`, `adapters`, `shell`, `audit`).

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - owns the `rind-aws-lc-rs 1.0.3` `tls_prf` doc fixes
- [Enforce adapter KeyPair drop zeroing and sync CT/platform docs](/quest/m2/adapter-zeroing-and-ct-doc-sync.md) - owns `docs/architecture.md`'s `AES-CBC` bullet
- [Align rind-rustls cipher suites, signature order, and empty-ticket decryption with upstream](/quest/m0/rustls-suite-order-and-ticketer.md) - updates `rind-rustls` suite ordering and `iroh` doc row
- [Generate /api.md from rustdoc JSON, expose API map and compat matrix, and upgrade /llms.txt](/quest/m4/consumer-docs/generated-api-and-llms-txt.md) - consumes these READMEs and `guide.md` on the site
