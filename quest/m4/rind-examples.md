# [S] Add runnable examples for the core rind crate

## Goal

Ship a focused, CI-compiled set of runnable examples under `rind/examples/` demonstrating `rind`'s settled pre-1.0 idioms so developers evaluating `rind` from `crates.io` or `docs.rs` have copy-pasteable, verified starting points covering authenticated encryption, post-quantum key exchange, signatures, key encoding, password hashing, and Arm DIT guards.

Non-goals: adding examples for `rind-*` adapters (hosted in the isolated zero-legacy-crypto `examples/` workspace in [doctested-cookbook-and-isolated-examples](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md)), duplicating unit test suites, or introducing new dev-dependencies just for examples.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit): ✅ defer `rind/examples/` behind [api-cleanup](/quest/m4/api-cleanup/README.md) so examples target the final monomorphic pre-1.0 API without churn, while landing adapter examples immediately (rejected: deferring all examples; skipping `examples/` binaries).

Implementation scope:

1. **Add focused `rind/examples/*.rs` binaries** (using only `rind` and `std`, compiled and run in CI):
   - `aead.rs`: sealing/opening with `Nonce::from_sequence` and streaming `Sealer` / `Opener` (or the settled monomorphic AEAD types).
   - `hpke.rs`: single-shot HPKE sender/recipient round-trip.
   - `kem_hkdf.rs`: hybrid X-Wing / ML-KEM-768 encapsulation + HKDF key derivation.
   - `signatures.rs`: Ed25519 / ECDSA and streaming ML-DSA signing and verification (with `required-features = ["ml-dsa"]` in `rind/Cargo.toml` if gated).
   - `keys.rs`: PKCS#8 / SPKI key generation, serialization, and loading.
   - `argon2.rs`: Argon2id password hashing (omit if [PR #2737](https://github.com/kixel-ai/rind/pull/2737) removes Argon2id before this quest starts).
   - `dit.rs`: guarding secret-handling work on Arm with `rind::cpu::Dit::hold()`.
2. **Link and verify:**
   - Link the examples from `rind/src/lib.rs` crate-root rustdoc.
   - Verify `cargo test --examples -p rind`, `cargo run --example <name> -p rind` for each example, and `just ci`.

## Required

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - settles the monomorphic public API signatures so examples are written once against the final pre-1.0 surface

## Related

- [Single-source adapter docs, polish docs.rs metadata, and fix unsafe doctests](/quest/m4/consumer-docs/single-source-adapter-docs-and-fixes.md) - delivers dedicated `rind/src/lib.rs` crate-root rustdoc where these examples are linked
- [Ship doctested docs/cookbook.md and an isolated zero-legacy-crypto examples/ workspace](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md) - delivers `docs/cookbook.md` and all runnable adapter examples in a zero-legacy-crypto workspace
