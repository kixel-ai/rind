# [L] Match aws-lc-rs 1.20.0's API and semantics in rind-aws-lc-rs

## Goal

`rind-aws-lc-rs` offers `aws-lc-rs` 1.20.0's public API, and `admin/adapter-api rind-aws-lc-rs` passes with `Cargo.lock` at 1.20.0. It also matches 1.20.0 in the two places [#2871](https://github.com/kixel-ai/rind/issues/2871) reports: how `TlsRecordSealingKey` fails on a message too long to seal, and verifying with RFC 4055 `id-RSASSA-PSS` public keys.

Non-goals: loosening core `rind::rsa`, which keeps refusing `id-RSASSA-PSS`; a release-profile guard for `dev-tests-only`; the `kdf` module, whose new `sshkdf` falls under the omission the README already lists; and `kixel-ai/rind-patch`'s own version bump.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`):

- ✅ Support `id-RSASSA-PSS` `SubjectPublicKeyInfo` keys inside `rind-aws-lc-rs`: check `RSASSA-PSS-params`, load the inner key, and restrict it to PSS verification, with core `rind::rsa` strict (rejected: documenting the refusal in the README only).
- ✅ Leave the `dev-tests-only` release-profile panic to the shim, which has it since [rind-patch#12](https://github.com/kixel-ai/rind-patch/pull/12) (rejected: a duplicate `build.rs` guard in `rind-aws-lc-rs`).
- ✅ Bump only `aws-lc-rs`, not the rest of [#2813](https://github.com/kixel-ai/rind/pull/2813), which is held for `bindgen` and `object_store` MSRV breakage (rejected: waiting for it).
- ✅ Return `None` from the new `get()` lookups for algorithms rind cannot back (SHA-3, SHA-224, secp256k1), say so in the README, and fix its wrong claim about `pbkdf2::verify` panicking.

Line numbers below are from `main` at `7151e3904` and from the published 1.20.0 crate.

1. **Bump.** Raise `aws-lc-rs` from `"1.19"` to `"1.20"` in `rind-aws-lc-rs/Cargo.toml` and `fuzz/Cargo.toml`, and `aws-lc-sys` from `"0.47"` to `"0.48"` in `rind-tests/Cargo.toml` and `fuzz/Cargo.toml`, or the lockfile keeps two copies of AWS-LC. Then run `cargo update -p aws-lc-rs --precise 1.20.0`, which moves only those two crates. Refresh the vendored tests as `rind-aws-lc-rs/tests/aws-lc-rs/README.md` says under "Updating". `admin/lean_foundations.py:242` asks for the `KeyOk` policy's clauses to be read again when these pins move; `@kixelated` must approve any edit there.
2. **Shorter borrows.** `RsaEncoding::encoding` takes `&self` and returns `&RsaSignatureEncoding`, and `RsaKeyPair::sign` takes `&dyn RsaEncoding`, neither `'static` (`rind-aws-lc-rs/src/rsa.rs:149,674`).
3. **Algorithm lookups.**
   - ECDSA: export `EcdsaCurve` (all four variants, `P256K1` included) and `EcdsaSignatureFormat`. Add `get`, `curve`, `digest_algorithm` and `signature_format` to both algorithm types, and `verification_algorithm` to the signing one, all `const fn`.
   - RSA: export `RsaSignaturePadding`. Add `get`, `digest_algorithm`, `padding`, `pss_salt_length` and `copy_with_pss_salt_length` to `RsaParameters` and `RsaSignatureEncoding`. Make `min_modulus_len` and `max_modulus_len` `const`, and give `RsaSignatureEncoding` `PartialEq` and `Eq`.
   - `get` returns `Some` for P-256, P-384 and P-521, or either RSA padding, with SHA-256, SHA-384 or SHA-512. Everything else is `None`, including SHA-512/256, which rind signs nothing with. The adapter exports no `digest::SHA224`, so nobody can ask for it.
   - `RsaParameters::get` takes minimum key sizes up to 8192 bits, but most of rind's algorithms stop at a 2048-bit floor, so the adapter must check the modulus against the requested range itself.
   - `RsaParameters` and `RsaSignatureEncoding` compare and print by constant name today. Derive both from the padding, hash, salt length and range instead, as 1.20.0 does.
4. **ECDSA rebinding.** `EcdsaKeyPair::with_algorithm` returns the same key under another algorithm for its curve, and `KeyRejected::wrong_algorithm()` for another curve. A `rind::ecdsa::KeyPair` is bound to its algorithm, so reload it from its scalar and public key, which adds nothing to rind's API.
5. **Appending seals.** Add `seal_out_of_place_append` to `LessSafeKey` and `TlsRecordSealingKey`, behind `alloc`. On failure `out` keeps its length and contents. Clear any plaintext copied past that length before truncating, since the caller owns the buffer. Set `ring-io = ["alloc"]`; [rsa-hardening-and-components](/quest/m4/api-cleanup/rsa-hardening-and-components.md) adds `dep:untrusted` once that dependency can be optional. Correct the README and manifest comments that say `alloc` changes nothing.
6. **ML-DSA.** Add `PqdsaKeyPair::seed`, which fails for a key loaded from its expanded form, `encoding::PqdsaSeedRaw`, wiped on drop, and `PqdsaSigningAlgorithm::verification_algorithm`. Behind `unstable`, add `PqdsaKeyPair::sign_with_context`, `PqdsaVerifier` and `signature::MAX_SIGNATURE_CONTEXT_LEN`, over the contexts `rind::ml_dsa` already takes.
7. **RSA components.** 1.20.0 runs `RSA_check_key` on `PublicKeyComponents` wherever they are used. The adapter already validates them through `PublicEngine::from_components`, so confirm it accepts, refuses and names the same cases: `InvalidEncoding` for an empty component or a leading zero, `InconsistentComponents` for an even modulus or a bad exponent.
8. **TLS seals that are too long.** #2871 asks to refuse these before the buffer or nonce changes, as it says upstream does. Upstream does not:
   - `check_per_nonce_max_bytes` (`src/aead/unbound_key.rs:352`) compares with `max_input_len`, which is `u64::MAX` for AES-GCM (`src/aead/aes_gcm.rs:15`), so it never refuses a real length.
   - AWS-LC then advances the counter (`e_aes.c:1448,1555`) before GCM checks the length, and clears the output on any failure (`aead.c:229-235`).

   The adapter already uses up the nonce, but leaves the plaintext in the buffer. Match upstream: keep using the nonce, and clear the output, in every seal method including the new one. [#2875](https://github.com/kixel-ai/rind/pull/2875) adds `Algorithm::takes_message`, the length check this needs.
9. **PSS-only keys.** `UnparsedPublicKey` and `ParsedPublicKey` accept an `id-RSASSA-PSS` `SubjectPublicKeyInfo` and never verify PKCS#1 v1.5 with it. Absent parameters allow any PSS algorithm. Otherwise the message and MGF1 hashes must both equal the algorithm's, and the salt length is a minimum. Malformed parameters are an error, and hostile input, so parse them strictly and without panics. `rsa::PublicKey::from_der` and `rsa::PublicEncryptingKey::from_der` do what 1.20.0 does with one: the first loads it and documents that the restriction is lost.
10. **README.** List the `get()` combinations that return `None`. Replace "It panics wherever aws-lc-rs panics" with a claim that excepts `pbkdf2::verify`, which returns `Err(Unspecified)` for an over-long value (`rind-aws-lc-rs/src/pbkdf2.rs:60`).

[#2892](https://github.com/kixel-ai/rind/pull/2892), an open contributor PR, implements steps 8 and 9 except that both `from_der` loaders still refuse PSS-only keys, and the `pbkdf2::verify` half of step 10. If it has landed, keep its code and do only what is left.

**Tests.** Compare each step with `aws-lc-rs` 1.20.0: every `get()` combination, `with_algorithm` across curves, contexts of 0, 255 and 256 bytes, and PSS-only keys with absent, matching, mismatched and malformed parameters. Test the over-long TLS limit by length, since a real message is 64 GiB. Add ctgrind cases for `with_algorithm`, `seed`, `sign_with_context` and the appending seals, and zeroing tests for `PqdsaSeedRaw`.

**Checks.** `admin/adapter-api rind-aws-lc-rs`, `just ci`, `CHECK_MODULES=adapters just ci`, `CHECK_MODULES=nostd just ci`, `CHECK_MODULES=wasm just ci`, `admin/ctgrind`, and `sh/cooldown.sh` and `cargo vet --locked` for the bump.

**Version.** The manifest's 1.1.0 is ahead of the last release tag, 1.0.4, and stands if still unreleased. If `sh/semver.sh` calls step 2 breaking, it restores upstream's API, so use a `fix(rind-aws-lc-rs)!:` title and set the version by hand, as [CONTRIBUTING.md](/CONTRIBUTING.md#releases) says.

## Closes

- [#2870](https://github.com/kixel-ai/rind/issues/2870)
- [#2871](https://github.com/kixel-ai/rind/issues/2871)

## Related

- [Fix adapter heap-zeroing leak, scatter copy, KeyRejected descriptions, and ring Arc](/quest/m0/adapter-zeroing-scatter-and-parity.md) - [#2875](https://github.com/kixel-ai/rind/pull/2875) adds `takes_message` and changes the same `aead.rs`, `rsa.rs`, `signature.rs` and `pqdsa.rs`
- [Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing](/quest/m4/api-cleanup/rsa-hardening-and-components.md) - makes `untrusted` optional behind `ring-io`, and gives this adapter its own RSA key loader
- [Type ml_dsa and slh_dsa context strings with Context<'a>](/quest/m4/api-cleanup/ml-dsa-typed-context.md) - changes the rind calls behind `sign_with_context` and `PqdsaVerifier`, whose own signatures stay upstream's
- [Trim published adapter dependencies across rind adapters](/quest/m4/trim-published-adapter-deps.md) - [#2883](https://github.com/kixel-ai/rind/pull/2883) edits the same manifest and `rsa.rs`
- [Adapter drop-zeroing and CT/platform doc sync](/quest/m2/adapter-zeroing-and-ct-doc-sync.md) - [#2782](https://github.com/kixel-ai/rind/pull/2782) edits the same `rsa.rs` and `signature.rs`
- [kixel-ai/rind-patch: bump the shim to 1.20 parity](https://github.com/kixel-ai/rind-patch/blob/main/quest/m1/bump-rind-aws-lc-rs-1-20.md) - waits for this to reach crates.io, and its weekly drift check alerts until then
