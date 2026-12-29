# [S] Type RSA-OAEP labels with OaepLabel<'a> and close remaining #[must_use] gaps

## Goal

Eliminate silent `(message, label)` / `(ciphertext, label)` argument swaps on RSA-OAEP and close the remaining `#[must_use]` gaps on streaming verifiers, non-`Result` producers, and unique-nonce wrappers across `rind`:

- Add a typed `rsa::OaepLabel<'a>(&'a [u8])` (`OaepLabel::EMPTY`, infallible `const fn new(&'a [u8]) -> Self`, `as_bytes(&self) -> &'a [u8]`, `AsRef<[u8]>`, `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq`) and update `rsa::EncryptingKey::encrypt(&self, message: &[u8], label: OaepLabel<'_>)` and `rsa::DecryptingKey::decrypt(&self, ciphertext: &[u8], label: OaepLabel<'_>)` to take `OaepLabel<'_>` instead of a raw `&[u8]`. Today `encrypt`/`decrypt` take two consecutive `&[u8]` slices in the opposite order from `aead` (`aad, in_out`), `hpke` (`aad, in_out`), and `ml_dsa` (`context, message`), so swapping `(label, message)` compiles and silently encrypts the label (often `b""`) while hashing the plaintext as the OAEP label.
- Add `#[must_use]` to the remaining security-critical streaming types, non-`Result` outputs, and unique-nonce wrappers not covered by [hpke-typing-and-must-use](/quest/m4/api-cleanup/hpke-typing-and-must-use.md), [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md), [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md), or [monomorphic-hmac-hkdf-pbkdf2](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md):
  - `ml_dsa::Signer<'_, P>` and `ml_dsa::Verifier<'_, P>` (`rind/src/high/signature/ml_dsa.rs`) — dropping a `Verifier` after `.update()` silently skips verification, and once [ml-dsa-typed-context](/quest/m4/api-cleanup/ml-dsa-typed-context.md) makes `PublicKey::verifier` infallible, dropping its return value would not even warn via `Result`.
  - `aead::quic::HeaderProtectionKey::mask` (`rind/src/aead/quic.rs`), `kem::Ciphertext<A>` (`rind/src/high/kem.rs`), `rsa::Ciphertext` and `rsa::Plaintext` (`rind/src/high/oaep.rs`), `aead::RandomNonce`, `aead::Nonce`, `aead::gcm::Iv<'_>`, and `cipher::CbcIv`.

All workspace callers, adapters, rustdoc examples, `docs/migrating/guide.md`, and RSA-OAEP Lean proofs pass.

Non-goals: keeping raw `&[u8]` label overloads alongside `OaepLabel<'_>` (one way to do each job per `AGENTS.md`), changing `rind-aws-lc-rs`'s upstream `OaepPublicEncryptingKey`/`OaepPrivateDecryptingKey` API, or adding `#[must_use]` to `Result`-returning length-shrinking slice returns (handled separately in [in-place-open-must-use-slice](/quest/m4/api-cleanup/in-place-open-must-use-slice.md)).

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Add infallible `rsa::OaepLabel<'a>` (`OaepLabel::EMPTY`, `const fn OaepLabel::new(&'a [u8]) -> Self`) while keeping the `(message, label)` / `(ciphertext, label)` parameter order — matches RFC 8017 section 7.1.1 and `aws-lc-rs`, makes swaps uncompilable at zero runtime cost, and avoids fallible construction since OAEP has no 255-byte ceiling like FIPS 204's ML-DSA context (rejected: flipping argument order to `(label, message)` after typing, which adds churn without extra safety; leaving raw `&[u8]` with a doc comment; fallible `OaepLabel::new` returning `Result`).
- ✅ Bundle the remaining `#[must_use]` audit (`ml_dsa::{Signer, Verifier}`, `HeaderProtectionKey::mask`, `kem::Ciphertext`, `rsa::{Ciphertext, Plaintext}`, `aead::{Nonce, RandomNonce, gcm::Iv}`, `cipher::CbcIv`) into this `[S]` quest rather than expanding [hpke-typing-and-must-use](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) — keeps every quest small and parallel (rejected: leaving streaming `ml_dsa::Verifier` unmarked; bloating `hpke-typing-and-must-use.md`).

Implementation steps:

1. **Typed `rsa::OaepLabel<'a>` (`rind/src/high/oaep.rs`, `rind/src/lib.rs`):**
   - Define `pub struct OaepLabel<'a>(&'a [u8]);` (exported as `rind::rsa::OaepLabel`) with `pub const EMPTY: Self = Self(&[]);`, `pub const fn new(bytes: &'a [u8]) -> Self`, `pub const fn as_bytes(&self) -> &'a [u8]`, `AsRef<[u8]>`, `Clone`, `Copy`, `Debug`, `PartialEq`, and `Eq`.
   - Update `EncryptingKey::encrypt(&self, message: &[u8], label: OaepLabel<'_>) -> Result<Ciphertext, Error>` and `DecryptingKey::decrypt(&self, ciphertext: &[u8], label: OaepLabel<'_>) -> Result<Plaintext, Error>`, passing `label.as_bytes()` to the internal `Encrypt`/`Decrypt` function pointers.
   - Add unit tests confirming `OaepLabel::EMPTY == OaepLabel::new(b"")` and a `compile_fail` doctest confirming swapping `(OaepLabel::EMPTY, message)` fails to compile.
2. **Remaining `#[must_use]` sweep:**
   - Add `#[must_use = "..."]` on `ml_dsa::Signer<'a, P>` and `ml_dsa::Verifier<'a, P>` (`rind/src/high/signature/ml_dsa.rs`).
   - Add `#[must_use]` on `aead::quic::HeaderProtectionKey::mask` (`rind/src/aead/quic.rs`), `kem::Ciphertext<A>` (`rind/src/high/kem.rs`), `rsa::Ciphertext` and `rsa::Plaintext` (`rind/src/high/oaep.rs`), `aead::RandomNonce`, `aead::Nonce` (`rind/src/aead.rs`), `aead::gcm::Iv<'a>` (`rind/src/aead/gcm.rs`), and `cipher::CbcIv` (`rind/src/mid/aes_cbc.rs`).
3. **Update callers, docs, and proofs:**
   - Update `rind-aws-lc-rs/src/rsa.rs`, `rind/src/lib.rs` doctests, `rind-tests/`, `rind-bench/`, `fuzz/`, and `docs/migrating/guide.md`.
   - Re-extract with Aeneas if `high::oaep::{EncryptingKey::encrypt, DecryptingKey::decrypt}` is in the extracted set and update RSA-OAEP Lean proofs (`RsaOaepApi`); verify with `just prove lean --changed`, `admin/ctgrind`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Type ml_dsa context strings with Context<'a>](/quest/m4/api-cleanup/ml-dsa-typed-context.md) - sibling typed-context pattern whose infallible `verifier(context)` relies on `#[must_use]` on `ml_dsa::Verifier`
- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - covers one-shot signature and secret `#[must_use]` attributes
- [Return a #[must_use] PlaintextSlice from length-shrinking in-place decrypt and unwrap APIs](/quest/m4/api-cleanup/in-place-open-must-use-slice.md) - covers `#[must_use]` on shortened in-place decryption slices
