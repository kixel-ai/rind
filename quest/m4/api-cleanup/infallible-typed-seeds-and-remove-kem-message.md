# [S] Remove public kem::Message and make fixed-length seed constructors infallible and swap-proof

## Goal

Remove `rind`'s sole public caller-supplied ephemeral-randomness API and eliminate runtime-only length errors and same-length slice swaps on deterministic seed key constructors:

- Remove `rind::kem::Message` from the public API (`rind/src/high/kem.rs`, `rind/src/lib.rs`, `rind/src/zeroize_on_drop.rs`, `rind-tests/tests/zeroing.rs`, `admin/drop-manifest`, and `proofs/Rind/Drop/*Listing.lean`). `kem::Message::from_random_bytes(&mut [u8; 32]).encapsulate(&ek)` directly contradicts `docs/architecture.md` and `docs/randomness.md` ("No rind API takes a random source"), breaks ML-KEM IND-CCA2 if a caller reuses or biases the 32 bytes, and has zero production or adapter callers across the workspace. Keep `mid::mlkem::Message` strictly `pub(crate)` for internal FIPS 203 ACVP / HPKE test vectors.
- Make fixed-length deterministic seed constructors infallible and array-typed (matching `aead::Key::<A>::new(&A::KeyBytes)` and `ChaCha20::new(&[u8; 32])`):
  - `ed25519::KeyPair::from_seed(seed: &[u8; 32]) -> Self` (with `ed25519::Seed::as_bytes(&self) -> &[u8; 32]`).
  - `ml_dsa::KeyPair::<P>::from_seed(seed: &[u8; 32]) -> Self` (with `ml_dsa::Seed::as_bytes(&self) -> &[u8; 32]`).
  - `kem::DecapsulationKey::<A>::from_seed(seed: &A::SeedBytes) -> Self` (exposing a public associated `type SeedBytes: AsRef<[u8]> + Copy` on `kem::Algorithm` — `[u8; 64]` for `MlKem*` and `[u8; 32]` for `XWing` — with `kem::Seed::<A>::as_bytes(&self) -> &A::SeedBytes`), making X-Wing (32 B) vs ML-KEM (64 B) seed confusion a compile-time error instead of runtime `KeyRejected`.
- Change `ed25519::KeyPair::from_seed_and_public_key` from `(seed: &[u8], public_key: &[u8])` (two indistinguishable 32-byte slices where swapping arguments feeds the public key into SHA-512 scalar derivation) to `(seed: &[u8; 32], public_key: &ed25519::PublicKey) -> Result<Self, Error>`, making `(seed, public_key)` swaps and wrong-length seeds uncompilable.

All workspace callers, adapters, tests, `docs/migrating/guide.md`, drop-glue listings, and Lean proofs pass.

Non-goals: keeping slice-based `from_seed(&[u8])` alongside fixed-array `from_seed` (one way to do each job per `AGENTS.md`), changing wire-input `PublicKey::new(&[u8])` / `EncapsulationKey::new(&[u8])` / `DecapsulationKey::new(&[u8])` (variable untrusted wire slices), changing `ecdsa::KeyPair::from_scalar_and_public_key` (folded into [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md)), or changing adapter upstream APIs.

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Delete `rind::kem::Message` from the public API while keeping `mid::mlkem::Message` `pub(crate)` for internal KATs — verified zero adapter callers (`rind-aws-lc-rs`, `rind-rustls`, `rind-ring`, etc.), removes a live IND-CCA2 footgun contradicting `docs/randomness.md`, and shrinks `Drop` proof listings and `MlKemApi.lean` (rejected: keeping `kem::Message` behind a `legacy`/testing module, which violates `VISION.md`'s no-proof-feature/test-only-API stance; keeping it public with docs).
- ✅ Make `ed25519`/`ml_dsa`/`kem` `from_seed` infallible over fixed arrays (`&[u8; 32]` / `&A::SeedBytes`) and type `ed25519::KeyPair::from_seed_and_public_key(&[u8; 32], &ed25519::PublicKey)` — matches `monomorphic-aead` / `monomorphic-cipher-and-key-wrap`'s infallible fixed-array constructors and makes `(seed, public_key)` swaps and ML-KEM/X-Wing seed mixups compile-time errors (rejected: keeping fallible `&[u8]` constructors; adding `from_seed_bytes` aliases).

Implementation steps:

1. **Move ML-KEM known-answer encapsulation tests into `rind`, then remove public `kem::Message` and add `SeedBytes` (`rind/src/mid/mlkem.rs`, `rind/src/high/kem.rs`, `rind/src/lib.rs`, `rind/src/zeroize_on_drop.rs`):**
   - Before deleting public `kem::Message`, move the deterministic ML-KEM encapsulation test suites that rely on `rind-test-support` (already a `rind` dev-dependency) from `rind-tests/tests/it/unit/high/kem.rs` into `rind` crate unit tests (`rind/src/high/kem.rs` / `rind/src/mid/mlkem.rs` `#[cfg(test)]`) calling `pub(crate) mid::mlkem::Message` / `encaps_internal` directly: `wycheproof_encaps`, FIPS 203 ACVP encapsulation for ML-KEM-512/768/1024 (removing the `function == "encapsulation"` skip at `rind/src/mid/mlkem.rs:1993-1996`), CCTV encapsulation tests, and BoringSSL `Entropy` encapsulation cases.
   - Update `matches_rustcrypto` in `rind-tests/tests/it/unit/high/kem.rs:728-755` so it cross-checks randomized `ours.public_key().encapsulate()` decrypted by RustCrypto `ml_kem::DecapsulationKey::decapsulate` alongside `theirs_public.encapsulate_deterministic(&m)` decapsulated by `ours.decapsulate` (and altered-ciphertext implicit rejection), retaining full independent-implementation coverage of both encapsulation and decapsulation per `AGENTS.md` without adding a new dev-dependency to `rind`.
   - Delete `pub struct Message` and its `impl`s from `rind/src/high/kem.rs` and its re-export in `rind/src/lib.rs`, migrate the deterministic HPKE ML-KEM test-vector call at `rind/src/high/hpke.rs:1481` (`kem::Message::from_random_bytes(&mut m).encapsulate(key)`) onto `pub(crate) mid::mlkem::Message` / `encaps_internal`, remove `Message`-specific unit tests (`rind-tests/tests/it/unit/high/kem.rs:199,219,226`) and `encapsulated_from_a_message_*` from `rind-tests/tests/crosschecks_pq.rs` (`encapsulated_by_ours_*` retains `aws-lc-rs` encapsulation differential coverage), remove `crate::kem::Message` from `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, and run `admin/drop-manifest --fix`.
   - Add public `type SeedBytes: AsRef<[u8]> + Copy;` on `kem::Algorithm` (`[u8; 64]` for `MlKem*`, `[u8; 32]` for `XWing`, keeping `mid::mlkem::FixedArray` private to avoid `private_bounds` errors and checking `UPSTREAM.md`'s duplicate trait-clause normalization in `admin/prove` if `Algorithm` bounds change), change `DecapsulationKey::<A>::from_seed(seed: &A::SeedBytes) -> Self`, and add `kem::Seed::<A>::as_bytes(&self) -> &A::SeedBytes`.
   - Update `rind/src/high/hpke.rs` (`from_seed` converting `&[u8]` to `&A::SeedBytes` before calling infallible `kem::DecapsulationKey::from_seed`).
2. **Infallible `ed25519` and `ml_dsa` seeds and swap-proof `from_seed_and_public_key`:**
   - In `rind/src/high/ed25519.rs` and `rind/src/high/signature/ed25519.rs`: change `Ed25519SigningKey::from_bytes` to infallible `from_seed(&[u8; 32]) -> Self` (checking the 32-byte length in `from_pkcs8_der`), change `ed25519::KeyPair::from_seed(seed: &[u8; 32]) -> Self`, add `ed25519::Seed::as_bytes(&self) -> &[u8; 32]`, and change `ed25519::KeyPair::from_seed_and_public_key(seed: &[u8; 32], public_key: &PublicKey) -> Result<Self, Error>`. Add a `compile_fail` doctest confirming swapping `(public_key, seed)` fails to compile.
   - In `rind/src/high/signature/ml_dsa.rs`: change `ml_dsa::KeyPair::<P>::from_seed(seed: &[u8; 32]) -> Self` (validating `seed.as_octets().try_into()` inside `from_pkcs8` before calling `Self::from_seed`) and add `ml_dsa::Seed::as_bytes(&self) -> &[u8; 32]`.
3. **Update adapters, tests, docs, and Lean proofs:**
   - Update `rind-ring/src/signature.rs` (replacing `from_seed_unchecked`'s hand-built PKCS#8 v1 wrapper with `try_into()` + infallible `ed25519::KeyPair::from_seed`, and deriving in `from_seed_and_public_key` then comparing `key.public_key().as_ref() == public_key` to preserve exact `ring` `KeyRejected` reasons on malformed public keys), `rind-aws-lc-rs/src/{signature.rs, pqdsa.rs}` (same exact `KeyRejected` parity), `rind-rustls/src/sign.rs`, `rind-tests/`, `rind-bench/`, `fuzz/`, and `docs/migrating/guide.md`.
   - Remove `--start-from crate::high::kem::Message::encapsulate` from `proofs/extract/shared.toml`, delete `Message::encapsulate`'s wrapper theorem from `proofs/Rind/*/MlKemApi.lean`, refresh `proofs/Rind/Drop/{X86_64,Aarch64}Listing.lean` via `admin/drop-listings`, and update Ed25519 / ML-DSA / ML-KEM / X-Wing `from_seed` Lean proofs.
   - Verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, `admin/drop-listings`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, `admin/drop-listings`, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - applies the same fixed-array + `&PublicKey` swap-proofing to `ecdsa::KeyPair::from_scalar_and_public_key` once ECDSA is monomorphic
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
