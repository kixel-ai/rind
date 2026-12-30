# [M] Add additive rind 1.x API helpers needed for zero-overhead C-ABI wrapping

## Goal

Land the purely additive `rind` public API methods identified by the [C-ABI 1.0 API sufficiency audit](/quest/m4/c-abi/README.md) — with zero breaking changes to `rind` 1.0, zero compromise to `rind`'s misuse-resistant defaults, and full Lean proofs, drop-zeroing coverage, and `ctgrind` tests in the same PR:

- **RSA digest signing/verifying & raw-prehash ECDSA/RSA entrypoints:**
  - `rsa::KeyPair::sign_digest` and `rsa::PublicKey::verify_digest` taking typed `digest::Digest<H>` (for PKCS#1 v1.5 and PSS, plus `verify::legacy` SHA-1 digest verification) so streaming `EVP_DigestSignUpdate` / `EVP_DigestVerifyUpdate` hashes in constant memory instead of buffering the full message.
  - Caller-prehashed digest signing/verifying for ECDSA and RSA (`&<S::Hash as digest::Algorithm>::Output` / fixed-size hash arrays) per the settled `Maintainer:` decision in `## Waiting`, unblocking OpenSSL 3 `EVP_PKEY_sign`/`EVP_PKEY_verify` and BoringSSL `ECDSA_sign`/`ECDSA_verify`/`ECDSA_*_p1363`/`RSA_sign`/`RSA_verify`/`RSA_*_pss_mgf1` while keeping `digest::Digest<H>` free of raw `from_bytes` constructors.
- **ML-DSA raw expanded secret-key import/export:**
  - `ml_dsa::KeyPair::<P>::from_bytes(&[u8]) -> Result<Self, Error>` (FIPS 204 expanded secret key, matching `kem::DecapsulationKey::<A>::new`) and `ml_dsa::KeyPair::<P>::to_bytes(&self) -> ml_dsa::SecretKeyBytes<P>` (wiped on drop, `ZeroizeOnDrop`, matching `kem::DecapsulationKeyBytes<A>`), unblocking OpenSSL 3.5 `OSSL_PKEY_PARAM_PRIV_KEY` (`EVP_PKEY_get_raw_private_key`, a documented gap in deleted `rind-openssl`) and `rind-c` raw FIPS 204 expanded-key interop without synthetic PKCS#8 round-trips.
- **RSA private-key export & OAEP component parity:**
  - `rsa::KeyPair::to_pkcs1(&self) -> encoding::Pkcs1` (or `rsa::Pkcs1`, wiped on drop) and `rsa::KeyPair::to_components(&self)` returning a drop-zeroed owned components struct exposing `(n, e, d, p, q, dp, dq, qi)` directly from `mid::rsa_priv::RsaPrivateKey::encode_components` so OpenSSL `keymgmt_export` and BoringSSL `RSA_get0_{key,factors,crt_params}` avoid re-parsing PKCS#8 DER.
  - `rsa::DecryptingKey::from_components(&OaepAlgorithm, &KeyPairComponents<impl AsRef<[u8]>>)` (and `rsa::EncryptingKey::modulus_len(&self) -> usize` for parity with `rsa::PublicKey`, complementing `modulus_bits`/`modulus`/`exponent` from [rsa-encrypting-key-modulus-and-ctgrind-fixes](/quest/m0/rsa-encrypting-key-modulus-and-ctgrind-fixes.md)).
- **ECDSA scalar-only import & symmetric streaming/cloning helpers:**
  - `ecdsa::KeyPair::<S>::from_scalar(&S::ScalarBytes) -> Result<Self, Error>` so scalar-only imports (`OSSL_PKEY_PARAM_PRIV_KEY`, `EC_KEY_set_private_key`) pay one base-point scalar multiplication instead of two.
  - `Clone` on `aead::gcm::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, and `hkdf::Salt<H>` (for `EVP_CIPHER_CTX_copy` / `kdf_dupctx`).
  - Incremental AAD feeding on `aead::Sealer` (`AadSealer<'a, A>` typestate or `Sealer::start` + `update_aad(&mut self, aad: &[u8])` before first plaintext `update`, wiped on drop) so multi-chunk `EVP_EncryptUpdate(ctx, NULL, ..., aad)` runs in O(1) memory.

Non-goals: any breaking change to `rind` 1.0 (`sh/semver.sh` must report zero breaks), adding raw `Digest::<H>::from_bytes` on `rind::digest::Digest`, exposing unauthenticated streaming AEAD decryption, exposing external-`mu` ML-DSA, or adding C/FFI code to `rind`.

## Plan

1. **RSA & ECDSA digest/prehashed APIs (`rind/src/high/{rsa.rs, signature/rsa.rs, signature/ecdsa.rs, lib.rs}`):**
   - Factor internal `SigningKey::{sign_pkcs1_digest, sign_pss_digest}` and `VerifyingKey::{verify_pkcs1_digest, verify_pss_digest}` in `rind/src/high/rsa.rs` so one-shot `sign`/`verify` simply hash and delegate to the digest helpers with zero duplicated padding logic.
   - Expose typed `rsa::KeyPair::sign_digest` / `rsa::PublicKey::verify_digest` over `digest::Digest<H>` (preserving RSA's modulus-floor and `PssSaltLength` checks).
   - Implement raw-prehash ECDSA/RSA entrypoints according to the settled `Maintainer:` decision in `## Waiting` (keeping `digest::Digest<H>` free of raw `from_bytes` in every option).
2. **Key import/export & symmetric helpers (`rind/src/high/{signature/ml_dsa.rs, signature/rsa.rs, oaep.rs, signature/ecdsa.rs}`, `rind/src/aead/{mod.rs, gcm.rs, quic.rs}`, `rind/src/high/hkdf.rs`):**
   - Expose `ml_dsa::KeyPair::<P>::from_bytes` and `to_bytes() -> SecretKeyBytes<P>` over `mid::mldsa::KeyPair::{from_secret_key, secret_key}`, implementing whole-value `Drop` zeroing + `ZeroizeOnDrop`.
   - Expose `rsa::KeyPair::{to_pkcs1, to_components}` (backed by `SigningKey::to_pkcs1_der` and `RsaPrivateKey::encode_components`, wiping all private components on drop + `ZeroizeOnDrop`) and `rsa::DecryptingKey::from_components` (enforcing the 2048-bit floor).
   - Add `ecdsa::KeyPair::<S>::from_scalar(&S::ScalarBytes) -> Result<Self, Error>` deriving the public key once.
   - Implement `Clone` (under `Entry::new_secret()`) on `aead::gcm::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, and `hkdf::Salt<H>`.
   - Add incremental AAD absorption before plaintext encryption on `aead::Sealer` (`mid/gcm_sealer.rs` and `mid/chacha20poly1305.rs`), keeping total AAD length checked against `2^61 - 1` for AES-GCM and wiping state on drop.
3. **Proofs, zeroing, and verification:**
   - Register every new drop-zeroed type (`ml_dsa::SecretKeyBytes<P>`, RSA PKCS#1/components export wrappers, any new `AadSealer` state) in `rind/src/zeroize_on_drop.rs`, `rind-tests/tests/zeroing.rs`, and `admin/drop-manifest --fix` + `admin/drop-listings`.
   - Add unit, Wycheproof, and differential tests against `aws-lc-rs` / independent Rust oracles covering every new method, including incremental AAD crossing 16-byte block boundaries and `ctgrind` harnesses marking secret keys/scalars/digests.
   - Re-extract affected modules with Aeneas and prove every new path in Lean across `x86_64`, `aarch64`, and `portable` (`just prove lean --changed`), verifying zero semver breaks (`sh/semver.sh`), `admin/ctgrind`, `admin/drop-listings`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, `admin/drop-listings`, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- Maintainer: How should `rind` expose caller-supplied raw-prehash signing and verifying for ECDSA and RSA (required by OpenSSL 3 `EVP_PKEY_sign`/`EVP_PKEY_verify`, `openssl speed ecdsa`, Python `cryptography`, and BoringSSL `ECDSA_sign`/`ECDSA_verify`/`ECDSA_*_p1363`/`RSA_sign`/`RSA_verify`/`RSA_*_pss_mgf1`)?
  - Add public `ecdsa::legacy::{sign_prehashed, verify_prehashed}` and `rsa::legacy::{sign_prehashed, verify_prehashed}` taking fixed-size `&H::Output` arrays (Recommended) - unblocks OpenSSL 3 and BoringSSL C callers plus Rust HSM/PKCS#11 callers while keeping `digest::Digest<H>` free of raw `from_bytes` and isolating the footgun under `::legacy`
  - Expose them only as `#[doc(hidden)]` workspace-internal helpers consumed by `rind-c` - keeps `rind`'s documented 1.x surface narrower, at the cost of coupling `rind-c` to private semver-exempt items and denying Rust callers the same prehashed escape hatch
  - Refuse caller-prehashed signing and verifying altogether (as deleted `rind-openssl` did) - keeps `rind` strictly message/rind-digest only, at the cost of breaking OpenSSL `EVP_PKEY_sign`/`verify` (`openssl speed ecdsa`, Python `cryptography`) and BoringSSL's primary `ECDSA_sign`/`RSA_sign` C APIs

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic whose 1.0 API audit scoped these additive helpers
- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - consumes the RSA/ECDSA/ML-DSA additive APIs
- [Fix RSA double-parse in rind-aws-lc-rs, verify non-AArch64 ctgrind targets, and minor post-PR polish](/quest/m0/rsa-encrypting-key-modulus-and-ctgrind-fixes.md) - already adds `rsa::EncryptingKey::{modulus_bits, modulus, exponent}`
