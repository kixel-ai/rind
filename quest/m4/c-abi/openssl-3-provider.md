# [M] Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c

## Goal

Ship `rind-openssl-provider` (`cdylib`, `publish = false`), a thin OpenSSL 3.5+ `OSSL_PROVIDER` shared library sitting strictly on `rind-c` (with zero duplicated crypto and exporting **only** `OSSL_provider_init`), accelerating OpenSSL 3.5+ applications (Node.js, Python `cryptography`, Ruby, nginx, curl) via `OPENSSL_CONF` across all mainline TLS 1.3, QUIC, and post-quantum primitives:

- **Registered `OSSL_DISPATCH` tables over `rind-c`:**
  - `OSSL_OP_DIGEST`: `SHA2-256`, `SHA2-384`, `SHA2-512`, `SHA2-512/256`, `SHA3-256`, `SHA3-384`, `SHA3-512` (and optional `SHA1`/`MD5` matching default where requested).
  - `OSSL_OP_MAC`: `HMAC` (SHA-1/256/384/512).
  - `OSSL_OP_KDF`: `HKDF` (extract+expand, extract-only, expand-only) and `PBKDF2`.
  - `OSSL_OP_CIPHER`: `AES-{128,192,256}-{CTR,CBC}`, `ChaCha20`, plus `AES-{128,192,256}-GCM` and `ChaCha20-Poly1305` per the settled `Maintainer:` AEAD decryption policy below.
  - `OSSL_OP_KEYMGMT` + `OSSL_OP_KEYEXCH` + `OSSL_OP_SIGNATURE` + `OSSL_OP_KEM` + `OSSL_OP_ASYM_CIPHER`: `X25519`, `Ed25519`, `EC` (`P-256`, `P-384`, `P-521` — both ECDH and ECDSA including streaming `EVP_DigestSign`/`Verify` and prehashed `EVP_PKEY_sign`/`Verify`), `RSA` (PKCS#1 v1.5, PSS, streaming + prehashed sign/verify, OAEP encrypt/decrypt, `OSSL_PARAM` key export/import), `ML-KEM-{512,768,1024}` (plus `DHKEM` `OSSL_OP_KEM` for `OSSL_HPKE`), and `ML-DSA-{44,65,87}` (pure, streaming + one-shot, both `seed` and raw `priv` import/export).
- **Clean interop & explicit refusals:**
  - `rind-openssl-provider/openssl.cnf` activates `default` beside `rind` (`?provider=rind` preference) so OpenSSL's default encoders/decoders (PEM/DER/PKCS#12) and unsupported algorithms (`X448`, `Ed448`, `secp256k1`, `Ed25519ph`, `RSA_PKCS1_PADDING`) stay with `default`, while registered algorithms fail loudly with explicit `rind` reason codes rather than silently falling back on malformed/rejected keys.
- **Verification & benchmarks:**
  - Linker version script exporting **only** `OSSL_provider_init` (verified by `nm -D`).
  - OpenSSL 3.5+ `evp_test` differential harness covering all registered families + end-to-end TLS 1.3 `openssl s_server` / `s_client` smoke tests (including `X25519MLKEM768`, `ML-DSA`, `RSA-PSS`, `ECDSA`, `Ed25519`).
  - C-caller `ctgrind` and ASan/UBSan tests exercising `librind_openssl.so` loaded via `OSSL_PROVIDER_load`.
  - `swole` benchmarks comparing `OpenSSL 3.5+` with `provider=rind` head-to-head against `OpenSSL 3.5+`'s `default` provider.

Non-goals: reviving the old 17k-LOC standalone `rind-openssl` crate ([#1821](https://github.com/kixel-ai/rind/pull/1821)) that bypassed a shared C ABI, implementing PEM/DER/PKCS#12 encoders inside `rind`, supporting OpenSSL < 3.5, or releasing unauthenticated plaintext during AEAD decryption.

## Plan

1. **Crate scaffold & OpenSSL 3.5+ dispatch glue (`rind-openssl-provider/`):**
   - Create `rind-openssl-provider` (`crate-type = ["cdylib"]`, `publish = false`, depending on `rind-c` as an `rlib`, inheriting `rind-c`'s strict panic-free lints).
   - Add linker version script exporting strictly `OSSL_provider_init` (hiding all `rind_*` and Rust internal symbols to prevent DSO symbol collisions).
   - Implement minimal audited `OSSL_DISPATCH` / `OSSL_PARAM` marshaling and error-reporting helpers (every `extern "C"` callback panic-free; wipes temporary `OSSL_PARAM` private-key export buffers before returning).
2. **Symmetric, hash, MAC, and KDF provider tables (`src/{digest.rs, mac.rs, kdf.rs, cipher.rs}`):**
   - Map `OSSL_OP_DIGEST`, `OSSL_OP_MAC` (`HMAC`), `OSSL_OP_KDF` (`HKDF`, `PBKDF2`), and `OSSL_OP_CIPHER` onto `rind-c` handles/stack-storage contexts.
   - Implement the AEAD cipher table according to the settled `Maintainer:` decision in `## Waiting` (preserving `rind`'s zero-unauthenticated-plaintext guarantee).
3. **Asymmetric, PQ, and DHKEM provider tables (`src/{keymgmt.rs, keyexch.rs, signature.rs, kem.rs, asym_cipher.rs}`):**
   - Map `X25519`, `Ed25519`, `EC` (`P-256`/`P-384`/`P-521`), `RSA`, `ML-KEM-{512,768,1024}` + `DHKEM`, and `ML-DSA-{44,65,87}` directly onto `rind-c` handles.
   - Support `OSSL_PARAM` import/export (`seed` + `priv` + `pub` for ML-KEM/ML-DSA, `n/e/d/p/q/dp/dq/qi` for RSA, `group/pub/priv` for EC, `dhkem-ikm` for X25519/EC) so OpenSSL's `default` encoders/decoders and TLS 1.3 hybrid groups (`X25519MLKEM768`) interoperate seamlessly.
   - Document every intentionally refused OpenSSL option in `rind-openssl-provider/README.md` (mirroring `.claude/rules/adapters.md`).
4. **Testing, CT/sanitizers, and `swole` benchmarks:**
   - Wire OpenSSL 3.5+ `evp_test` (using `pkgs.openssl` in `flake.nix`) and TLS 1.3 `s_server`/`s_client` smoke tests, plus `nm -D` single-symbol verification (`OSSL_provider_init` only).
   - Add `ctgrind` and ASan/UBSan tests loading `librind_openssl.so` through `OSSL_PROVIDER_load` (keeping libcrypto suppressions scoped strictly to OpenSSL harness tests, not `rind` core).
   - Run paired `swole` benchmarks comparing `provider=rind` vs `provider=default` across OpenSSL 3.5+ EVP operations and record deltas in the PR body.

## Hosts

- linux - runs OpenSSL 3.5+ `evp_test`, TLS 1.3 smoke tests, `ctgrind`, ASan/UBSan, ELF symbol audit, and `swole` benchmarks

## Waiting

- Maintainer: How should `rind-openssl-provider` handle OpenSSL 3 `OSSL_OP_CIPHER` AEAD decryption (`AES-*-GCM`, `ChaCha20-Poly1305`) when non-TLS callers invoke `EVP_DecryptUpdate` before setting the tag (`EVP_CTRL_AEAD_SET_TAG`) and pass only a 16-byte buffer to `EVP_DecryptFinal_ex` (which forces `EVP_DecryptUpdate` to emit unverified plaintext, violating `rind::aead`'s invariant)?
  - Register AEAD ciphers for single-shot authenticated decrypt (`OSSL_CIPHER_PARAM_AEAD_TLS1_AAD` and tag-set-before-single-`Update`) and fail chunked or post-`Update`-tag AEAD decrypt loudly with an unsupported error (Recommended) - accelerates OpenSSL TLS 1.2/1.3 records and single-shot EVP callers while strictly upholding `rind`'s zero-unauthenticated-plaintext invariant
  - Keep `AES-*-GCM` and `ChaCha20-Poly1305` opt-in behind a provider config switch (`aead = 1`) and leave them to OpenSSL's `default` provider otherwise - avoids breaking legacy C apps that stream GCM decrypt before `SET_TAG`, at the cost of leaving OpenSSL TLS record encryption unaccelerated by default

## Required

- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - provides the complete `rind-c` core ABI backing every provider operation

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic defining the provider layering
- [Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c](/quest/m4/c-abi/boringssl-libcrypto-dropin.md) - parallel Wave 3 BoringSSL drop-in
- [Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks](/quest/m4/c-abi/rind-c-ci-verification-and-bench.md) - parallel Wave 3 `rind-c` verification and benchmarks
