# [M] Complete OpenSSL 3 direct C EVP benches, fix HKDF pre-binding, and disclose C baselines

## Goal

Eliminate the remaining `rust-openssl` safe-wrapper and OpenSSL 1.1 legacy-conversion overhead in `rind-bench`'s OpenSSL rows so OpenSSL is measured cleanly through OpenSSL 3's direct C EVP public API (`openssl-sys`), fix `ossl_evp::Hkdf` so per-call inputs (`info`, plus `salt`/`key` in `extract_expand`) are passed on every timed iteration, and update `admin/bench-report`, `docs/benchmarks.md`, and `README.md` to disclose C-direct (`OpenSSL`, `BoringSSL`) versus Rust-crate (`aws-lc-rs`, `ring`, etc.) baselines accurately.

Non-goals: adding separate `rust-openssl` or `boring` safe-Rust-crate columns, building a native C benchmark harness outside `swole`, changing OpenSSL 3's fetched-handle or reusable-context pattern in `Digest`/`Hmac`/`DigestSigner`/`DigestVerifier`, or adding OpenSSL HPKE rows.

## Plan

Decided 2026-12-19 (maintainer, `/quest-plan`):
- ✅ Keep `OpenSSL` and `BoringSSL` as direct C public API baselines via `openssl-sys` and `boring-sys` (removing remaining `rust-openssl` wrapper overhead), link `OpenSSL` to `https://github.com/openssl/openssl` instead of `rust-openssl`, and explicitly disclose C-direct versus Rust-crate baselines in `docs/benchmarks.md` and `README.md` (rejected: adding separate `rust-openssl`/`boring` safe-crate columns; renaming columns to `OpenSSL (C)` / `BoringSSL (C)`; building a native C harness loop outside `swole`).
- ✅ Keep OpenSSL 3 fetched algorithm handles (`EVP_MD`/`EVP_MAC`/`EVP_KDF`/`EVP_CIPHER`) and reusable contexts in setup, fix all remaining wrapper/legacy handicaps, and pass `info` (plus `salt`/`key` in `extract_expand`) per call in `ossl_evp::Hkdf` (rejected: allocating/freeing `EVP_MD_CTX`/`EVP_MAC_CTX` per one-shot hash/HMAC call). Culprit for `ossl_evp::Hkdf` pre-binding and per-call `EVP_MD_CTX_size`: [kixel-ai/rind#2029](https://github.com/kixel-ai/rind/pull/2029).

Implementation steps:
- **Fix `ossl_evp::Hkdf` unfair pre-binding (`rind-bench/benches/ossl_evp/mod.rs`, `rind-bench/benches/hkdf.rs`):**
  - In `ossl_evp::Hkdf::new`, configure only the fixed parameters (`digest` and `mode`, plus `key` = PRK for `expand` mode) once in setup.
  - In `Hkdf::derive_expand` (for `expand`), pass `info` via stack `OSSL_PARAM`s to `EVP_KDF_derive(self.ctx, out, N, params)` on every timed call.
  - In `Hkdf::derive_extract_expand` (for `extract_expand`), pass `salt`, `key`, and `info` via stack `OSSL_PARAM`s to `EVP_KDF_derive(self.ctx, out, N, params)` on every timed call. Verify outputs against `rind::hkdf` in setup.
- **Remove `rust-openssl` safe-wrapper overhead in `rind-bench/benches/ossl_aead/mod.rs`:**
  - Replace `openssl::cipher_ctx::CipherCtx` safe methods (which execute 4+ redundant `EVP_CIPHER_CTX_get0_cipher` / `iv_length` / `flags` / `block_size` C getter calls per AEAD call) with direct `openssl-sys` OpenSSL 3 EVP calls: fetch `EVP_CIPHER` (`EVP_CIPHER_fetch` for `"AES-128-GCM"`, `"AES-256-GCM"`, `"ChaCha20-Poly1305"`), initialize one `EVP_CIPHER_CTX` per key and direction in setup, and call `EVP_EncryptInit_ex2`/`EVP_DecryptInit_ex2` (nonce only), `EVP_EncryptUpdate`/`EVP_DecryptUpdate` (AAD and in-place payload), `EVP_EncryptFinal_ex`/`EVP_DecryptFinal_ex`, and `EVP_CIPHER_CTX_ctrl` (`EVP_CTRL_AEAD_GET_TAG` / `EVP_CTRL_AEAD_SET_TAG`) directly.
  - Verify ciphertext, tag, and round-trip opening against `rind::aead` in setup.
- **Eliminate remaining OpenSSL 3 legacy-bridge and per-call lookup handicaps:**
  - `ossl_evp::Digest::hash` (`ossl_evp/mod.rs:146`): move the `assert_eq!(EVP_MD_CTX_size(self.ctx) as usize, N)` check out of the timed `hash()` loop into `Digest::new` / setup.
  - `ossl_evp::DigestSigner` (`ossl_evp/mod.rs:505-538`): verify whether OpenSSL 3 preserves `pad-mode = "pss"` and `saltlen = "digest"` across `EVP_DigestSignInit_ex(ctx, NULL, NULL, NULL, NULL, NULL, NULL)` reinits; if so, drop the per-call `OSSL_PARAM` string rebuilds in `sign_into` and verify two consecutive RSA-PSS signatures against `rind::rsa::PublicKey`.
  - `rsa_pub.rs` & `rsa_priv.rs`: replace deprecated OpenSSL 1.1 `Rsa::public_key_from_der_pkcs1` + `PKey::from_rsa` and `Rsa::private_key_from_der` + `PKey::from_rsa` (which trigger legacy-to-provider export on every `rsa_pub` verify) with OpenSSL 3's provider-native `OSSL_DECODER_CTX_new_for_pkey` (`DER` / `PublicKey` or `PrivateKey` / `"RSA"`).
  - `ossl_ec/mod.rs` (`load_pkcs8`, `load_sec1`): replace the legacy `PKey::ec_key()` downgrade and `EcKey::private_key_from_der` with provider-native `OSSL_DECODER_CTX_new_for_pkey` + `EVP_PKEY_CTX_new_from_pkey` / `EVP_PKEY_pairwise_check` (verifying that OpenSSL 3 checks scalar range and `d * G == pub` without running an extra `n * Q` cofactor check; if `EVP_PKEY_pairwise_check` is strictly equivalent or faster, use it and document why).
  - `mlkem.rs` & `mldsa.rs`: replace per-call provider string lookups (`PKey::public_key_from_raw_bytes_ex` in `mlkem768_encaps`, `mlkem768_combined`, and `mldsa*_load_verify`) with reusable `EVP_PKEY_fromdata` contexts (mirroring `ossl_evp::EcPublicParser`).
  - `x25519.rs`, `x448.rs`, & `ossl_ec/mod.rs` (ECDH): replace the remaining timed `rust-openssl` `PKey::public_key_from_raw_bytes` + `Deriver::new` / `set_peer` / `derive` wrappers (`x25519.rs:74-87`, `x448.rs:70-82`, `ossl_ec/mod.rs:66-71`) with direct `openssl-sys` `EVP_PKEY_fromdata` (reusable peer-parser context) and `EVP_PKEY_CTX_new_from_pkey` + `EVP_PKEY_derive_init` + `EVP_PKEY_derive_set_peer` + `EVP_PKEY_derive`.
  - `argon2.rs`: replace timed `openssl::kdf::argon2id` (`argon2.rs:31-44`, which fetches `EVP_KDF("ARGON2ID")` and allocates `EVP_KDF_CTX` per call) with a setup-fetched `EVP_KDF("ARGON2ID")` + reusable `EVP_KDF_CTX` via `ossl_evp`, passing password, salt, and cost parameters to `EVP_KDF_derive` on each call.
  - `ed25519.rs` & `ed448.rs` (`ed25519_keygen`, `ed448_keygen`): replace timed `key.private_key_to_pkcs8()` (`rust-openssl` `BIO_s_mem` + `Vec<u8>` wrapper) with direct OpenSSL 3 `OSSL_ENCODER_CTX_new_for_pkey` (`DER` / `PrivateKeyInfo`) writing into a stack buffer (matching BoringSSL's `CBB_init_fixed` stack serialization).
- **Disclose C-direct vs Rust-crate baselines (`admin/bench-report`, `admin/bench-report-test`, `docs/benchmarks.md`, `README.md`):**
  - In `admin/bench-report`'s `COMPARED`, link `OpenSSL` to `https://github.com/openssl/openssl` instead of `https://github.com/sfackler/rust-openssl`, and update `OpenSSL`'s `UNTIMED` HPKE note so it no longer blames "the openssl crate" (instead noting HPKE is unbenchmarked for OpenSSL).
  - Update the generated intro and methodology prose in `admin/bench-report` (for `docs/benchmarks.md` and `README.md`) to state explicitly that `OpenSSL` (`openssl-sys`) and `BoringSSL` (`boring-sys`) primitive rows call their C public APIs directly (while `rustls` handshake rows benchmark the `rustls-openssl` Rust provider), whereas `aws-lc-rs`, `ring`, `RustCrypto`, `graviola`, and `libcrux` are timed through their public Rust APIs.
  - Add/update unit tests in `admin/bench-report-test` covering the updated OpenSSL link and C-direct disclosure, and run `admin/bench-report render` to update `docs/benchmarks.md`, `README.md`, `benchmarks/report.json`, and SVGs.
- **Verification:**
  - Run `cargo bench -p rind-bench --features __bench_openssl --bench aes_gcm --bench chacha20poly1305 --bench sha2 --bench sha3 --bench hmac --bench hkdf --bench argon2 --bench x25519 --bench x448 --bench ed25519 --bench ed448 --bench p256 --bench p384 --bench p521 --bench rsa_pub --bench rsa_priv --bench mlkem --bench mldsa` to verify all OpenSSL rows compile and pass correctness assertions.
  - Run paired `nix run .#swole -- bench main -- -p rind-bench --features __bench_openssl --bench aes_gcm --bench hkdf --bench x25519 --bench rsa_pub --bench mlkem` to verify the expected OpenSSL speedups (AEAD, X25519, RSA verify, ML-KEM) and honest HKDF cost.
  - Run `admin/bench-report-test`, `admin/bench-report render --check`, and `just ci`.

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - captures updated OpenSSL C EVP numbers across all hosts
