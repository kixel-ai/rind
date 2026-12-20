# [M] Move BoringSSL AES benches off raw AES_* and deprecated EVP_DigestInit, and wipe secret keys

## Goal

Keep `rind-bench-boring` strictly on BoringSSL's non-deprecated, user-intended public C APIs by replacing deprecated `EVP_DigestInit` and raw `AES_*` cipher calls (`AES_ctr128_encrypt`, `AES_set_decrypt_key`, `AES_encrypt`) with `EVP_DigestInit_ex` and `EVP_aes_*` (`EVP_CIPHER_CTX`), and add `OPENSSL_cleanse` on `Drop` for stack-allocated BoringSSL secret keys so keygen, key-expansion, and key-wrap rows time secret zeroization just like `rind`, `aws-lc-rs`, and `ring`.

Non-goals: switching `rind-bench-boring` to the `boring` Rust crate, moving BoringSSL's documented public non-EVP C APIs (`EVP_AEAD_CTX_*`, `X25519*`/`ED25519_*`, `MLKEM*`/`MLDSA*`, `CRYPTO_chacha_20`, `ECDSA_*`, `RSA_*`, `EVP_HPKE_*`, `HKDF*`, `HMAC*`, `AES_wrap_key*`) onto `EVP_PKEY`, replacing BoringSSL's one-shot `EVP_Digest` in `support/hash.rs` (BoringSSL's `EVP_MD_CTX` embeds `md_data[240]` inline in stack-allocated `ScopedEVP_MD_CTX`, with zero heap allocation unlike `aws-lc`), or adding a separate `boring` safe-crate column.

## Plan

Decided 2026-12-19 (maintainer, `/quest-plan`):
- ✅ Replace deprecated `EVP_DigestInit`, move AES-CTR, AES-CBC key expansion, and AES QUIC header protection off raw `AES_*` onto `EVP_aes_*`, and add `OPENSSL_cleanse` on `Drop` for stack secret keys, while keeping BoringSSL's documented public C APIs (`EVP_AEAD_CTX_*`, `X25519*`/`ED25519_*`, `MLKEM*`/`MLDSA*`, `CRYPTO_chacha_20`, `ECDSA_*`, `RSA_*`, `AES_wrap_key*`) (rejected: forcing `EVP_PKEY` everywhere BoringSSL supports it; leaving raw `AES_*` in `cipher.rs`). Culprit: [kixel-ai/rind#2048](https://github.com/kixel-ai/rind/pull/2048).

Implementation steps:
- **Replace deprecated `EVP_DigestInit` (`rind-bench-boring/benches/sha2.rs`):**
  - BoringSSL's `include/openssl/digest.h:264-278` places `EVP_DigestInit` under `// Deprecated functions.`. In `sha256_updates`, replace `b::EVP_DigestInit` with `b::EVP_MD_CTX_init` + `b::EVP_DigestInit_ex(ctx.as_mut_ptr(), b::EVP_sha256(), null_mut())` and ensure `b::EVP_MD_CTX_cleanup` runs in `Drop` (including if an assertion unwinds).
- **Move AES-CTR, AES-CBC key expansion, and AES QUIC header protection onto `EVP_aes_*` (`rind-bench-boring/benches/cipher.rs`):**
  - `aes{128,192,256}_ctr`: replace `support/aes.rs`'s raw `AES_set_encrypt_key` + `AES_ctr128_encrypt` with a pre-keyed `EVP_CIPHER_CTX` using `b::EVP_aes_{128,192,256}_ctr()` (all three are exported in BoringSSL `cipher.h`), resetting only the IV per call via `b::EVP_EncryptInit_ex(ctx, null(), null_mut(), null(), iv.as_ptr())` + `b::EVP_EncryptUpdate`, mirroring how `cipher.rs` already benchmarks AES-CBC.
  - `aes{128,192,256}_cbc_key::decrypt`: replace raw `AES_set_decrypt_key` (which bypassed `EVP_CIPHER_CTX` and skipped zeroization) with `EVP_CIPHER_CTX_init` + `b::EVP_DecryptInit_ex(..., b::EVP_aes_{128,192,256}_cbc(), null_mut(), black_box(&KEY).as_ptr(), null())` + `b::EVP_CIPHER_CTX_cleanup` (which cleanses key state on drop).
  - `quic_header_protection::{aes128,aes256}`: replace raw `AES_set_encrypt_key` + `AES_encrypt` with a pre-keyed `EVP_CIPHER_CTX` using `b::EVP_aes_{128,256}_ecb()` with `b::EVP_CIPHER_CTX_set_padding(ctx, 0)`, encrypting the 16-byte sample via `b::EVP_EncryptUpdate`. Keep `quic_header_protection::chacha20` and `chacha20` on `b::CRYPTO_chacha_20` (BoringSSL's only public ChaCha20 API).
- **Wipe stack secret keys on `Drop` with `b::OPENSSL_cleanse`:**
  - `rind-bench-boring/benches/support/aes.rs` (used by `key_wrap.rs`, where BoringSSL has no EVP AES-KW API): wrap `b::AES_KEY` in a newtype whose `Drop` calls `b::OPENSSL_cleanse(&raw mut self.0 as *mut _, size_of::<b::AES_KEY>())`, and `black_box` the KEK in `key_wrap.rs`.
  - `rind-bench-boring/benches/x25519.rs`: wrap generated private keys in a `Drop` guard calling `b::OPENSSL_cleanse` so `x25519_keygen::boringssl` and `x25519_ecdh::boringssl` time private-key zeroization just like `rind`, `aws-lc-rs`, `ring`, and `openssl`.
  - `rind-bench-boring/benches/mlkem.rs`: wrap `b::MLKEM768_private_key`, `b::MLKEM1024_private_key`, and the 64-byte seed in `Drop` guards calling `b::OPENSSL_cleanse` in `mlkem*_keygen::boringssl` (and in `mlkem768_combined`).
  - `rind-bench-boring/benches/mldsa.rs`: wrap `b::MLDSA44_private_key`, `b::MLDSA65_private_key`, and `b::MLDSA87_private_key` in `Drop` guards calling `b::OPENSSL_cleanse` in `mldsa*_keygen::boringssl`.
- **Input `black_box` hygiene (`rind-bench-boring/benches/support/standard.rs`, `xchacha20poly1305.rs`):**
  - Pass `black_box(&NONCE)` and `black_box(&KEY)` consistently with `rind-bench` so LLVM cannot assume constant inputs.
- **Verification:**
  - Run `cargo bench -p rind-bench-boring --bench sha2 --bench cipher --bench key_wrap --bench x25519 --bench mlkem --bench mldsa --bench aes_gcm --bench chacha20poly1305 --bench xchacha20poly1305` to verify every modified BoringSSL row compiles and passes its cross-check assertions against `rind`.
  - Run paired `nix run .#swole -- bench main -- -p rind-bench-boring --bench cipher --bench x25519 --bench mlkem --bench mldsa` to observe and verify the impact of EVP AES and key cleansing.
  - Run `just ci`.

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - measures updated BoringSSL rows across all hosts
