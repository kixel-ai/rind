# [M] Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c

## Goal

Ship `rind-libcrypto` (`staticlib` + `cdylib`, `publish = false`), a thin BoringSSL-ABI-compatible `libcrypto` hot-path drop-in sitting strictly on `rind-c` so C/C++ crypto and QUIC/TLS stacks targeting BoringSSL's crypto headers can link against `rind`'s formally verified implementations:

- **Scoped BoringSSL hot-path symbol surface (100% backed by `rind-c`):**
  - **AEAD & ciphers / QUIC HP:** `EVP_AEAD_CTX_{init,cleanup,seal,open,seal_scatter,open_gather}` (`EVP_aead_aes_{128,192,256}_gcm`, `EVP_aead_chacha20_poly1305`), `EVP_CIPHER_CTX` (`EVP_aes_{128,192,256}_{ctr,cbc,ecb}` encrypt), `CRYPTO_chacha_20`, `AES_wrap_key`/`AES_unwrap_key`/`AES_wrap_key_padded`/`AES_unwrap_key_padded`.
  - **Digests, MAC, KDF:** `SHA{1,256,384,512}*` / `EVP_MD_CTX_{init,cleanup,copy_ex}` / `EVP_Digest{Init_ex,Update,Final_ex}` (`EVP_sha{1,256,384,512}`, `EVP_sha512_256`, `EVP_sha3_{256,384,512}`), `HMAC` / `HMAC_CTX_*`, `HKDF`, `HKDF_extract`, `HKDF_expand`, `PKCS5_PBKDF2_HMAC`.
  - **Classical asymmetric:** `X25519`, `X25519_keypair`, `X25519_public_from_private`, `ED25519_{keypair,keypair_from_seed,sign,verify}`, `EC_KEY` / `ECDH_compute_key` / `ECDSA_{sign,verify,sign_p1363,verify_p1363}` (P-256/P-384/P-521), `RSA_{generate_key_ex,sign,verify,sign_pss_mgf1,verify_pss_mgf1,private_key_from_bytes,public_key_from_bytes,marshal_private_key,marshal_public_key,size}` and RSA-OAEP via `EVP_PKEY_encrypt`/`decrypt`.
  - **Post-quantum & HPKE:** `MLKEM{768,1024}_{generate_key,private_key_from_seed,parse_private_key,marshal_private_key,parse_public_key,marshal_public_key,encap,decap}`, `MLDSA{44,65,87}_{generate_key,private_key_from_seed,parse_private_key,marshal_private_key,parse_public_key,marshal_public_key,sign,verify,sign_message_init,sign_message_update,sign_message_finish,verify_message_init,verify_message_update,verify_message_finish}`, and `EVP_HPKE_{KEY,CTX}_*` (base mode across all `rind`-supported KEMs/KDFs/AEADs).
  - **Utilities:** `RAND_bytes`, `CRYPTO_memcmp`, `EVP_has_aes_hardware`.
- **Exact ABI compatibility & symbol hygiene:**
  - Inline stack structs (`EVP_AEAD_CTX`, `EVP_MD_CTX`, `HMAC_CTX`, `EVP_CIPHER_CTX`, `EVP_HPKE_CTX`, `MLKEM*_private_key`, `MLDSA*_private_key`) fit within BoringSSL's exact struct size and alignment, checked mechanically at build/test time via C `_Static_assert` against `boring-sys`'s pinned BoringSSL headers — preserving zero-`malloc` hot paths and drop-zeroing on `*_cleanup`/`*_free`.
  - Linker version script exporting **only** the declared BoringSSL symbol allowlist (plus an optional prefixing config `RIND_LIBCRYPTO_PREFIX` for binaries that co-link another `libcrypto`).
  - Explicit `rind-libcrypto/README.md` documenting unsupported BoringSSL non-crypto/legacy APIs (`X509`, `BIO`, `SSL`, `ASN1`/`PEM`, arbitrary `BIGNUM`, `RSA_PKCS1_PADDING`, weak curves) per `.claude/rules/adapters.md`.
- **Differential verification, CT/sanitizers, and benchmarks:**
  - Single C differential test suite compiled against pinned BoringSSL headers and run against both real BoringSSL (`boring-sys`'s revision) and `librind_libcrypto`, checking outputs, return values (`1`/`0`), edge lengths, and error paths.
  - C-caller `ctgrind` and ASan/UBSan tests on `librind_libcrypto`, plus `swole` benchmarks comparing `rind-libcrypto` head-to-head against native BoringSSL (`rind-bench-boring`).

Non-goals: reimplementing BoringSSL's `libssl`, `X509`, `BIO`, `PEM`, `CMS`, or arbitrary-precision `BIGNUM` APIs, supporting caller-nonce `EVP_aead_xchacha20_poly1305` or `RSA_PKCS1_PADDING`, or duplicating crypto outside `rind-c`.

## Plan

1. **Crate scaffold & BoringSSL ABI verification (`rind-libcrypto/`):**
   - Create `rind-libcrypto` (`crate-type = ["staticlib", "cdylib"]`, `publish = false`, depending on `rind-c` as an `rlib`, inheriting `rind-c`'s strict panic-free lints).
   - Add a C ABI layout test (`tests/abi_layout.c`) compiling against `boring-sys`'s pinned BoringSSL headers with `_Static_assert` checking struct sizes/alignments and function prototypes for every exported BoringSSL symbol so header drift fails loudly.
   - Add linker version script (`libcrypto.map`) + optional symbol prefixing (`RIND_LIBCRYPTO_PREFIX`) and `nm -D` exact-allowlist check.
2. **Symmetric, hash, MAC, and KDF shims (`src/{aead.rs, cipher.rs, digest.rs, hmac.rs, hkdf.rs, pbkdf2.rs, util.rs}`):**
   - Implement `EVP_AEAD_CTX` (mapping `seal_scatter` with non-empty `extra_in` onto `rind_aead_sealer` and `open_gather` onto `rind_aead_open_detached`), `EVP_CIPHER_CTX`, `CRYPTO_chacha_20`, `EVP_MD_CTX`/`SHA*`, `HMAC_CTX`, `HKDF*`, `PKCS5_PBKDF2_HMAC`, `RAND_bytes`, `CRYPTO_memcmp`, and `EVP_has_aes_hardware` over `rind-c`'s stack-storage and one-shot functions (zero hidden `malloc` on hot paths!).
3. **Asymmetric, PQ, and HPKE shims (`src/{x25519.rs, ed25519.rs, ec.rs, rsa.rs, mlkem.rs, mldsa.rs, hpke.rs}`):**
   - Map `X25519*`, `ED25519_*`, `EC_KEY` / `ECDH_compute_key` / `ECDSA_*`, `RSA_*` / OAEP, `MLKEM*`, `MLDSA*`, and `EVP_HPKE_*` onto `rind-c`.
   - Ensure BoringSSL `1` (success) / `0` (error) return conventions, output-length pointer semantics, and zero-on-`cleanup`/`free` guarantees match BoringSSL and `rind`'s zeroing contract.
4. **Differential tests, CT/sanitizers, and `swole` benchmarks:**
   - Run the shared C differential test suite against both real BoringSSL and `librind_libcrypto` (covering valid vectors, Wycheproof edge cases, hostile inputs, and documented refusals).
   - Run C-caller `ctgrind`, ASan/UBSan (`detect_leaks=1`), `nm -D` symbol-allowlist checks, and paired `swole` benchmarks in `rind-bench-boring` comparing `rind-libcrypto` vs native BoringSSL; record deltas in the PR body.

## Hosts

- linux - runs pinned BoringSSL ABI checks, differential tests, `ctgrind`, ASan/UBSan, ELF symbol audits, and `swole` benchmarks

## Required

- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - provides the complete `rind-c` core ABI backing every BoringSSL shim symbol

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic defining the drop-in layering and boundaries
- [Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c](/quest/m4/c-abi/openssl-3-provider.md) - parallel Wave 3 OpenSSL 3 provider
- [Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks](/quest/m4/c-abi/rind-c-ci-verification-and-bench.md) - parallel Wave 3 `rind-c` verification and benchmarks
