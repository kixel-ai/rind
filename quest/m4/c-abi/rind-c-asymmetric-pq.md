# [M] Add asymmetric, post-quantum, and HPKE APIs to rind-c

## Goal

Complete `rind-c`'s `extern "C"` surface and generated `rind-c/include/rind.h` by wrapping every asymmetric, post-quantum, and HPKE hot-path primitive from `rind` 1.x — panic-free, drop-zeroed, constant-time verified in the same PR, and ready to back both `rind-openssl-provider` and `rind-libcrypto`:

- **Key agreement (`X25519`, `ECDH` on P-256/P-384/P-521):**
  - `generate`, `from_scalar`, `from_pkcs8`, `from_sec1` (NIST curves), `to_scalar`, `to_pkcs8`, `public_key_export` (raw X9.62 uncompressed/compressed + SPKI), `public_key_parse` (raw + SPKI), `agree` (rejecting small-order X25519 and off-curve NIST points), plus `dhkem_derive_keypair` (via `hpke::PrivateKey::derive`).
- **ECDSA (P-256, P-384, P-521):**
  - `generate`, `from_scalar`, `from_scalar_and_public_key`, `from_pkcs8`, `from_sec1`, `to_scalar`, `to_pkcs8`, `to_sec1`, `public_key_parse` (raw X9.62 + SPKI), `public_key_export` (raw uncompressed/compressed + SPKI).
  - One-shot `sign` / `verify` (DER ASN.1 and P1363 fixed width, SHA-256/384/512), streaming digest sign/verify (via `rind_digest_ctx_t`), and caller-prehashed sign/verify per the settled `Maintainer:` decision in [rind-additive-api](/quest/m4/c-abi/rind-additive-api.md).
- **Ed25519:**
  - `generate`, `from_seed`, `from_seed_and_public_key`, `from_pkcs8`, `to_seed`, `to_pkcs8`, `to_pkcs8v1`, `public_key_parse` (raw 32 B + SPKI, refusing small-order points), `public_key_export`, `sign`, `verify`, plus stateless raw-seed/raw-pubkey fast paths matching BoringSSL `ED25519_sign`/`ED25519_verify`.
- **RSA (2048..8192-bit default + explicit legacy 1024-bit verify):**
  - Signing keys (`rind_rsa_key_t` / `rind_rsa_pub_t`): `generate` (2048/3072/4096/6144/8192), `from_pkcs8`, `from_pkcs1`, `from_components`, `to_pkcs8`, `to_pkcs1`, `to_components`, `public_key_from_{pkcs1,spki,components}`, `modulus`/`exponent`/`modulus_bits`/`modulus_len`, PKCS#1 v1.5 and PSS (fixed-hash, `Max`, `Custom(u16)`, and explicit legacy `ANY_SALT` / SHA-1 / 1024-bit verify) for one-shot messages, `rind_digest_ctx_t` streaming digests, and prehashed digests (per [rind-additive-api](/quest/m4/c-abi/rind-additive-api.md)).
  - RSA-OAEP (`rind_rsa_oaep_key_t` / `rind_rsa_oaep_pub_t`): SHA-256/384/512 (+ legacy SHA-1), `generate`, `from_{pkcs8,pkcs1,components}`, `public_key_from_{pkcs1,spki,components}`, `max_message_len`, `encrypt`, `decrypt` with explicit `label` parameter.
- **ML-KEM (512, 768, 1024) & X-Wing:**
  - `generate`, `from_seed` (64 B ML-KEM, 32 B X-Wing), `from_expanded` (ML-KEM FIPS 203 `dk`), `to_seed`, `to_expanded`, `public_key_parse` (with FIPS 203 modulus check), `public_key_export`, `encapsulate`, `decapsulate`.
- **ML-DSA (44, 65, 87):**
  - `generate`, `from_seed`, `from_expanded` (FIPS 204 raw `sk`), `from_pkcs8`, `to_seed`, `to_expanded`, `to_pkcs8`, `public_key_parse` (raw + SPKI), `public_key_export`, one-shot `sign`/`verify` with explicit `(context, context_len)` (rejecting `> 255` with `RIND_ERR_WRONG_LENGTH`), and `Arc`-backed `OwnedStream` streaming `rind_mldsa_signer_t` / `rind_mldsa_verifier_t` (`new`/`update`/`clone`/`finish`/`free`, safe even if `rind_mldsa_key_free` runs first, wiping the parent key when the last handle drops).
- **HPKE (RFC 9180 base + export-only, all 4 DHKEMs + 4 PQ KEMs):**
  - `rind_hpke_key_{generate,derive,from_bytes,to_bytes,public_key,free}`, `rind_hpke_pub_{parse,export,free}`, `rind_hpke_sender_{setup,seal,seal_detached,export,free}`, `rind_hpke_recipient_{setup,open,open_detached,export,free}`, `rind_hpke_exporter_{sender,recipient,export,free}`.
- **Same-PR constant-time & zeroing coverage (per `AGENTS.md`):**
  - Extend `rind-c/tests/ctgrind_c.c` to mark secret scalars, seeds, private DER/components, shared secrets, and OAEP/HPKE plaintexts with `VALGRIND_MAKE_MEM_UNDEFINED` across every Wave 2 secret-handling C entrypoint and run `admin/ctgrind` + `admin/ct-vartime` on `librind_c.so`.
  - Extend `rind-c/tests/zeroing.rs` to verify whole-block zeroing on every new `rind_*_free` handle, including both `signer_free`-then-`key_free` and `key_free`-then-`signer_free` orders for `Arc`-shared ML-DSA keys.

All C99/C++17 caller tests, Wycheproof/hostile-input checks, `admin/ctgrind`, `admin/ct-vartime`, zeroing tests, header/version-script updates, and `just ci` pass.

Non-goals: OpenSSL 3 `OSSL_DISPATCH` glue, BoringSSL symbol shims, or scheduled CI / `ct-binsec` / ASan / fuzz / `swole` wiring (owned by the three parallel Wave 3 quests).

## Plan

1. **Asymmetric, PQ, and HPKE FFI modules (`rind-c/src/{agreement.rs, ecdsa.rs, ed25519.rs, rsa.rs, kem.rs, mldsa.rs, hpke.rs}`):**
   - Route every pointer/length/overlap/buffer-size check through `rind-c/src/ffi.rs` with zero panics and explicit `RIND_ERR_BUFFER_TOO_SMALL` + required-length reporting on variable-length outputs (DER signatures, PKCS#8/PKCS#1/SEC1/SPKI encodings, RSA moduli/components).
   - Keep `rind-c`'s own native C API strictly separated by cryptographic role (`rind_ecdh_key_t` vs `rind_ecdsa_key_t`, `rind_rsa_key_t` vs `rind_rsa_oaep_key_t`), while providing clean `Arc`-backed immutable key handles and zero-extra-mul key-component accessors so `rind-openssl-provider` and `rind-libcrypto` can compose OpenSSL's unified `EC`/`RSA` `EVP_PKEY` handles on top without duplicating crypto.
   - Wrap `ml_dsa::{Signer, Verifier}` in `OwnedStream` (`Arc<KeyPair<P>>` / `Arc<PublicKey<P>>`) so `rind_mldsa_{key,pub}_free` while a streaming signer/verifier is live never causes use-after-free, wiping and freeing the key when the last handle drops.
   - Gate `ml_dsa` C symbols cleanly if `rind-c` forwards `rind`'s default-on `ml-dsa` feature (keeping `ml-dsa` on by default in `cdylib`/`staticlib` builds).
   - Wire `rind_aead_sealer_update_aad` and `rind_gcm_key_clone` from [rind-additive-api](/quest/m4/c-abi/rind-additive-api.md) into `rind-c/src/aead.rs` if not already present.
2. **Header, version scripts, C tests, and same-PR CT/zeroing checks:**
   - Regenerate `rind-c/include/rind.h` and update `rind.map` / Mach-O / PE export lists with all new `rind_*` symbols.
   - Add `rind-c/tests/c_asymmetric_pq.c` (compiled under C99 `-Wall -Wextra -Werror -Wpedantic` + C++17 header include check) covering every algorithm, key format round-trip, streaming ML-DSA + both `signer_free`/`key_free` drop orders, RSA/ECDSA streaming + prehashed sign/verify, HPKE base + export-only across DHKEM and PQ KEMs, and hostile-input error codes.
   - Extend `rind-c/tests/ctgrind_c.c` and `rind-c/tests/zeroing.rs` to cover every Wave 2 secret-handling handle and entrypoint, and verify `admin/ctgrind`, `admin/ct-vartime`, and `just ci`.

## Hosts

- linux - runs header generation, ELF version-script checks, C99/C++17 caller tests, `admin/ctgrind`, `admin/ct-vartime`, and `just ci`

## Required

- [Build rind-c core crate, header generation, and symmetric/hash/KDF C ABI](/quest/m4/c-abi/rind-c-symmetric-and-core.md) - provides the `rind-c` crate, `ffi.rs`, `OwnedStream`, `rind.h` generator, `ctgrind_c.c`, and version scripts
- [Add additive rind 1.x API helpers needed for zero-overhead C-ABI wrapping](/quest/m4/c-abi/rind-additive-api.md) - provides RSA/ECDSA digest & prehashed APIs, ML-DSA raw expanded bytes, RSA PKCS#1/component export, ECDSA `from_scalar`, and `Sealer` incremental AAD

## Related

- [Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks](/quest/m4/c-abi/rind-c-ci-verification-and-bench.md) - Wave 3 CI wiring, `ct-binsec`, ASan/UBSan, ELF gates, and benchmarking of the complete `rind-c` surface
- [Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c](/quest/m4/c-abi/openssl-3-provider.md) - Wave 3 OpenSSL 3 provider built on `rind-c`
- [Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c](/quest/m4/c-abi/boringssl-libcrypto-dropin.md) - Wave 3 BoringSSL drop-in built on `rind-c`
