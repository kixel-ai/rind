# [M] Reuse fetched OpenSSL 3 handles and contexts across rind-bench

## Goal

Every OpenSSL benchmark in `rind-bench` reuses fetched OpenSSL 3 algorithm handles (`EVP_MAC`, `EVP_KDF`, `EVP_MD`, `EVP_PKEY`) and reusable contexts where OpenSSL 3 supports reuse, avoiding per-iteration provider lookups and heap allocations so OpenSSL timings reflect OpenSSL's cryptographic code rather than OpenSSL 3 object construction overhead.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ audit and fix every OpenSSL benchmark in `rind-bench` to reuse fetched `EVP_MAC`/`EVP_KDF`/`EVP_MD`/`EVP_PKEY` handles and contexts where OpenSSL 3 allows (rejected: fixing only the `hmac.rs` 16.5× and `hkdf.rs` 20.4× outliers).

Audit findings to address:

- `rind-bench/benches/hmac.rs`: currently calls `PKey::hmac(&KEY)` + `Signer::new(md, &key)` + `sign_to_vec()` on every iteration (~16.5× slower on 64 B HMAC-SHA256 because of OpenSSL 3 provider lookup + `EVP_PKEY`/`EVP_MD_CTX`/`Vec` allocation per call). Replace with `EVP_MAC_fetch(NULL, "HMAC", NULL)` once in setup plus a pre-initialized `EVP_MAC_CTX` (duplicating or re-initializing into a stack buffer for one-shot HMAC, and reusing the keyed `EVP_MAC_CTX` for `reused_key` HMAC once keyed).
- `rind-bench/benches/hkdf.rs`: currently allocates a fresh `PkeyCtx::new_id(Id::HKDF)` + `derive_init()` on every iteration (~20.4× slower on `hkdf-sha256/expand`). Replace with `EVP_KDF_fetch(NULL, "HKDF", NULL)` in setup plus a reused `EVP_KDF_CTX` writing into a fixed output buffer.
- `rind-bench/benches/sha2.rs` and `rind-bench/benches/sha3.rs`: `openssl::sha::sha256()` routes through `EVP_Q_digest` (~180 ns fixed overhead at 64 B) and `openssl::hash::hash` allocates an `EVP_MD_CTX` per call. Fetch `EVP_MD` once in setup and reuse an `EVP_MD_CTX` with `EVP_DigestInit_ex2` / `EVP_DigestUpdate` / `EVP_DigestFinal_ex` into a stack buffer.
- `rind-bench/benches/ed25519.rs`, `rind-bench/benches/ossl_ec/mod.rs`, `rind-bench/benches/rsa_priv.rs`, `rind-bench/benches/rsa_pub.rs`, `rind-bench/benches/mlkem.rs`, and `rind-bench/benches/mldsa.rs`: audit every OpenSSL row for avoidable per-call `EVP_MD_CTX` / `EVP_PKEY_CTX` creation, provider fetches, or `sign_oneshot_to_vec` / `Vec` allocations; reuse pre-allocated contexts and fixed output buffers wherever OpenSSL 3 allows, keeping key-load rows honest when key parsing is part of what the row measures.
- Keep all unsafe FFI helpers encapsulated in `rind-bench/benches/` (matching `ossl_aead/mod.rs` and `ossl_ec/mod.rs`), with explicit error checks (no silent fallbacks) and output verification against `rind` in setup so a broken OpenSSL call fails the benchmark immediately.
- Verify every modified OpenSSL bench returns a `!needs_drop` type (`()` or fixed array) so `swole` keeps it on the same timing window as competing libraries.
- Measure before and after with `cargo swole` on at least `hmac`, `hkdf`, `sha2`, and `sha3` and record the observed speedup changes in the PR description.

## Related

- [Harness parity and timing-window checks](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - adds HMAC `reused_key` coverage and mismatched-window assertions
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - captures refreshed OpenSSL timings across all hosts
