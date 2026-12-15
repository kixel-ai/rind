# [M] Fix rind-bench parity bugs and enforce matched swole timing windows

## Goal

Eliminate microbenchmark asymmetries across `rind-bench` (including silent `swole` timing-window flips from `Drop` return types), add an automated fairness check that catches mismatched `swole` timing windows across competing libraries in the same operation, complete HMAC `reused_key` coverage, and document `[profile.bench]` ThinLTO in `docs/benchmarks.md`.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`):

- ✅ Fix all `rind-bench` parity bugs (`cipher.rs` `DecryptionContext` `Drop`, AEAD `Tag`/`NONCE`, `mldsa.rs` `verified_garbage`, `p256`/`p384`/`rsa_pub` `rustcrypto` key parse, HMAC `reused_key`), add an automated mismatched-window check in `rind-bench`/`admin/bench-report`, keep `[profile.bench] lto = "thin"` documented in `docs/benchmarks.md`, and track `swole` harness upgrades upstream ([kixel-ai/swole#382](https://github.com/kixel-ai/swole/issues/382), [kixel-ai/swole#383](https://github.com/kixel-ai/swole/issues/383)) (rejected: turning off ThinLTO in `[profile.bench]`; skipping upstream `swole` issues).

Implementation checklist:

- **`cipher.rs` `Drop` window bug:** In `rind-bench/benches/cipher.rs`, `aws_lc_rs` returns `aws_lc_rs::cipher::DecryptionContext`, whose `FixedLength` inner type implements `Drop` (`std::mem::needs_drop::<DecryptionContext>() == true`), silently forcing `swole`'s `Kept` sampler into per-call `"call"` timing (+15–20 ns/call) while `rind` returns `()` (batched `"sample"` timing). Consume/drop `DecryptionContext` inside the bench body (with `black_box`) and return `()`. Audit every other `#[bench]` in `rind-bench/benches/` for accidental `needs_drop::<O>()` returns.
- **Automated timing-window fairness check:** Encode this invariant structurally so the bug class cannot recur:
  - Add a test/check (compile-time helper assertion or `rind-bench` test/lint, plus an `admin/bench-report` check if/when `swole` JSON exposes `window`) verifying that every competing implementation of the same operation uses the same `swole` timing window (`sample` vs `call`) and that no `#[bench]` without `before`/`after` accidentally returns a `needs_drop::<O>()` type.
  - Verify the new check fails on the old `cipher.rs` `aws_lc_rs` signature before fixing it.
- **AEAD `Tag` and `NONCE` parity:** In `rind-bench/benches/aes_gcm.rs` and `rind-bench/benches/chacha20poly1305.rs`, consistently pass `black_box(&NONCE)` and return (or `black_box`-consume) the authentication tag identically across all libraries.
- **ML-DSA `verified_garbage` stale workaround:** In `rind-bench/benches/mldsa.rs`, remove the stale comment and workaround that intentionally skipped `.prepare()` on `verified_garbage` (based on an outdated claim that `rind` does not cache expanded key state; `rind::ml_dsa::PublicKey` now lazily caches expanded `Â` on repeat verify). Time prepared keys in verify rows and unprepared keys in load+verify rows consistently across libraries.
- **RustCrypto key-parsing parity:** In `rind-bench/benches/p256.rs`, `rind-bench/benches/p384.rs`, and `rind-bench/benches/rsa_pub.rs`, align `rustcrypto` key parsing with the other libraries (parse per call in unparsed verify rows, or separate parsed rows consistently).
- **HMAC `reused_key` coverage:** `rind-bench/benches/hmac.rs` already times `reused_key` for `rind`, `aws-lc-rs`, `ring`, and `verified_garbage`. Add `reused_key` rows for every remaining library in `hmac.rs` whose API supports a reusable keyed HMAC handle (`rustcrypto`, `graviola`, `libcrux`, and `openssl`—coordinating cleanly with [openssl-evp-reuse](/quest/m5/bench-fairness/openssl-evp-reuse.md) if OpenSSL's handle refactor lands separately).
- **ThinLTO documentation:** Document `[profile.bench] lto = "thin"` in `docs/benchmarks.md`, explaining that ThinLTO reflects realistic Rust release builds and allows cross-crate inlining for pure-Rust libraries while C/FFI libraries cannot inline across the FFI boundary.
- Check: `just ci` passes, the new fairness check catches a simulated `Drop` return mismatch, and `cargo swole` runs clean on modified benches.

## Related

- [Reuse fetched OpenSSL 3 handles and contexts across rind-bench](/quest/m5/bench-fairness/openssl-evp-reuse.md) - refactors OpenSSL HMAC/HKDF/EVP handles
- [Make README/report scoring family-weighted and surface DIT, ML-DSA cache, and HMAC reused-key rows](/quest/m5/bench-fairness/report-scoring-and-disclosures.md) - surfaces HMAC `reused_key` rows in `admin/bench-report`
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - regenerates published numbers
- [kixel-ai/swole#382](https://github.com/kixel-ai/swole/issues/382) - upstream `swole` guardrail for `needs_drop` window flips
- [kixel-ai/swole#383](https://github.com/kixel-ai/swole/issues/383) - upstream `swole` batched `before` / input-pool support for AEAD `open`
