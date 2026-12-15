# [S] Benchmark aws-lc-sys EVP_HPKE_CTX directly in hpke.rs

## Goal

`rind-bench/benches/hpke.rs` benchmarks `aws-lc-rs` via `aws-lc-sys`'s `EVP_HPKE_CTX` C API with reusable buffers instead of `rustls::crypto::aws_lc_rs::hpke`'s `Box<dyn HpkeSealer>` + per-call `Vec`-allocating wrapper, matching how `xchacha20poly1305.rs` calls `aws-lc-sys` directly when `aws-lc-rs` lacks a safe direct API.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ benchmark `aws-lc-sys` `EVP_HPKE_CTX` directly with in-place / reusable buffers (rejected: keeping `rustls::crypto::aws_lc_rs::hpke` with a disclosure note; benchmarking both as separate rows).

- Replace the `rustls::crypto::aws_lc_rs::hpke` calls in `rind-bench/benches/hpke.rs` (`hpke-x25519-setup-sender`, `hpke-x25519-setup-recipient`, `hpke-x25519-aes128-gcm-seal`, `hpke-x25519-aes128-gcm-open`) with direct `aws-lc-sys` `EVP_HPKE_CTX` / `EVP_HPKE_KEY` FFI calls, reusing output buffers across iterations (and restoring ciphertext via `before` where opening consumes or reuses the same sequence, or matching `rind`'s exact sequence/context setup).
- Verify interoperability in setup by cross-checking `aws-lc-sys` HPKE setup/seal/open outputs against `rind::hpke` (same suite, KEM, KDF, AEAD, AAD, and plaintext).
- Keep the bench return types free of `Drop` so `swole` uses the same timing window as `rind`'s HPKE rows.
- Update any stale comments in `rind-bench/benches/hpke.rs` and `docs/benchmarks.md` that referenced the `rustls` HPKE wrapper.
- Measure before and after with `cargo swole` on `hpke` and record the deltas in the PR description.

## Related

- [Harness parity and timing-window checks](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - enforces matched `swole` timing windows across competing libraries
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - captures refreshed HPKE timings across all hosts
