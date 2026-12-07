# [S] Move AEAD open ciphertext copy into swole's before hook

## Goal

Move the per-iteration ciphertext restore (`pt.copy_from_slice(ct)`) out of the timed body and into swole's `before` hook for all in-place providers in `rind-bench/benches/aes_gcm.rs` and `rind-bench/benches/chacha20poly1305.rs`, preserving the 4 KiB page-stride buffer layout, keeping the same wall-clock timing window across all providers (including `libcrux`), and verifying authentic ciphertext is restored before every timed and batched iteration.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ move the ciphertext restore into swole's `before` hook for both `aes_gcm_open` and `chacha20poly1305_open` (rejected: changing `aes_gcm_open` only; keeping copy-plus-open in the timed body).

- Currently every in-place `*_open` benchmark in `rind-bench/benches/aes_gcm.rs` and `rind-bench/benches/chacha20poly1305.rs` (`verified_garbage`, `aws_lc_rs`, `rind`, `ring`, `rustcrypto`, `graviola`, `openssl`) executes `pt.copy_from_slice(ct)` inside the timed `#[bench]` body (only `libcrux` decrypts out of place). Under `swole sim`, `__memcpy_avx_unaligned_erms` takes 58.9% of estimated cycles on `aes128_gcm_open::rind[16KB]` (drowning out `gcm128_decrypt` at 35.9%) and causes swole's scaling fitter to classify `aes*_gcm_open` as `O(n log n)` instead of `O(n)` due to glibc's `rep movsb` threshold.
- Follow `rind-bench/benches/blind_rsa.rs`'s `#[bench(setup = ..., before = ...)]` pattern so the fixture restore runs before each timed and instrumented open call, including batched iterations, while keeping `Open<K>`'s 4 KiB page-stride allocation unchanged.
- Keep the same wall-clock timing window across every provider in `aes_gcm_open` and `chacha20poly1305_open`, including out-of-place `libcrux`: in the pinned swole sampler, adding a `before` hook switches timing from one interval per sample to one per call, so leaving `libcrux` unhooked would let it amortize clock overhead across the sample and bias short-message comparisons (e.g. 32-byte AES-128-GCM open at ~12 ns on `mini`) against the in-place providers. Give `libcrux` a matching `before` hook (or confirm identical per-call timing windows across all providers) before refreshing comparisons.
- Verify that every provider passes authentication on repeated/batched iterations (so stale plaintext can never leak across iterations), check `swole sim` instruction scaling and `cargo bench` across both bench files, and note the baseline shift for `*_open` rows on the next benchmark report refresh.

## Closes

- [#1668](https://github.com/kixel-ai/rind/issues/1668)
