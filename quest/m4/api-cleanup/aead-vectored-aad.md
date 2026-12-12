# [M] Take vectored AAD (&[&[u8]]) across rind::aead

## Goal

`aead::Key`, `aead::Sealer`, `aead::gcm::Key`, and `aead::RandomizedNonceKey` accept `aad: &[&[u8]]` (matching `hkdf::Prk::fill`'s `info: &[&[u8]]`) so callers with multi-part protocol headers authenticate them without allocating or copying into a scratch buffer. Single-slice callers pass `&[aad]` (or `&[]` for empty AAD). All adapters, tests, benchmarks, and Lean proofs pass without regressing short-packet single-slice AEAD throughput.

Non-goals: adding a second typed/generic symmetric AEAD API alongside `&'static Algorithm`, or adding an `Into<Aad>` wrapper trait.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ add vectored AAD taking `aad: &[&[u8]]` directly on `aead::Key`, `Sealer`, `gcm::Key`, and `RandomizedNonceKey`, keeping `&'static Algorithm` as the single symmetric API (rejected: adding typed/generic symmetric fast paths; taking `impl Into<Aad<'_>>`; adding separate `*_vectored` methods; dropping vectored AAD).

- Thread `aad: &[&[u8]]` through `rind/src/aead.rs`, `rind/src/aead/gcm.rs`, `rind/src/mid/aes_gcm.rs`, `rind/src/mid/gcm_sealer.rs`, `rind/src/mid/chacha20poly1305.rs`, and `rind/src/mid/xchacha20poly1305.rs`:
  - Check total AAD length (`sum` with checked addition) against AES-GCM's `2^61 - 1` byte limit before encrypting or modifying `in_out`.
  - Keep a fast path for `aad` with 0 or 1 slices (e.g., `match aad { [] => &[], [single] => single, parts => ... }`) so existing single-slice fused assembly kernels (`low::aes_gcm`, `low::chacha20_poly1305`) pay zero extra overhead on hot TLS/QUIC paths, while multi-slice AAD feeds GHASH / Poly1305 incrementally across chunk boundaries without heap allocation.
- Update workspace callers (`rind/src/high/hpke.rs`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-bench`, `fuzz`, `rind/tests/`, `MIGRATING.md`).
- Add tests covering empty `&[]`, `&[b""]`, single-slice, multi-slice splits crossing 16-byte block boundaries (including empty pieces in the middle), and differential checks that splitting any AAD arbitrarily produces the identical ciphertext and tag as the concatenated AAD, plus ctgrind coverage.
- Benchmark paired single-slice short packets (`32B`, `quic-64B`, `1350B`) to confirm no regression from the `&[&[u8]]` fast path.
- Update AEAD Lean proofs (`AeadDispatch`, `AesGcmApi`, `GcmKey`, `ChaCha20Poly1305`, `XChaCha20Poly1305`) and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Drop assume_unique_for_key on AEAD open, finish RandomizedNonceKey, and mark Sealer must_use](/quest/m4/api-cleanup/aead-open-nonces-and-randomized-key.md) - sequences edits to `rind/src/aead.rs`, `rind/src/aead/gcm.rs`, and AEAD Lean proofs cleanly

## Related

- [Link only the key's cipher into aead::Sealer](/quest/m4/adoption/sealer-links-one-cipher.md)
- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md)
