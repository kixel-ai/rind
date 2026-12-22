# [L] Complete the proofs and performance checks for vectored AEAD

## Goal

Prove the remaining multipart AAD and randomized-key derivation paths and verify single-slice short-packet performance on the merged API. Keep byte-slice nonces for opening, the uniqueness wrappers for sealing and HPKE's single-slice AAD interface.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`):

- ✅ Take `&[u8; 12]` on `aead::Key::open_*` (and `&[u8]` on `gcm::Key::open_*`), finish `RandomizedNonceKey`, and mark `Sealer` `#[must_use]` (rejected: keeping `Nonce`/`Iv` on `open_*`; dropping the change).
- ✅ Take vectored `aad: &[&[u8]]` directly across `rind::aead`, keeping `&'static Algorithm` as the single symmetric API (rejected: typed/generic symmetric fast paths; `impl Into<Aad<'_>>`; separate `*_vectored` methods; dropping vectored AAD).

Remaining work

- Extend the one-slice proofs to AAD in two or more pieces, including empty pieces and partial blocks. Cover streaming initialization with zero or multiple slices. The [AES-GCM coverage notes](/proofs/docs/aes-gcm.md) identify the opaque calls.
- Prove HKDF derivation of `RandomizedNonceKey` in `rind/src/high/hkdf.rs`. Keep the separate invalid-IV refusal results for both GCM opening APIs.
- Rerun the paired single-slice sealing and opening benchmarks at 32 B, QUIC 64 B and 1350 B against the current base. Check the full Lean replay, ctgrind, zeroing tests and workspace CI before closing.

## Related

- [Link only the key's cipher into aead::Sealer](/quest/m4/adoption/sealer-links-one-cipher.md)
