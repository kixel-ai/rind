# [S] Align rind-rustls cipher suites, signature order, and empty-ticket decryption with upstream

## Goal

Make `rind-rustls` match `rustls::crypto::aws_lc_rs` verbatim in default cipher-suite ordering, signature-scheme preference ordering, and empty-ticket roundtripping:

- Put `TLS13_AES_256_GCM_SHA384` before `TLS13_AES_128_GCM_SHA256` (and TLS 1.2 AES-256-GCM before AES-128-GCM) in `ALL_CIPHER_SUITES` and `DEFAULT_CIPHER_SUITES`.
- Remove `CHACHA20_FIRST` runtime reordering from `default_provider()` (reversing [PR #92](https://github.com/kixel-ai/rind/pull/92)), so `default_provider().cipher_suites == DEFAULT_CIPHER_SUITES` on every CPU and WASM target and `iroh` Retry tokens (which seal with a 32-byte key from the first TLS 1.3 suite) work out of the box without caller workarounds.
- Align `SUPPORTED_SIG_ALGS.mapping` order with `rustls::crypto::aws_lc_rs` (P-384 before P-256).
- Fix `XChaCha20Ticketer::decrypt` rejecting empty tickets produced by `encrypt(b"")` (matching upstream `Rfc5077Ticketer`, which roundtrips `b""` to `Some(vec![])`), replacing its `saturating_sub` + `split_at` parsing with `split_first_chunk` / `checked_sub`.

Non-goals: adding non-upstream items to `rind-rustls`, changing `Ticketer`'s XChaCha20-Poly1305 wire format, or changing `rind-dimpl`'s DTLS cipher suite order.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`): ✅ match `rustls::crypto::aws_lc_rs` verbatim — AES-256-GCM first and drop `!has_aes_hardware()` ChaCha20-first reordering — so `rind-rustls` is a true drop-in replacement and `iroh` works without manual sorting (rejected: AES-256-GCM first while keeping ChaCha20-first reordering; keeping AES-128-GCM first).

- In `rind-rustls/src/lib.rs`:
  - Reorder `ALL_CIPHER_SUITES` to match `rustls::crypto::aws_lc_rs::ALL_CIPHER_SUITES`: `TLS13_AES_256_GCM_SHA384`, `TLS13_AES_128_GCM_SHA256`, `TLS13_CHACHA20_POLY1305_SHA256`, followed by TLS 1.2 ECDHE-ECDSA and ECDHE-RSA suites in the same AES-256, AES-128, ChaCha20 order.
  - Delete `CHACHA20_FIRST` and return `DEFAULT_CIPHER_SUITES.to_vec()` unconditionally in `default_provider()`. Update docstrings and `rind-rustls/README.md`.
  - Match `rustls::crypto::aws_lc_rs`'s `SUPPORTED_SIG_ALGS.mapping` order (P-384 before P-256).
- In `rind-rustls/src/ticketer.rs`:
  - Rewrite `XChaCha20Ticketer::decrypt` using `split_first_chunk::<16>()`, `split_first_chunk::<NONCE_LEN>()`, and `sealed.len().checked_sub(TAG_LEN)?` instead of `saturating_sub` and `if plain_len == 0 { return None; }`, so `decrypt(&encrypt(b"")?) == Some(vec![])` while truncated inputs still return `None` without any `split_at` panic risk.
  - Add differential unit tests against `rustls::crypto::aws_lc_rs` covering suite ordering (`default_provider().cipher_suites == DEFAULT_CIPHER_SUITES`), empty-message `Ticketer` roundtrip, and truncated tickets.
- Update `docs/migrating/guide.md` (`iroh` row) to remove the manual `cipher_suites.sort_by_key` workaround. Once released, `moq-dev/web-transport`'s `web-transport-iroh` can drop its workaround on its next `rind-rustls` bump.
- Run `just ci` (`-p rind-rustls`) and `just wasm`.

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - refactors `XChaCha20Ticketer::encrypt` to a single allocation via `RandomizedNonceKey::seal_in_place_separate_tag`
