# [S] Zero output buffers on error in rind-aws-lc-rs LessSafeKey AEAD methods

## Goal

`rind_aws_lc_rs::aead::LessSafeKey` zeroes output buffers on every failure after buffer-length preconditions pass in its open and scatter/seal methods (`open_separate_gather`, `open_in_place_separate_tag`, `open_within`, `open_in_place`, `seal_out_of_place_scatter`, `seal_in_place_scatter`, `seal_in_place_separate_tag`, and `seal_in_place_append_tag`), matching AWS-LC's `EVP_AEAD_CTX_seal_scatter` and `EVP_AEAD_CTX_open_gather` error-zeroing contract (`aws-lc/crypto/fipsmodule/cipher/aead.c:186-282`) so failed operations never leave unauthenticated ciphertext in `out_plaintext` or unencrypted secret plaintext in `out_ciphertext`.

Non-goals: changing `rind`'s core AEAD API or `rind-ring` (which follows `ring 0.17`), or zeroing output buffers when slice-length preconditions fail before entering AWS-LC's C routines.

## Plan

Root cause:
- `rind-aws-lc-rs/src/aead.rs:367-382` (`open_separate_gather`) copies `in_ciphertext` into `out_plaintext` and delegates to `LessSafeKey::open` (`aead.rs:321-339`). When `in_tag.len() != 16` (`rind::aead::Tag::try_from(tag)` at line 332) or when the ciphertext exceeds the algorithm's maximum message length, `open` returns `Err(Unspecified)` without zeroing `opened` / `out_plaintext`, leaving attacker-controlled unauthenticated ciphertext in `out_plaintext`.
- `rind-aws-lc-rs/src/aead.rs:437-458` (`seal_out_of_place_scatter`) copies `in_plaintext` into `out_ciphertext` before calling `seal_in_place_scatter` (`aead.rs:479-519`). On `!takes_message(...)`, `try_reserve_exact` OOM, or an underlying `seal_in_place_separate_tag` failure, neither `out_ciphertext` (`in_out`) nor `extra_out_and_tag` is zeroed, leaving unencrypted secret plaintext in `out_ciphertext`.
- `rind-aws-lc-rs/src/aead/tls.rs:124-130` and `212-222` explicitly worked around both gaps for `TlsRecordSealingKey` and `TlsRecordOpeningKey`, leaving `LessSafeKey` callers (such as `str0m-aws-lc-rs`, `s2n-quic-crypto`, and custom AEAD framers) exposed.

Implementation steps:
1. In `rind-aws-lc-rs/src/aead.rs`:
   - In `LessSafeKey::open`, after extracting `opened = in_out.get_mut(ciphertext)`, zero `opened` on any error from `Tag::try_from(tag)` or `self.key.open_in_place_separate_tag(...)` (covering wrong tag lengths and oversized ciphertexts across `open_in_place`, `open_within`, `open_in_place_separate_tag`, and `open_separate_gather`).
   - In `LessSafeKey::seal_in_place_separate_tag`, zero `in_out` on error from `self.key.seal_in_place_separate_tag(...)`; in `seal_in_place_append_tag`, zero `plaintext` and `tag_out` on seal failure after `append_tag_room` succeeds.
   - In `LessSafeKey::seal_in_place_scatter` (and therefore `seal_out_of_place_scatter`), after checking `extra_out_and_tag.len().checked_sub(extra_in.len()) == Some(TAG_LEN)`, zero both `in_out` and `extra_out_and_tag` on every error path (`!takes_message`, checked-add overflow, `try_reserve_exact` failure, or `seal_in_place_separate_tag` failure).
2. Review `rind-aws-lc-rs/src/aead/tls.rs:124-130` and `212-222` and remove any workarounds now guaranteed by `LessSafeKey` while keeping `TlsRecordSealingKey::check` sequence-number failure zeroing intact.
3. Add differential unit tests against `aws-lc-rs` checking output-buffer bytes after failed open calls (`open_separate_gather`, `open_in_place_separate_tag`, `open_within`, `open_in_place` with bad tags, short/long tags, and mismatched buffer lengths). Because failed seal calls after length preconditions only trigger above 64 GiB / 256 GiB or on allocation failure, cover the failed-seal zeroing paths via unit tests of a small zero-on-error helper (or an injected/test-only length limit) alongside code review.
4. Verify with `just ci` and `admin/adapter-api`.
