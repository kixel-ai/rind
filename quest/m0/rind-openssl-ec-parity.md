# [XS] rind-openssl's NIST curves behave as OpenSSL's default provider does

## Goal

With `ec = 1`, `rind-openssl`'s ECDH and EC key management match OpenSSL 3's default provider on short-buffer ECDH truncation and case-insensitive curve names, accept OpenSSL's boolean spellings for `ec`, and document `default-digest`'s intentional difference in `rind-openssl/README.md`.

## Plan

Found by the re-review of [kixel-ai/rind#868](https://github.com/kixel-ai/rind/pull/868) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309).

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ keep `default-digest` returning each curve's own digest (`SHA2-384` / `SHA2-512`) and document the divergence in `rind-openssl/README.md` (since rind refuses signing P-384/P-521 with SHA-256), and accept OpenSSL's boolean spellings (`yes`/`true`/`on`, etc.) for `ec` (rejected: returning `SHA2-256`, which breaks `crypto.sign(null, ...)` until cross-digest signing exists; keeping `ec` restricted to `0`/`1`).

- ECDH: match `ecdh_plain_derive` in OpenSSL 3.5. Reject zero-capacity output. For a nonempty buffer, copy `min(outlen, len)` bytes and write that length to `*secretlen`. Exercise the short-buffer case in the fuzzer and cross-check the returned length and bytes against the default provider in `rind-openssl/tests`.
- Curve names: match `ossl_ec_curve_name2nid` in OpenSSL 3.5 for short names such as `secp384r1` using `eq_ignore_ascii_case`. Its NIST name lookup uses an exact comparison. The choice below covers whether to extend that lookup in rind.
- Config & docs: check which boolean spellings OpenSSL's `activate` config accepts and accept the same in `rind-openssl/src/provider.rs` for `ec` (preventing silent provider load failure and fallback to the default provider on OpenSSL 3.0.13+). Document `default-digest` returning the curve's own digest (and its effect on `crypto.sign(null, ...)` / `pkeyutl -rawin`) in `rind-openssl/README.md`.

## Waiting

- Maintainer: Should rind accept `p-256` even though OpenSSL 3.5's default provider only accepts `P-256`? OpenSSL folds case for its short names such as `secp384r1`, and compares its NIST names exactly.
  - Match OpenSSL's NIST name lookup (Recommended) - keep the existing NIST alias spellings and fold case for OpenSSL's short names.
  - Accept mixed-case NIST aliases - make names such as `p-256` a documented rind extension.

## Closes

- [#1370](https://github.com/kixel-ai/rind/issues/1370)
