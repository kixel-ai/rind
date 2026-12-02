# [S] rind-openssl's NIST curves behave as OpenSSL's default provider does

## Goal

With `ec = 1`, rind-openssl's ECDH and EC key management take what OpenSSL 3's default provider takes: ECDH into a buffer shorter than the field truncates the shared x-coordinate as `ecdh_plain_derive` does, instead of failing, and group names match case-insensitively, as `ossl_ec_curve_name2nid` does, so `SECP384R1` or `p-256` resolve. Each difference rind keeps is listed in rind-openssl's README.

## Plan

Found by the re-review of [kixel-ai/rind#868](https://github.com/kixel-ai/rind/pull/868) (Opus `high`, [the re-review quest](/quest/m0/rereview-v0-27-prs.md)), still present on `main` at `b1777c43d`.

- ECDH: `rind-openssl/src/ecdh.rs` returns `the output buffer is too small` when `outlen` is below the curve's length. Confirm against OpenSSL 3.5's `providers/implementations/exchange/ecdh_exch.c` that it derives `min(outlen, ecdhsize)` bytes, then copy that many and write it to `*secretlen`. The fuzz target skips the short case (`secret.len() >= curve.len()`); fuzz it, and add a cross-check against the default provider in `rind-openssl/tests`.
- Group names: `Curve::from_name` in `rind-openssl/src/ec.rs` compares exactly, and `names_resolve_to_the_three_curves` asserts `p-256` is refused. Confirm OpenSSL's name lookups compare with `OPENSSL_strcasecmp`, then use `eq_ignore_ascii_case` and flip the test.
- Weigh, and either change or list in the README:
  - `default-digest` reports SHA2-384 and SHA2-512 for P-384 and P-521, where the default provider reports SHA256 on every curve. README already says ECDSA signs only with the curve's own digest, so `crypto.sign(null, ...)` and `pkeyutl -rawin` differ; say so there, or report SHA2-256 once signing takes other digests.
  - An `ec` value other than `0` or `1` fails the provider's load, and OpenSSL 3.0.13 and later continue without a provider that fails to load, so `?provider=rind` falls back to the default provider without an error. Check which boolean spellings OpenSSL's own config accepts (`activate`) and accept those too.
