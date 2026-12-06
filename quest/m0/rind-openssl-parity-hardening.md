# [S] rind-openssl fixes ECDH kdf-type, P-521 signature length, EC priv import copy, and classical OCTET_PTR parity

## Goal

`rind-openssl` fails closed on unreadable `kdf-type`, reports OpenSSL's 139-byte P-521 maximum DER signature length, reads EC `priv` without an unbounded infallible copy (checking `isize::MAX`), and restricts classical X25519, Ed25519, and EC key imports to inline `OCTET_STRING` matching OpenSSL 3.6.

Non-goals: changing PQ `OCTET_PTR` key import support or secure export handling.

## Plan

- **ECDH fail-closed `kdf-type` ([#1586](https://github.com/kixel-ai/rind/issues/1586)):** In `rind-openssl/src/ecdh.rs:124-130`, `kdf.utf8()` returns `None` for non-`UTF8_STRING` (such as `UTF8_PTR`) or null `data`, causing `set_params` to succeed and `derive` to return the raw secret. Fail closed (`Failure::invalid` when `kdf.utf8()` is `None`, `Failure::unsupported` when nonempty) and add a regression test with a non-`UTF8_STRING` `kdf-type`.
- **P-521 max DER signature length ([#1579](https://github.com/kixel-ai/rind/issues/1579)):** In `rind-openssl/src/ec.rs:160-165`, P-521's 521-bit order (`0x01ff...`) never requires a 67th sign byte for `r` or `s`, so the maximum DER signature length is `3 + 2 * (2 + 66) = 139`, matching OpenSSL's `ECDSA_size` / `EVP_PKEY_get_size` (not 141, which causes `begin_sign` to reject 139-byte caller buffers). Fix the formula and change `sizes_are_what_openssl_reports` (`ec.rs:1417-1422`) to compare against OpenSSL's `EVP_PKEY_get_size` directly rather than hardcoding `[72, 104, 141]`.
- **Bounded EC `priv` import + shared `isize::MAX` guard ([#1587](https://github.com/kixel-ai/rind/issues/1587)):** `Param::unsigned_be` (`rind-openssl/src/params.rs:187-198`) calls `native.to_vec()` infallibly on the entire `data_size` before `ec.rs:878-905` checks excess bytes, and `unsigned_be`, `utf8` (`params.rs:139-143`), and `int` (`params.rs:150-154`) omit the `self.data_size > isize::MAX as usize` guard that `octets()` and `key_octets()` perform before `slice::from_raw_parts`. Put the null and `isize::MAX` guard in one shared raw-bytes helper used by `octets`, `utf8`, `int`, and `unsigned_be`, and read big-endian scalar bytes directly into a fixed `[u8; 66]`/`Zeroizing` buffer while constant-time-checking excess bytes (behind `black_box` + `constant_time::verify`), eliminating both heap allocations.
- **Classical `OCTET_PTR` parity ([#1482](https://github.com/kixel-ai/rind/issues/1482)):** Culprit PR: [kixel-ai/rind#1445](https://github.com/kixel-ai/rind/pull/1445), which widened classical paths alongside PQ. Switch X25519 `encoded-pub-key` (`x25519.rs:86`), EC `pub` and `encoded-pub-key` (`ec.rs:865,1136`), and X25519/Ed25519 `pub`/`priv` (`keymgmt.rs:372`) from `key_octets()` to `octets()` so they accept only `OCTET_STRING` like OpenSSL 3.6's default provider, leaving `pq_keymgmt.rs:364` untouched. Add tests verifying `OCTET_PTR` rejection on classical paths.

## Closes

- [#1482](https://github.com/kixel-ai/rind/issues/1482)
- [#1579](https://github.com/kixel-ai/rind/issues/1579)
- [#1586](https://github.com/kixel-ai/rind/issues/1586)
- [#1587](https://github.com/kixel-ai/rind/issues/1587)
