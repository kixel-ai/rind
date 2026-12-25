# [M] Delete redundant primitive unit tests and brittle Debug/prose assertions

## Goal

Delete ~3,000–4,000 LoC of redundant legacy CAVP/pairwise/Lean-proven internal unit tests and brittle `Debug`-string/error-prose assertions across `rind`, `rind-tests`, and the adapters — while strictly preserving SHA-1 CAVP vectors, CCTV's P-256 nonce-redraw vector, ACVP, Wycheproof, `crosschecks_*`, zeroing, heap-scratch, **every** secret-marking (`into_secret`/`secret_slice`/`ct_*`) test, scalar/tag/modulus rejection tests, backend dispatch cross-checks, and secret-redaction checks.

Non-goals: removing any test that calls `into_secret`/`secret_slice` (whatever its name), any `ct_*`/`abi` test, any scalar-range/malformed-input rejection test, any nonce-retry test, any secret-redaction assertion, SHA-1's NIST CAVP vectors, ACVP/Wycheproof/differential tests, or any dispatch equivalence check (`alt_matches_bmi2_adx`, `hw_matches_vpaes`, `every_path_decrypts`, `vg_verify_matches_rind`).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit, refined in review to protect SHA-1 CAVP, CCTV nonce-redraw, `adx_mux`, and unnamed secret-marking/rejection tests): ✅ delete both redundant CAVP/Lean-proven internal unit tests and brittle `Debug`/error-prose assertions while keeping every secret-marking, rejection, redaction, and dispatch-equivalence test (rejected: keeping all internal arithmetic unit tests; keeping all as-is).

Implementation scope:

1. **Delete legacy CAVP & pairwise loops duplicating ACVP + Wycheproof + `crosschecks_*` + Lean**:
   - `rind-tests/tests/it/unit/high/digest.rs` (lines 172–420): **keep the SHA-1 rows** of `cavp` and `cavp_monte_carlo` (`thirdparty/cavp-sha1/` is SHA-1's only NIST vector set — `thirdparty/acvp/` has no SHA-1 hashes); delete only the SHA-2 and SHA-3 CAVP rows (which duplicate `acvp_*` above).
   - `rind-tests/tests/it/unit/high/hmac.rs` (lines 70–119): drop `cavp` (duplicates `acvp` + Wycheproof + `aws_lc` + `crosschecks_symmetric` + Lean).
   - `rind/src/high/ecdsa.rs` (lines 730–1470): drop `smoke_test_loading_keys` 1024-iter loop, `cavp_sigver`, and the duplicated RFC 6979 tables — **explicitly keeping** 1 standard RFC 6979 vector per curve, CCTV's P-256 rejection-sampling nonce-redraw vector (`wv[vnX`, lines 1093–1111), and `digest_signing_matches_message_signing`.
   - `rind/src/high/rsa.rs` (lines 1167–1280): drop the 7 `pairwise_rsa*_sign_verify` loops (duplicates `rind-tests/tests/crosschecks_rsa.rs` + Wycheproof + `acvp_sig_*`).
2. **Selectively trim redundant Lean-proven internal arithmetic & private round-key tests** *(never delete a whole module/range blindly; grep for `into_secret|secret_slice|ct::` first)*:
   - `rind/src/low/x86_64/aes.rs` (lines 716–865) and `rind/src/low/aarch64/aes.rs` (lines 560–715): drop private `round_keys[]` FIPS-197 layout checks while keeping `key_len`, `hw_matches_vpaes`, and `every_path_decrypts`.
   - `rind/src/low/posint.rs` (lines 1149–1748): drop redundant non-secret basic arithmetic KATs while keeping `from_secret_bytes_and_fit` and any test calling `into_secret`/`secret_slice` or checking malformed-input rejection.
   - `rind/src/mid/{p256,p384,p521}/test.rs`: drop pure internal algebraic/KAT checks (`multiply_matches_double_and_add`, `generate_key_known_answer`, `test_raw_ecdsa_sign`, `montifier`, `generator_rows`, `base_point_precomp*`) while **explicitly keeping** `private_key_debug`, `private_key_in_range`, `random_scalars_retry_until_in_range`, `decompress_needs_room_for_the_point`, `decompress_rejects_missing_or_wrong_tag`, `scalar_accepts_only_zero_extension`, and `vg_verify_matches_rind`.
   - `rind/src/low/generic/{p256.rs,p384.rs,p521/test.rs}` and `rind/src/low/generic/poly1305_32.rs`: keep **every** test calling `into_secret`/`secret_slice` (including `field_ops`, `point_add`, `scalar_multiply`, `matches_hacl_and_generic`, etc.) and every rejection test (`other_modulus_refused`); delete only pure non-secret algebraic/KAT tests (`rfc8439`, `aws_lc`, `split_updates`, etc. in `poly1305_32.rs` and non-secret helper checks in `generic/p*`).
   - **Explicitly keep untouched**: `rind/src/low/x86_64/adx_mux.rs` (`alt_matches_bmi2_adx` dispatch equivalence + shared `Rng` helper imported by 13 other x86_64 test modules).
3. **Delete brittle `Debug` string & error-prose assertions**:
   - `rind-tests/tests/it/debug.rs` (370 LoC → ~60 LoC): keep only secret-redaction checks (confirming private key bytes never appear in `format!("{key:?}")`); delete exact `Debug` struct/enum dump and `Error::to_string()` prose snapshots.
   - Remove `debug_eq!` and exact `Debug`/error-message string checks in `rind-aws-lc-rs/tests/it/accessors.rs`, `rind-ring/tests/it/surfaces.rs`, `rind-rustls/tests/it/surfaces.rs:34-47`, `rind-rustls/src/sign.rs:744-934`, `rind-tests/tests/it/unit/high/agreement.rs:110-118`, and `rind-tests/tests/it/unit/high/kem.rs:219-222`; keep functional, length/limit, equality, and error-variant assertions.
4. **Clean up dependent maps/lists**:
   - Remove deleted test names from `admin/test-scope.toml` and `sh/miri.sh`'s 126-line manual slow-test skip list (lines 21–150); delete any now-unreferenced SHA-2/SHA-3 CAVP fixture files if no other test reads them (keeping `thirdparty/cavp-sha1/`).
5. Verify with `just ci`, `just portable`, and `admin/ctgrind unit --release` (confirming the number of secret-marked unit tests executed under Valgrind does not drop unexpectedly).

## Required

- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - avoids `TESTING.md` churn when deleting redundant tests
