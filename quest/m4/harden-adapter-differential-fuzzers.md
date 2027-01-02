# [S] Harden adapter differential fuzzers and complete rcgen trailing-DER tests

## Goal

Close the fuzzing blind spots, overly broad divergence exemptions, and minor coverage gaps found in the 2027-01-02 audit of [PR #3288](https://github.com/kixel-ai/rind/pull/3288) and [PR #3309](https://github.com/kixel-ai/rind/pull/3309):

1. **`fuzz/fuzzer/ring.rs:144-147, 174-179, 208-217`:** Remove the `if zeros > 0 && field >= 2 { return; }` early return that silently discards **56.25%** of `Rsa::Components` fuzz runs (compare leading-zero private components against `aws_lc_rs` or stripped `ring` instead of skipping), and tighten `wrong_exponent` so it checks the specific `d` mismatch instead of excusing any `rind-ring` refusal that `aws-lc-rs` also rejects for any reason.
2. **`fuzz/fuzzer/jsonwebtoken.rs:89-99, 240-248`:** Add a direct public-key fuzz path so arbitrary and fixture public keys (including a P-256 or P-384 explicit-parameter SPKI fixture, `id-RSASSA-PSS` SPKIs, and small-order Ed25519 keys) reach `verifier_factory` and `rsa_pub_components_from_public_key` without first requiring `sign()` to succeed; move the SPKI explicit-curve helper at `fuzz/fuzzer/keys.rs:1104` into `der.rs` (since `der::explicit_curve` only handles PKCS#8/SEC1, not SPKI `BIT STRING`s) and use it in `refused_public()`.
3. **`fuzz/fuzzer/aws_lc_rs.rs:249-256, 299-302`:** Restrict `(*ours, *theirs) == ("InvalidEncoding", "WrongAlgorithm")` to DSA/DH keys (matching `rind-aws-lc-rs/README.md:109`) so `WrongAlgorithm` regressions on RSA/ECDSA/Ed25519/ML-DSA are not masked, and flip `no_ed25519_key` from fail-open `last_chunk().is_none_or(...)` to fail-closed `is_some_and(...)`.
4. **`fuzz/fuzzer/rcgen.rs:76-82` & `rind-rcgen/tests/it/parity.rs:120-135`:** Fuzz mismatched `PrivateKeyDer` variants (e.g., `PrivateKeyDer::Pkcs8` wrapping PKCS#1 and `PrivateKeyDer::Pkcs1` wrapping PKCS#8) and `KeyPair::try_from(&der)`, and expand `rind-rcgen/tests/it/parity.rs:120-135` to test trailing DER bytes on RSA PKCS#1/PKCS#8 and Ed25519 PKCS#8 (not only P-256).
5. **Cleanup, scope map, docs, and replay headroom:**
   - Fix `fuzz/fuzzer/kx.rs:208` (`ours_algorithm != &ours::X25519` instead of `scalar.len() != 32 || peer.len() != 32`, keeping the intentional double parse at `:20-22` so saved corpora are not reinterpreted), fix the stale compressed-`enc` comment at `fuzz/fuzzer/hpke.rs:384-391`, move the 3× copy-pasted `edited()` helper into `fuzz/fuzzer/edit.rs`, add missing `aws_lc_rs` / `jsonwebtoken` entries to `admin/test-scope.toml`, fix stale Ed25519 v2 and RSA 1024-vs-1017 notes in `rind-aws-lc-rs/README.md:112, 118`, and verify `.github/workflows/fuzz.yml`'s 60-minute sequential replay headroom across all 16 targets (splitting or parallelizing if close to timeout).

Non-goals: adding `id-RSASSA-PSS` SPKI support to `rind-jsonwebtoken` (deferred until real caller demand, since `jsonwebtoken` 12.0.0's PEM loader only accepts `rsaEncryption`), or changing `rind::hpke::EncapsulatedKey::from_bytes`'s documented SEC 1 acceptance policy.

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ keep adapter fuzzer hardening in `m4` (with `rind-rcgen`'s missing RSA/Ed25519 trailing-DER tests folded in) so it does not compete with `m0`/`m1` proof work, while dropping speculative `rind-jsonwebtoken` `id-RSASSA-PSS` support until user demand exists (rejected: placing fuzzer cleanup in `m0`; adding `id-RSASSA-PSS` support to `rind-jsonwebtoken` now).

Implementation steps:

1. **Harden `ring.rs`, `jsonwebtoken.rs`, `aws_lc_rs.rs`, and `rcgen.rs`:**
   - Fix the 56.25% skip and broad `wrong_exponent` fallback in `fuzz/fuzzer/ring.rs`.
   - Add an explicit public-key fuzz arm, a P-256/P-384 explicit-parameter SPKI fixture, and the shared SPKI explicit-curve helper (moved from `fuzz/fuzzer/keys.rs:1104` into `der.rs`) in `fuzz/fuzzer/jsonwebtoken.rs`.
   - Narrow `("InvalidEncoding", "WrongAlgorithm")` to DSA/DH and make `no_ed25519_key` fail-closed in `fuzz/fuzzer/aws_lc_rs.rs`.
   - Fuzz explicit `PrivateKeyDer` variant choices + `KeyPair::try_from` in `fuzz/fuzzer/rcgen.rs`, and add RSA PKCS#1/PKCS#8 + Ed25519 PKCS#8 trailing-DER cases to `rind-rcgen/tests/it/parity.rs`.
2. **Clean up shared helpers, scope map, docs, and replay timing:**
   - Move `Edit::edited` into `fuzz/fuzzer/edit.rs`, fix `fuzz/fuzzer/kx.rs` and `fuzz/fuzzer/hpke.rs:384-391`, update `admin/test-scope.toml` and `rind-aws-lc-rs/README.md:112, 118`, and measure/check `sh/fuzz-batch.sh` replay time across all 16 targets.
3. **Verify:**
   - Run `sh/fuzz-seed.sh` / corpus replay across the modified fuzz targets (`ring`, `jsonwebtoken`, `aws_lc_rs`, `rcgen`, `kx`, `hpke`), `admin/test-scope`, and `just ci`.

## Hosts

- linux - builds and replays `cargo-fuzz` targets and runs `just ci`
