# [S] Close remaining fuzzing, BINSEC, and audit-doc confidence gaps

## Goal

Post-quantum signing (ML-DSA and SLH-DSA) and OPAQUE's client side (hostile server messages) have differential fuzz targets, aarch64 BINSEC covers AES-GCM and ML-DSA without timing out in scheduled runs, and `AUDIT.md` accurately reflects the landed differential fuzz targets (`spake2plus`, `frost`, `vrf`, `oprf`, `blind_rsa`).

## Plan

- **PQ signing fuzzing (`fuzz/fuzzer/sign.rs` or dedicated PQ sign target)**: `fuzz/fuzzer/verify.rs` and `keys.rs` already fuzz ML-DSA and SLH-DSA verification and key parsing, but `fuzz/fuzzer/sign.rs` only covers Ed25519, ECDSA, and RSA. Add differential fuzzing for ML-DSA-44/65/87 signing (against `aws-lc-rs` and RustCrypto's `ml-dsa`) and SLH-DSA signing (against RustCrypto's `slh-dsa`) over arbitrary seeds, contexts, and messages.
- **OPAQUE client fuzzing (`fuzz/fuzzer/opaque.rs`)**: `opaque.rs` currently fuzzes rind's server against an `opaque-ke` client configured with `Identity` stretching (`fuzz/fuzzer/opaque.rs:33`). Because rind's public OPAQUE client suites run 2 GiB Argon2id (`rind/src/high/opaque.rs:126`) before rejecting a corrupted KE2 MAC (`rind/src/high/opaque.rs:1089`), add the reverse direction using matched cheap/test-only KSF suites (matching the test-only suites in `rind/src/high/opaque/tests.rs:8`) so differential client finish paths against an `opaque-ke` server run at fuzzer speed, while keeping hostile parser/validation checks on `RegistrationResponse`, `CredentialResponse`, and KE2.
- **aarch64 BINSEC timeouts (`AUDIT.md:341-344`)**: Investigate why BINSEC times out on aarch64 AES-GCM and ML-DSA in scheduled runs; split into smaller regions or stub already-proven assembly routines by their Lean leakage contracts so both paths run in scheduled CI.
- **Refresh `AUDIT.md`**: Update lines 329-333, which still state that SPAKE2+ and FROST have no fuzz targets and that ECVRF, OPRF/VOPRF, and Blind RSA only self-compare, even though `fuzz/fuzzer/{spake2plus,frost,vrf,oprf,blind_rsa}.rs` already diff against `pakery-spake2plus`, Zcash's `frost-*`, `akd_core`/`vrf-rfc9381`, `voprf`, and `blind-rsa-signatures`.

## Related

- [OSS-Fuzz runs rind's fuzz targets continuously](/quest/m2/confidence/oss-fuzz.md) - runs the fuzz targets once wired into `fuzz/`
