# [M] Compiled Lean spec-server runs as a differential fuzzer oracle

## Goal

Weekly fuzzing runs compiled Lean specifications from `proofs/Rind/SpecTest/Server.lean` as a differential oracle against `rind` via a long-lived `spec-server` child process per worker with fast length-prefixed framing, cross-checking every spec-tested primitive on arbitrary fuzzer-generated inputs without adding Lean to PR `just ci` or OSS-Fuzz C linking.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ invoke `spec-server` as a long-lived child process per fuzz worker with fast length-prefixed binary framing in a dedicated weekly fuzz job (rejected: linking Lean's compiled C objects in-process via FFI into the Rust fuzz binary, which complicates `fuzz/` builds, sanitizer instrumentation, and OSS-Fuzz packaging; running inside PR `just ci`; dropping).

- **Fast framing in `proofs/Rind/SpecTest/Server.lean`:** Keep the existing JSON mode for `admin/spec-tests` and add a compact binary/length-prefixed request/response framing mode (e.g. `--binary`) so per-input IPC overhead stays small relative to Lean evaluation. Ensure clean EOF/error handling and zero memory growth across long fuzz sessions (explicitly testing 100k+ sequential requests).
- **Differential fuzz targets in `fuzz/`:** Add a `spec_oracle` fuzz target (or per-family targets routed through a shared persistent `SpecServer` handle initialized once per worker) covering every primitive exposed by `Server.lean` (AEAD, hashes, X25519, Ed25519, NIST curves, RSA, ML-KEM, X-Wing, plus RFC 6979/9381/9497/9591 once `/quest/m2/confidence/rfc-spec-tests.md` lands). Because `rind` shares `s2n-bignum`/`mlkem-native`/`mldsa-native` assembly with `aws-lc-rs`, this oracle catches bugs in both `rind` and spec transliterations that `aws-lc-rs` differential fuzzing cannot see.
- **Weekly workflow and docs:** Build `spec-server` once in the weekly fuzz workflow (using the pinned Nix Lean shell) and run the Lean-oracle fuzz pass alongside the existing weekly targets, keeping `just ci` and `fuzz/oss-fuzz/` unaffected. Document the oracle in `TESTING.md` and `AUDIT.md`.

## Related

- [admin/spec-tests covers RFC 6979, RFC 9381, RFC 9497, and RFC 9591](/quest/m2/confidence/rfc-spec-tests.md) - expands the set of specs `Server.lean` serves to this oracle
- [OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) - stays decoupled from Lean runtime linking
