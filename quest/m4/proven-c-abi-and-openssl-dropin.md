# [M] Design and scope a proven C ABI (libcrypto / OpenSSL 3 provider / BoringSSL drop-in)

## Goal

Produce the concrete Phase 2 architecture and split implementation quests for displacing `OpenSSL` and `BoringSSL` outside Rust (`VISION.md`) via one thin, panic-free `extern "C"` crate (`rind-c`) backing an OpenSSL 3 provider and BoringSSL `libcrypto` drop-in—auditing `rind`'s pre-1.0/1.0 public API first so C-ABI displacement never forces a `rind` 2.0 break.

Non-goals: reviving the deleted `rind-openssl` crate ([#1821](https://github.com/kixel-ai/rind/pull/1821)) or shipping non-Rust language bindings before hot-tier `✓` and `rind` 1.0 settle, adding C code to `rind` core, or pursuing un-sponsored FIPS 140-3 certification.

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ add an `m4` post-1.0 design quest for a proven C ABI / OpenSSL 3 provider / BoringSSL drop-in so `VISION.md`'s C-displacement North Star has a concrete home gated behind hot-tier verification and 1.0 API stability (rejected: leaving C displacement unscoped in `quest/`).

Design scope (execute as hot-tier `✓` and `rind` 1.0 approach completion):

1. **Pre-1.0/1.0 API sufficiency audit:**
   - Check every OpenSSL 3 EVP provider and BoringSSL `libcrypto` hot-path primitive (AES-GCM, ChaCha20-Poly1305, QUIC HP, SHA-2/3, HMAC, HKDF, X25519, P-256/384/521, Ed25519, RSA, ML-KEM, ML-DSA, HPKE) against `rind`'s monomorphic 1.0 API to identify any missing streaming, in-place, or key-export capability before 1.0 freezes.
2. **Single proven C ABI architecture (`rind-c`):**
   - Design one panic-free `extern "C"` core crate (zero panics across FFI, explicit opaque handle lifecycles with verified drop zeroing, generated C headers, constant-time preservation across the FFI boundary) that both an OpenSSL 3 `OSSL_PROVIDER` shared library and a BoringSSL-compatible `libcrypto` shim—and later Python/Go/Swift bindings—sit on top of.
   - Define the verification plan: differential tests against real `OpenSSL 3.5+` and `BoringSSL`, `admin/ctgrind` + ASan/UBSan over C callers, `swole` C-API benchmarks comparing `rind-c` head-to-head against native `OpenSSL`/`BoringSSL`, and release-ELF drop-zeroing/ABI checks on the exported C symbols.
3. **Split into landable quests:**
   - Replace this design quest with parallel `[S]`/`[M]` implementation quests once the architecture is approved (core `rind-c` symmetric/hash ABI, asymmetric/PQ ABI, OpenSSL 3 provider, BoringSSL `libcrypto` drop-in, and C-caller CI/benchmarks).

## Role

- advice - C-ABI architecture, OpenSSL 3 / BoringSSL compatibility boundary, and 1.0 API gap analysis

## Related

- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - hot-tier `✓` prerequisite before shipping C bindings
- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m4/verify-pre-1-0-api.md) - ensures 1.0 core API supports clean C-ABI wrapping without a 2.0 break
