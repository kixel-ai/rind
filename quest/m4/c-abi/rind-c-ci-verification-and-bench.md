# [M] Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks

## Goal

Put `rind-c` under the full scheduled CI, symbolic CT, sanitizer, release-ELF, fuzzing, and benchmarking bar of `rind` core (`AGENTS.md`, `VISION.md`):

- **Symbolic & dynamic CT CI over C callers (`admin/ct-binsec`, `admin/ctgrind`, `admin/ct-vartime`):**
  - Add `admin/ct-binsec` symbolic constant-time harnesses covering `rind-c`'s secret-handling FFI entrypoints (tracing the C-to-Rust wrapper boundary on BINSEC-decodable paths and closing `AGENTS.md`'s `admin/ct-binsec` requirement for new secret-handling paths).
  - Wire `rind-c/tests/ctgrind_c.c` (introduced in Waves 1–2, including its negative `rind_c_planted_leak` test) and `admin/ct-vartime` on release `librind_c.so` into `admin/ctgrind`, `admin/constant_time.py`'s CT coverage manifest (from [ct-pr-and-nightly-gate](/quest/m0/ct-pr-and-nightly-gate.md)), and `.github/workflows/ctgrind.yml`.
- **ASan + UBSan + LSan over C callers:**
  - Compile the `rind-c` C test suites with `clang -fsanitize=address,undefined -fno-omit-frame-pointer` linked against `-Zsanitizer=address` `librind_c` (`ASAN_OPTIONS=detect_leaks=1`), exercising every handle lifecycle (including `key_free` before and after streaming `Sealer`/`Signer`/`Verifier` free), hostile pointers/lengths/overlaps, and error paths with zero leaks, OOB/UAF, or C UB. Wire into `.github/workflows/sanitizers.yml`.
- **Release-ELF drop-zeroing, symbol-allowlist, and header-drift gates:**
  - Add `admin/check-c-abi` wired into `quest.toml` verifying: (a) release-ELF `rind_*_free` and `rind_*_cleanup` drop paths reach `rind`'s verified drop glue / whole-storage zeroing (and `rind-c/tests/zeroing.rs` verifies both unshared frees and `Arc`-shared last-handle wipes in both `stream_free`/`key_free` orders), (b) `librind_c.so` exports strictly the `rind_*` symbols declared in `rind.map` and `rind-c/include/rind.h` (`nm -D --defined-only`, zero leaked Rust/std symbols), (c) `rind-c/include/rind.h` matches generator output with zero drift, and (d) C99 `-Wpedantic -Werror` and C++17 `-Werror` compile cleanly. Include negative self-tests proving an extra leaked symbol or unwiped free fails the check.
- **Fuzzing:**
  - Add `fuzz/fuzzer/rind_c.rs` (wired into `fuzz/Cargo.toml` and `.github/workflows/fuzz.yml`) fuzzing opaque-handle lifecycles, malformed inputs/lengths/overlaps, and differential parity against `rind` core.
- **`swole` head-to-head C-API benchmarks:**
  - Add `rind-c` C-ABI benchmark rows (calling the real `extern "C"` symbols with an FFI barrier so LLVM cannot inline Rust across the C boundary) comparing `rind-c` head-to-head against native `OpenSSL 3.5+`, native `BoringSSL`, and native Rust `rind` across all 13 hot-path primitive families, verifying FFI overhead stays bounded to a few nanoseconds with zero hidden heap allocations on pre-keyed hot paths.

All checks, negative tests, and `just ci` pass.

Non-goals: benchmarking or verifying `rind-openssl-provider` and `rind-libcrypto` (each Wave 3 drop-in quest owns its own differential, symbol-allowlist, CT/sanitizer, and `swole` verification), or publishing `librind_c` release artifacts before the drop-in layers settle.

## Plan

1. **Symbolic & scheduled CT CI (`admin/ct-binsec`, `admin/ctgrind`, `admin/ct-vartime`, `.github/workflows/ctgrind.yml`):**
   - Add `ct_binsec_rind_c_*` harnesses tracing `rind-c`'s secret-handling `extern "C"` entrypoints (pointer validation, slice construction, error mapping, key/tag copy, and `OwnedStream` dispatch) under `admin/ct-binsec` (plus a planted-leak negative test proving BINSEC flags a secret branch in FFI glue).
   - Wire `rind-c/tests/ctgrind_c.c` and release `librind_c.so` `admin/ct-vartime` scans into `.github/workflows/ctgrind.yml` and `admin/constant_time.py`'s coverage manifest.
2. **C-caller ASan/UBSan/LSan (`.github/workflows/sanitizers.yml`, `sh/`):**
   - Add a `rind-c` C-caller ASan/UBSan/LSan leg in `.github/workflows/sanitizers.yml` linking `clang -fsanitize=address,undefined` C tests against `-Zsanitizer=address` `librind_c` with `ASAN_OPTIONS=detect_leaks=1` (explicitly checking zero leaks across every handle create/free, `Arc`-shared drop order, and error-return path).
3. **Release-ELF drop zeroing, symbol allowlist, and header/ABI gate (`admin/check-c-abi`, `quest.toml`):**
   - Implement `admin/check-c-abi` inspecting release `librind_c.so` with `llvm-nm`/`llvm-objdump` and reusing `admin/drop-glue`'s ELF inspection conventions to verify: (a) every `rind_*_free`/`_cleanup` symbol wipes handle/storage memory when its owning value (or last `Arc` ref) drops, (b) exact `nm -D` symbol allowlist against `rind.map`/`rind.h`, (c) `cbindgen` header-drift check, and (d) C99/C++17 strict-compile check, with negative self-tests for an extra exported symbol and an unwiped free. Wire into `quest.toml` for diffs touching `rind-c/`.
4. **Fuzzing & `swole` C-API benchmarks (`fuzz/`, `rind-bench/`, `rind-bench-boring/`):**
   - Add `fuzz/fuzzer/rind_c.rs` and verify a short smoke run (`cargo fuzz run` or deterministic seed corpus test).
   - Add paired `swole` benchmark targets calling `rind-c` through its `extern "C"` ABI beside `rind`, `OpenSSL 3.5+`, and `BoringSSL` on AES-GCM (64 B, 1350 B, 16 KiB), ChaCha20-Poly1305, QUIC HP, SHA-256/512/SHA3-256, HMAC, HKDF, X25519, P-256/384/521 ECDH/ECDSA, Ed25519, RSA-2048 sign/verify/OAEP, ML-KEM-768, ML-DSA-65, and HPKE; record measured deltas against native Rust `rind`, OpenSSL, and BoringSSL in the PR body.

## Hosts

- linux - runs `admin/ct-binsec`, Valgrind `ctgrind`, `clang` ASan/UBSan, ELF symbol/`ct-vartime`/drop checks, and `swole` benchmarks (`azure-x64` and `azure-arm`)

## Required

- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - completes the full `rind-c` surface being verified and benchmarked

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic specifying the C-ABI verification and benchmark bar
- [Promote deterministic CT checks and secret-path coverage off weekly-only](/quest/m0/ct-pr-and-nightly-gate.md) - coordinates CT manifest and nightly `ctgrind`/`ct-binsec` CI
- [Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c](/quest/m4/c-abi/openssl-3-provider.md) - parallel Wave 3 OpenSSL 3 provider
- [Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c](/quest/m4/c-abi/boringssl-libcrypto-dropin.md) - parallel Wave 3 BoringSSL drop-in
