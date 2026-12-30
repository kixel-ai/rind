# [M] Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks

## Goal

Put `rind-c` under the same mechanical security, constant-time, drop-zeroing, ABI, and performance bar as `rind` core (`AGENTS.md`, `VISION.md`):

- **Constant time over real C callers (`admin/ctgrind` + `admin/ct-vartime`):**
  - Build a C test harness (`rind-c/tests/ctgrind_c.c`) linked against `--cfg rind_ctgrind` `librind_c.a` that marks keys, seeds, scalars, PRKs, nonces, plaintexts, and private DER secret from C using `<valgrind/memcheck.h>` (`VALGRIND_MAKE_MEM_UNDEFINED`) across all 13 primitive families, plus a negative `planted_leak` C test proving Valgrind catches secret-dependent branches across the C FFI boundary. Wire into `admin/ctgrind` and `.github/workflows/ctgrind.yml`.
  - Scan release `librind_c.so` with `admin/ct-vartime` to verify zero secret-dependent variable-time instructions in exported symbols.
- **ASan + UBSan + LSan over C callers:**
  - Compile the `rind-c` C test suites with `clang -fsanitize=address,undefined -fno-omit-frame-pointer` linked against `-Zsanitizer=address` `librind_c`, exercising every handle lifecycle (including `key_free` while a streaming `Sealer`/`Signer`/`Verifier` is live), hostile pointers/lengths/overlaps, and error paths with zero leaks, OOB/UAF, or C UB. Wire into `.github/workflows/sanitizers.yml`.
- **Release-ELF drop-zeroing, symbol-allowlist, and header-drift gates:**
  - Verify dynamically (custom allocator hook matching `rind-tests/tests/zeroing.rs`) and at the release-ELF level (extending `admin/drop-manifest` / `admin/drop-glue` or a sibling `admin/check-c-abi` gate wired into `quest.toml`) that every `rind_*_free` and `rind_*_cleanup` symbol wipes handle and opaque-storage memory completely before deallocating/returning.
  - Enforce an exact `nm -D --defined-only` / `llvm-nm` symbol allowlist on `librind_c.so` (zero leaked Rust/std symbols), panic-freedom check, and `cbindgen` header-drift + C99/C11/C++17 strict-compile check in `just ci`.
- **Fuzzing:**
  - Add `fuzz/fuzzer/rind_c.rs` (wired into `fuzz/Cargo.toml` and `.github/workflows/fuzz.yml`) fuzzing opaque-handle lifecycles, malformed inputs/lengths/overlaps, and differential parity against `rind` core.
- **`swole` head-to-head C-API benchmarks:**
  - Add `rind-c` C-ABI benchmark rows (calling the real `extern "C"` symbols with an FFI barrier so LLVM cannot inline Rust across the C boundary) comparing `rind-c` head-to-head against native `OpenSSL 3.5+`, native `BoringSSL`, and native Rust `rind` across all 13 hot-path primitive families, verifying FFI overhead stays bounded to a few nanoseconds with zero hidden heap allocations on pre-keyed hot paths.

All checks, negative tests, and `just ci` pass.

Non-goals: benchmarking or verifying `rind-openssl-provider` and `rind-libcrypto` (each Wave 3 drop-in quest owns its own differential, symbol-allowlist, CT/sanitizer, and `swole` verification), or publishing `librind_c` release artifacts before the drop-in layers settle.

## Plan

1. **C-caller `admin/ctgrind` and `admin/ct-vartime` (`rind-c/tests/ctgrind_c.c`, `admin/ctgrind`, `.github/workflows/ctgrind.yml`):**
   - Compile `ctgrind_c.c` against `librind_c.a` built with `--cfg rind_ctgrind` (preserving line tables for Valgrind stack traces) and cover every secret-handling `rind_*` entrypoint plus a `rind_c_planted_leak` negative test that must exit with memcheck code `99`.
   - Extend `admin/ct-vartime` to inspect `librind_c.so` release symbols.
2. **C-caller ASan/UBSan/LSan (`sanitizers.yml`, `sh/`):**
   - Add a `rind-c` C-caller ASan/UBSan leg in `.github/workflows/sanitizers.yml` linking `clang -fsanitize=address,undefined` C tests against `-Zsanitizer=address` `librind_c` with `ASAN_OPTIONS=detect_leaks=1` (explicitly checking zero leaks across every handle create/free and error-return path!).
3. **Release-ELF drop zeroing, symbol allowlist, and header/ABI gate (`admin/check-c-abi`, `quest.toml`):**
   - Add a dynamic zeroing test (`rind-c/tests/zeroing.rs`, matching `rind-tests/tests/zeroing.rs`'s `HeapCheck` allocator hook) checking every `rind_*_free` and `rind_*_cleanup` zeroes every byte of the freed heap block and inline storage buffer.
   - Add `admin/check-c-abi` verifying: (a) release-ELF `rind_*_free`/`_cleanup` drop paths match `rind`'s verified drop glue / zeroing routines, (b) `librind_c.so` exports strictly the symbols declared in `rind.map` and `rind-c/include/rind.h`, (c) `rind-c/include/rind.h` matches generator output with zero drift, and (d) C99 `-Wpedantic -Werror` and C++17 `-Werror` compile cleanly. Include negative self-tests proving an extra leaked symbol or unwiped free fails the check. Wire into `quest.toml` for diffs touching `rind-c/`.
4. **Fuzzing & `swole` C-API benchmarks (`fuzz/`, `rind-bench/`, `rind-bench-boring/`):**
   - Add `fuzz/fuzzer/rind_c.rs` and verify a short smoke run (`cargo fuzz run` or deterministic seed corpus test).
   - Add paired `swole` benchmark targets calling `rind-c` through its `extern "C"` ABI beside `rind`, `OpenSSL 3.5+`, and `BoringSSL` on AES-GCM (64 B, 1350 B, 16 KiB), ChaCha20-Poly1305, QUIC HP, SHA-256/512/SHA3-256, HMAC, HKDF, X25519, P-256/384/521 ECDH/ECDSA, Ed25519, RSA-2048 sign/verify/OAEP, ML-KEM-768, ML-DSA-65, and HPKE; record measured deltas against native Rust `rind`, OpenSSL, and BoringSSL in the PR body.

## Hosts

- linux - runs Valgrind `ctgrind`, `clang` ASan/UBSan, ELF symbol/`ct-vartime`/drop checks, and `swole` benchmarks (`azure-x64` and `azure-arm`)

## Required

- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - completes the full `rind-c` surface being verified and benchmarked

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic specifying the C-ABI verification and benchmark bar
- [Promote deterministic CT checks and secret-path coverage off weekly-only](/quest/m0/ct-pr-and-nightly-gate.md) - coordinates CT manifest and nightly `ctgrind` CI
- [Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c](/quest/m4/c-abi/openssl-3-provider.md) - parallel Wave 3 OpenSSL 3 provider
- [Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c](/quest/m4/c-abi/boringssl-libcrypto-dropin.md) - parallel Wave 3 BoringSSL drop-in
