# [M] Build rind-c core crate, header generation, and symmetric/hash/KDF C ABI

## Goal

Create the `rind-c` workspace crate (`rlib`, `staticlib`, `cdylib`) implementing the single proven, panic-free `extern "C"` core ABI, deterministic C header generation (`rind-c/include/rind.h`), linker symbol-visibility scripts, and all symmetric, hash, MAC, KDF, QUIC header-protection, constant-time, RNG, and CPU/DIT C APIs:

- **Core FFI foundation (`rind-c/src/ffi.rs`):**
  - `rind_status_t` (`int32_t`, `RIND_OK = 0` + explicit negative codes for every `rind::Error` variant plus `INVALID_ARG`, `BUFFER_TOO_SMALL`, `ALLOC_FAILED`), `rind_status_str(rind_status_t)`, `RIND_C_ABI_{MAJOR,MINOR,PATCH}` + `rind_abi_version(void)`.
  - Audited pointer/length/overlap validators (`(NULL, 0) -> &[]`, `(NULL, >0)` / `len > isize::MAX` / partial overlap -> `RIND_ERR_INVALID_ARG`), zero panics (`#![deny(clippy::panic, clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, clippy::arithmetic_side_effects, clippy::undocumented_unsafe_blocks)]`), `extern "C"` (abort-on-unwind, never `C-unwind`), and audited `OwnedStream<K, S>` (`Arc<K>` + `ManuallyDrop<S<'static>>` dropped strictly before `Arc<K>`) so C callers can never cause use-after-free by freeing a parent key while a streaming handle is live.
  - Linker version scripts (`rind.map` for ELF, exported-symbols list for Mach-O, `.def` for PE) exporting **only** `rind_*` symbols, plus `rind.pc` pkg-config template and generated `rind-c/include/rind.h` compiling cleanly under `cc -std=c99 -Wall -Wextra -Werror -Wpedantic` and `c++ -std=c++17 -Wall -Wextra -Werror`.
- **Utility & CPU/DIT primitives:** `rind_ct_equal`, `rind_rand_fill`, `rind_has_aes_hardware`, and thread-local `rind_dit_enter` / `rind_dit_leave` (wrapping a depth-counted `rind::cpu::Dit` guard).
- **Symmetric, hash, MAC, and KDF primitives (heap `_new`/`_free` + inline stack `_init`/`_cleanup` opaque storage for zero-`malloc` hot paths):**
  - **AEAD:** AES-{128,192,256}-GCM, ChaCha20-Poly1305 (one-shot detached & appended tag, vectored AAD via `rind_slice_t { const uint8_t *ptr; size_t len; }`, in-place `in == out` zero-copy and out-of-place `in != out` via copy+in-place, arbitrary-IV/truncated-tag AES-GCM, streaming `rind_aead_sealer_t` encrypt), and XChaCha20-Poly1305 (`RandomizedNonceKey`).
  - **QUIC HP & bare ciphers / key wrap:** `rind_quic_hp_{new,mask,free}` (AES-128/256, ChaCha20), `rind_aes_ecb_encrypt_block`, streaming `rind_aes_ctr` (32/64/128-bit counter) & `rind_chacha20`, `rind_aes_cbc` (PKCS#7 padded and unpadded, supporting chunked block chaining cleanly), and `rind_aes_kw` / `rind_aes_kwp`.
  - **Digests:** SHA-256, SHA-384, SHA-512, SHA-512/256, SHA3-256, SHA3-384, SHA3-512, plus explicit legacy SHA-1 and MD5 (one-shot + streaming `init`/`update`/`clone`/`fork_final`/`final_reset`/`cleanup`).
  - **HMAC, HKDF, PBKDF2:** HMAC-SHA{256,384,512} (+ legacy SHA-1) one-shot, keyed-reuse, and streaming (`sign`/`verify`/`verify_truncated`); HKDF-SHA{256,384,512} (+ legacy SHA-1) one-shot, extract (raw PRK bytes via HMAC and opaque `rind_hkdf_prk_t`), strict `prk_from_uniform`, legacy arbitrary-length PRK expand, and vectored-info expand; PBKDF2-HMAC-SHA{256,384,512} (+ legacy SHA-1) derive and constant-time verify.

All Rust unit tests, a real C99/C++17 caller test suite (covering valid vectors, hostile pointers/lengths/overlaps, `free(NULL)`, and `key_free`-before-`sealer_free`), header drift check, and `just ci` pass.

Non-goals: asymmetric/PQ/HPKE C APIs (owned by [rind-c-asymmetric-pq](/quest/m4/c-abi/rind-c-asymmetric-pq.md)), OpenSSL 3 provider or BoringSSL drop-in crates, or adding C code to `rind` core.

## Plan

1. **Workspace & `cbindgen` setup (`Cargo.toml`, `flake.nix`, `rind-c/`):**
   - Add `rind-c` to workspace members with `crate-type = ["rlib", "staticlib", "cdylib"]`, `rust-version = "1.90"`, zero proc-macros, depending only on `rind`.
   - Pin `cbindgen` in `flake.nix` (or configure deterministic header generation via `admin/rind-c-header` `--check`/`--fix`) producing `rind-c/include/rind.h` with `#ifdef __cplusplus extern "C"`, `#include <stddef.h>` / `<stdint.h>`, version macros, and opaque typedefs.
   - Add `rind-c/build.rs` wiring platform linker export scripts so `librind_c.{so,dylib,dll}` exports strictly `rind_*`.
2. **Audited FFI boundary & lifecycle primitives (`rind-c/src/{ffi.rs, stream.rs, util.rs}`):**
   - Implement `ffi.rs` (`slice_from_raw`, `slice_from_raw_mut`, `prepare_inout`, `write_out`, `Status` conversion from `rind::Error`) and unit-test every edge case (`NULL` with 0 and >0, `isize::MAX + 1`, partial overlaps in both directions, exact in-place, buffer-too-small size queries).
   - Implement `OwnedStream<K, S>` (`Arc<K>` + `ManuallyDrop<S<'static>>` with drop-order guarantee and Miri-clean provenance) and aligned stack-storage helper macros with compile-time `size_of`/`align_of` assertions and whole-storage zeroing on `_cleanup`.
   - Implement `rind_ct_equal`, `rind_rand_fill`, `rind_has_aes_hardware`, and thread-local `rind_dit_enter`/`rind_dit_leave`.
3. **Symmetric, hash, MAC, and KDF modules (`rind-c/src/{aead.rs, cipher.rs, key_wrap.rs, digest.rs, hmac.rs, hkdf.rs, pbkdf2.rs}`):**
   - Wrap `rind`'s monomorphic 1.0 types directly; keep zero heap allocation on every one-shot and pre-keyed hot path (`seal`/`open`, `quic_hp_mask`, `digest`, `hmac`, `hkdf`, `pbkdf2`) and on stack-storage streaming contexts.
   - For AEAD/cipher open/unwrap failures, guarantee caller output buffers are zeroed (inheriting `rind`'s clear-on-failure) and never write past caller capacity.
   - If [rind-additive-api](/quest/m4/c-abi/rind-additive-api.md) lands before or after this quest, wire `rind_aead_sealer_update_aad` and `rind_gcm_key_clone` cleanly without breaking existing `rind-c` signatures (note: `rind-c` is pre-1.0 until the epic completes).
4. **C99/C++17 caller test suite & validation:**
   - Add a real C test binary (`rind-c/tests/c_symmetric.c` + C++ header compile test) built via `cc` in an integration test and executed against `librind_c.a`, exercising every function, Wycheproof-derived boundary sizes, hostile inputs, `key_free` before `sealer_free`, and wipe-on-free verification via an instrumented allocator test.
   - Verify `just ci` and `sh/powerset.sh` (if `rind-c` exposes optional features such as `ml-dsa` forwarding).

## Hosts

- linux - runs `cbindgen`, ELF linker version-script checks, C99/C++17 caller tests, and `just ci`

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic defining the `rind-c` architecture
- [Add additive rind 1.x API helpers needed for zero-overhead C-ABI wrapping](/quest/m4/c-abi/rind-additive-api.md) - parallel Wave 1 quest adding `rind` 1.x helpers
- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - builds asymmetric/PQ/HPKE C APIs on this scaffold
