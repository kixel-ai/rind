# [M] Make low::abi inventory recursive and route VG/AVX-IFMA roots through asm_call!

## Goal

Make `rind/src/low/abi_inventory.rs` recursively scan `rind/src/low/{x86_64,aarch64,arm}/` (covering all 348 `vg/` and `avx_ifma/` naked assembly files), ban direct calls to imported VG/AVX-IFMA entry points outside `asm_call!`, and route all 30+ direct VG FFI calls (`p256_vg`, `p384_vg`, `mlkem768_vg`, `hmac_vg`, `pbkdf2_vg` across x86_64 and aarch64) through `asm_call!` with ABI canary tests so no Rust-callable assembly routine can silently bypass register/flag/stack preservation checks.

Non-goals: adding ABI canary tests for internal asm-only helpers reached solely through `sym` operands from another assembly routine, or altering VG assembly code or Lean FFI bridges.

## Plan

Culprit PR: [kixel-ai/rind#2045](https://github.com/kixel-ai/rind/pull/2045) extracted `abi_inventory.rs` using non-recursive `std::fs::read_dir(low.join(arch))`, silently skipping `vg/` and `avx_ifma/` subdirectories. As a result, `every_routine_has_a_harness_call` never saw the 348 VG/AVX-IFMA naked assembly files, and eight Rust wrapper modules (`x86_64/{p256_vg,p384_vg,mlkem768_vg,hmac_vg}.rs` and `aarch64/{p256_vg,p384_vg,mlkem768_vg,pbkdf2_vg}.rs`) invoke VG naked functions directly without `asm_call!` or `abi::call!`.

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ make `abi_inventory.rs` scan subdirectories recursively and route every Rust-called VG/AVX-IFMA root through `asm_call!` (preserving the invariant documented in `rind/src/low/abi.rs` and `docs/audit/overview.md`).

Implementation steps:
1. **Make `abi_inventory.rs` recursive across `low/{x86_64,aarch64,arm}/`**:
   - Walk all `.rs` files recursively under each architecture directory.
   - Collect `sym <name>` references across the entire architecture tree (not only within a single file) so internal VG helpers called exclusively from other VG assembly routines (such as `vg_gf25519_r64_invert` or `vg_aes_ctr32_vaes`) are cleanly recognized as internal callees rather than missing top-level roots, while every Rust-callable public root in `vg/` and `avx_ifma/` must have an `asm_call!` or `abi::call!` harness call (or an explicit `EXEMPT` entry with rationale).
   - Also reject bare calls to `vg::vg_*::vg_*` / `avx_ifma::vg_*::vg_*` outside `asm_call!` in non-test wrapper modules, so new VG wrappers cannot bypass `abi-check`.
   - Add a unit test in `abi_inventory.rs` verifying that a naked function placed in a subdirectory without an `asm_call!`/`call!` fails `every_routine_has_a_harness_call`.
2. **Route all direct VG wrapper calls through `asm_call!` and add ABI canary coverage**:
   - Convert direct VG calls to `asm_call!(unsafe extern "sysv64" ...)` / `asm_call!(unsafe extern "C" ...)` in:
     - `rind/src/low/x86_64/p256_vg.rs` (`vg_ec_p256_public_key_adx`, `vg_ecdh_p256_{adx,ifma}`, `vg_ecdsa_p256_verify_{adx,ifma}`)
     - `rind/src/low/x86_64/p384_vg.rs` (`vg_ec_p384_public_key{,_avx2}`, `vg_ecdsa_p384_verify_avx2`)
     - `rind/src/low/x86_64/mlkem768_vg.rs` (`vg_mlkem768_check_ek{,_avx2}`, `vg_mlkem768_encaps{,_avx,_avx2,_avx512}`, `vg_mlkem768_encaps_h{,_avx,_avx2,_avx512}`, `vg_mlkem768_keygen_avx512`, `vg_mlkem768_decaps_avx512`)
     - `rind/src/low/x86_64/hmac_vg.rs` (`vg_hmac_sha{384,512}_init_avx512`)
     - `rind/src/low/aarch64/p256_vg.rs` (`vg_ec_p256_public_key`, `vg_ecdh_p256`, `vg_ecdsa_p256_verify`)
     - `rind/src/low/aarch64/p384_vg.rs` (`vg_ec_p384_public_key`, `vg_ecdsa_p384_verify`)
     - `rind/src/low/aarch64/mlkem768_vg.rs` (`vg_mlkem768_check_ek`, `vg_mlkem768_encaps{,_h}_x2_sha3_keccak_sha3`)
     - `rind/src/low/aarch64/pbkdf2_vg.rs` (`vg_pbkdf2_hmac_{sha1_sha2,sha256_sha2,sha384_sha512,sha512_sha512}`)
   - Ensure `admin/vg-bridges` and `admin/assembly-wrapper-bindings` accept the `asm_call!` wrapper form (just as they already do for `curve25519_ifma.rs`, `aes_gcm_vg.rs`, `rsa_ifma.rs`, and `chacha20*.rs`), and verify `abi-check` exercises the wrappers on both x86_64 and aarch64 (plus SDE/qemu where needed).
3. **Validation**:
   - Run `sh/abi-check.sh` on x86_64 and aarch64 (`azure-x64` / `azure-arm`), `admin/vg-bridges --check` / `admin/ledger check`, and `just ci`.

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - touches the Lean FFI bridges over these VG wrappers
