# [M] Delete crabgrind and use internal Valgrind client requests

## Goal

Remove `crabgrind` from `rind` (optional `__ctgrind` dependency) and all 9 workspace test/adapter crates by providing Valgrind's 4 client requests (`RUNNING_ON_VALGRIND`, `MAKE_MEM_UNDEFINED`, `MAKE_MEM_DEFINED`, `GET_VBITS`) in an unconditionally compiled, `#[doc(hidden)] pub mod __ctgrind` module on `rind` (with no-op bodies when `feature = "__ctgrind"` is off) for `x86_64`, `aarch64`, and `arm` (including an A32 interworking helper for `thumbv6m`). This eliminates `rind`'s 10 `crabgrind`/`bindgen` `cargo-vet` exemptions in `supply-chain/config.toml` and removes `LIBCLANG_PATH`, `VALGRIND_INCLUDE`, and `pkg-config` from `devShells.ctgrind` and `thumbv6m` shells.

Non-goals: supporting Valgrind client requests on `i686`, `riscv64`, or `s390x` (which [overhaul-ctgrind](/quest/m0/ci-diet/overhaul-ctgrind.md) moves to `admin/ct-qemu`), exposing a stable public API on `rind`, removing `admin/audit:109`'s `bindgen 0.73.2` guard (still needed because `rind-bench-boring` pulls `boring-sys` -> `bindgen 0.73.2`), or changing `libcrux-secrets`'s transitive `crabgrind` in `rind-bench`/`rind-tests` (covered by [trim-workspace-dev-and-bench-deps](/quest/m4/trim-workspace-dev-and-bench-deps.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review): ✅ expose an unconditionally compiled `#[doc(hidden)] pub mod __ctgrind` on `rind` whose bodies are zero-cost no-ops unless `feature = "__ctgrind"` is enabled, implementing Valgrind's 4 client requests for the 3 retained Valgrind architectures (`x86_64`, `aarch64`, `arm`) only (rejected: gating the module itself on `#[cfg(feature = "__ctgrind")]`, which would break ordinary adapter/test builds; supporting all 6 Valgrind architectures; adding a separate unpublished workspace crate that duplicates the asm in `rind`).

Implementation:

1. **Internal Valgrind client-request helper in `rind`**:
   - Always compile `#[doc(hidden)] pub mod __ctgrind` on `rind` (matching `crabgrind` with `default-features = false` so adapter tests and `rind-tests` compile unconditionally in normal `cargo nextest` / `just ci` runs). Gate only the Valgrind trap bodies on `#[cfg(feature = "__ctgrind")]`; when disabled, return `RunningMode::Native` / `Ok(())` as zero-cost inline no-ops.
   - Implement `valgrind_do_client_request` using Valgrind's documented magic no-op instruction sequences for `x86_64`, `aarch64`, and ARM-mode `arm` (`armv6`/`armv7`, via `core::arch::asm!` matching `VALGRIND_DO_CLIENT_REQUEST_EXPR` register clobbers and memory barrier semantics).
   - **Handling `thumbv6m-none-eabi`**: `thumbv6m` compiles Thumbv6-M code (where inline `.code 32` is invalid inside a Thumb function), while `admin/ctgrind thumbv6m` executes the static binary under ARMv7 `qemu-arm` + ARM Valgrind (which requires the 32-bit A32 magic sequence). Emit the `thumbv6m` client request as a separate A32-mode `extern "C"` routine in `global_asm!` callable via Thumb-to-ARM interworking (`bx lr` return) — using `.arch armv7-a` / `.arm`, or literal `.word` encodings for the fixed A32 sequence and `bx lr` if LLVM's Thumbv6-M assembler rejects `.arch armv7-a`/`.arm`. Do not add a `cc` build-dependency on `rind` (which would reintroduce `cc`/`find-msvc-tools` under `[policy.rind]`'s `safe-to-deploy` exemptions).
   - Provide thin wrappers for the 4 used requests: `running_on_valgrind()`, `make_mem_undefined(ptr, len)`, `make_mem_defined(ptr, len)`, and `get_vbits(ptr, vbits_ptr, len)` using Valgrind's fixed ABI request codes (`VG_USERREQ__RUNNING_ON_VALGRIND`, `VG_USERREQ__MAKE_MEM_UNDEFINED`, `VG_USERREQ__MAKE_MEM_DEFINED`, `VG_USERREQ__GET_VBITS`).
2. **Migrate callers and drop `crabgrind`**:
   - Update `rind/src/low/ct.rs`, `rind-tests` (including `rind-tests/thumbv6m`), and all 8 adapter crates (`rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) to call `rind::__ctgrind`.
   - Remove `crabgrind` from all 10 `Cargo.toml` files and prune the 10 `cargo-vet` exemptions (`bindgen`, `bitflags`, `cc`, `clang-sys`, `crabgrind`, `find-msvc-tools`, `libloading`, `log`, `minimal-lexical`, `rustc-hash`) from `supply-chain/config.toml` (only `[policy.rind]` has `criteria = "safe-to-deploy"`, so removing `crabgrind` from `rind` retires all 10 exemptions; verify with `cargo vet`).
3. **Clean up Nix shells**:
   - Remove `pkgs.pkg-config` and `env.LIBCLANG_PATH` from `devShells.ctgrind` (`flake.nix:1152-1162`) and remove `LIBCLANG_PATH`, `VALGRIND_INCLUDE`, and the `CFLAGS_thumbv6m_none_eabi` `crabgrind` C-compiler hack from the cross-Valgrind / `thumbv6m` shells (`flake.nix:271-283`).
   - Keep `admin/audit:109`'s `bindgen 0.73.2` guard (still needed for `boring-sys` in `rind-bench-boring`).
4. **Verify on real Valgrind**:
   - Run `nix develop .#ctgrind --command admin/ctgrind` on host (`x86_64`/`aarch64`), verify a planted secret-dependent branch and `GET_VBITS` tests fail/pass as expected under Valgrind, and verify `armv7`/`armv6` and `nix develop .#ctgrind-thumbv6m --command admin/ctgrind thumbv6m` pass (confirming `runs_under_valgrind` and planted leaks fire on `thumbv6m`).
   - Run `just ci` (including ordinary non-`__ctgrind` adapter and `rind-tests` builds) and `just powerset`.

## Required

- [Overhaul ctgrind.yml to cut ~60% runtime and eliminate flakes](/quest/m0/ci-diet/overhaul-ctgrind.md) - moves `riscv64`, `s390x`, and `i686` off Valgrind onto `admin/ct-qemu` so Valgrind client requests only need `x86_64`, `aarch64`, and `arm` (open PR [kixel-ai/rind#2826](https://github.com/kixel-ai/rind/pull/2826))

## Related

- [Deduplicate flake.lock inputs and trim devShells.default](/quest/m0/ci-speed/dedup-flake-and-trim-default-shell.md) - removes `valgrind` from `devShells.default`
- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - complementary `rind` TCB and `cargo-vet` exemption cut
- [Trim and deduplicate workspace dev, bench, and test dependencies](/quest/m4/trim-workspace-dev-and-bench-deps.md) - drops `libcrux-*`'s stale duplicate `crabgrind 0.3.1` in `rind-bench`
