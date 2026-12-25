# [M] Delete crabgrind and use internal Valgrind client requests

## Goal

Remove `crabgrind` from `rind` (optional `__ctgrind` dependency) and all 9 workspace test/adapter crates by providing Valgrind's 4 client requests (`RUNNING_ON_VALGRIND`, `MAKE_MEM_UNDEFINED`, `MAKE_MEM_DEFINED`, `GET_VBITS`) in an unconditionally compiled, `#[doc(hidden)] pub mod __ctgrind` module on `rind` whose Valgrind trap bodies are gated on `--cfg rind_ctgrind` (matching `rind_portable`, `rind_cpu_disable`, and `rind_loom`) for `x86_64`, `aarch64`, and `arm` (including an A32 interworking helper for `thumbv6m`). Removing `crabgrind` removes the only dependency tying `__ctgrind` to a Cargo feature, so this quest also removes the public `__ctgrind` Cargo feature from `rind` and `rind-tests` and switches `rind`'s `[package.metadata.docs.rs]` to `all-features = true`, eliminating `rind`'s 10 `crabgrind`/`bindgen` `cargo-vet` exemptions in `supply-chain/config.toml` and removing `LIBCLANG_PATH`, `VALGRIND_INCLUDE`, and `pkg-config` from `devShells.ctgrind` and `thumbv6m` shells.

Non-goals: supporting Valgrind client requests on `i686`, `riscv64`, or `s390x` (which [overhaul-ctgrind](/quest/m0/ci-diet/overhaul-ctgrind.md) moves to `admin/ct-qemu`), exposing a stable public API on `rind`, removing `admin/audit:109`'s `bindgen 0.73.2` guard (still needed because `rind-bench-boring` pulls `boring-sys` -> `bindgen 0.73.2`), or changing `libcrux-secrets`'s transitive `crabgrind` in `rind-bench`/`rind-tests` (covered by [trim-workspace-dev-and-bench-deps](/quest/m4/trim-workspace-dev-and-bench-deps.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review and cross-wave reconciliation):
- ✅ Expose an unconditionally compiled `#[doc(hidden)] pub mod __ctgrind` on `rind` whose bodies are zero-cost no-ops unless `cfg(rind_ctgrind)` is set, implementing Valgrind's 4 client requests for the 3 retained Valgrind architectures (`x86_64`, `aarch64`, `arm`) only (rejected: gating the module itself on `#[cfg(rind_ctgrind)]`, which would break ordinary adapter/test builds; supporting all 6 Valgrind architectures; adding a separate unpublished workspace crate that duplicates the asm in `rind`).
- ✅ Move `__ctgrind` off `[features]` onto `--cfg rind_ctgrind` in this quest once `crabgrind` is deleted, rather than deferring `--cfg rind_ctgrind` to `m4/api-cleanup` (Cargo cannot conditionally link an optional crate via `--cfg`, so `__ctgrind` can only leave `[features]` cleanly once `crabgrind` is gone; rejected: keeping `feature = "__ctgrind"` after deleting `crabgrind`; attempting to cfg-gate `crabgrind` in `m4`).

Implementation:

1. **Internal Valgrind client-request helper in `rind`**:
   - Always compile `#[doc(hidden)] pub mod __ctgrind` on `rind` (matching `crabgrind` with `default-features = false` so adapter tests and `rind-tests` compile unconditionally in normal `cargo nextest` / `just ci` runs). Gate only the Valgrind trap bodies on `#[cfg(rind_ctgrind)]`; when disabled, return `RunningMode::Native` / `Ok(())` as zero-cost inline no-ops.
   - Implement `valgrind_do_client_request` using Valgrind's documented magic no-op instruction sequences for `x86_64`, `aarch64`, and ARM-mode `arm` (`armv6`/`armv7`, via `core::arch::asm!` matching `VALGRIND_DO_CLIENT_REQUEST_EXPR` register clobbers and memory barrier semantics).
   - **Handling `thumbv6m-none-eabi`**: `thumbv6m` compiles Thumbv6-M code (where inline `.code 32` is invalid inside a Thumb function), while `admin/ctgrind thumbv6m` executes the static binary under ARMv7 `qemu-arm` + ARM Valgrind (which requires the 32-bit A32 magic sequence). Emit the `thumbv6m` client request as a separate A32-mode `extern "C"` routine in `global_asm!` callable via Thumb-to-ARM interworking (`bx lr` return) — using `.arch armv7-a` / `.arm`, or literal `.word` encodings for the fixed A32 sequence and `bx lr` if LLVM's Thumbv6-M assembler rejects `.arch armv7-a`/`.arm`. Do not add a `cc` build-dependency on `rind` (which would reintroduce `cc`/`find-msvc-tools` under `[policy.rind]`'s `safe-to-deploy` exemptions).
   - Provide thin wrappers for the 4 used requests: `running_on_valgrind()`, `make_mem_undefined(ptr, len)`, `make_mem_defined(ptr, len)`, and `get_vbits(ptr, vbits_ptr, len)` using Valgrind's fixed ABI request codes (`VG_USERREQ__RUNNING_ON_VALGRIND`, `VG_USERREQ__MAKE_MEM_UNDEFINED`, `VG_USERREQ__MAKE_MEM_DEFINED`, `VG_USERREQ__GET_VBITS`).
2. **Migrate callers, drop `crabgrind`, and replace `feature = "__ctgrind"` with `cfg(rind_ctgrind)`**:
   - Update `rind/src/low/ct.rs`, `rind-tests` (including `rind-tests/thumbv6m`), and all 8 adapter crates (`rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) to call `rind::__ctgrind`.
   - Remove `crabgrind` from all 10 `Cargo.toml` files, delete `__ctgrind = ["dep:crabgrind"]` from `rind/Cargo.toml` and `__ctgrind = ["rind/__ctgrind"]` from `rind-tests/Cargo.toml` (replacing `thumbv6m`'s `required-features = ["__ctgrind", "ml-dsa", "slh-dsa"]` with `required-features = ["ml-dsa", "slh-dsa"]` and `#[cfg(rind_ctgrind)]` gating inside `thumbv6m/main.rs`), add `"cfg(rind_ctgrind)"` to `[lints.rust] unexpected_cfgs` (`check-cfg`) in `rind/Cargo.toml` and `rind-tests/Cargo.toml`, and switch `rind/Cargo.toml`'s `[package.metadata.docs.rs]` from `features = ["zeroize"]` to `all-features = true` (since no feature pulls Valgrind inline assembly).
   - Replace every `feature = "__ctgrind"` across `rind/src/**`, `rind-tests/tests/it/unit/{ct.rs,high/signature.rs}`, and `proofs/Rind/X86_64/XWingModel.lean` (if still present; recheck `admin/proof-quotes` / `just prove lean --changed`) with `cfg(rind_ctgrind)`. Update `admin/ctgrind`, `sh/dispatch.sh` (`rs-extended` ctgrind check using `RUSTFLAGS="--cfg rind_ctgrind"`, dropping the `sh/subshell.sh ctgrind` wrapper once `crabgrind`/`bindgen` is gone), and `sh/powerset.sh`.
   - Prune the 10 `cargo-vet` exemptions (`bindgen`, `bitflags`, `cc`, `clang-sys`, `crabgrind`, `find-msvc-tools`, `libloading`, `log`, `minimal-lexical`, `rustc-hash`) from `supply-chain/config.toml` (only `[policy.rind]` has `criteria = "safe-to-deploy"`, so removing `crabgrind` from `rind` retires all 10 exemptions; verify with `cargo vet`).
3. **Clean up Nix shells and docs**:
   - Remove `pkgs.pkg-config` and `env.LIBCLANG_PATH` from `devShells.ctgrind` (`flake.nix:1152-1162`) and remove `LIBCLANG_PATH`, `VALGRIND_INCLUDE`, and the `CFLAGS_thumbv6m_none_eabi` `crabgrind` C-compiler hack from the cross-Valgrind / `thumbv6m` shells (`flake.nix:271-283`).
   - Keep `admin/audit:109`'s `bindgen 0.73.2` guard (still needed for `boring-sys` in `rind-bench-boring`), updating `admin/audit:129` and `UPSTREAM.md` to reference `boring-sys` instead of `crabgrind`/`__ctgrind`.
4. **Verify on real Valgrind**:
   - Run `nix develop .#ctgrind --command admin/ctgrind` on host (`x86_64`/`aarch64`), verify a planted secret-dependent branch and `GET_VBITS` tests fail/pass as expected under Valgrind, and verify `armv7`/`armv6` and `nix develop .#ctgrind-thumbv6m --command admin/ctgrind thumbv6m` pass (confirming `runs_under_valgrind` and planted leaks fire on `thumbv6m`).
   - Run `cargo check -p rind --all-features`, `just ci` (including ordinary non-`rind_ctgrind` adapter and `rind-tests` builds), and `just powerset`.
   - Mark the PR as breaking (`feat!:`) for removing the `__ctgrind` Cargo feature from `rind`.

## Required

- [Overhaul ctgrind.yml to cut ~60% runtime and eliminate flakes](/quest/m0/ci-diet/overhaul-ctgrind.md) - moves `riscv64`, `s390x`, and `i686` off Valgrind onto `admin/ct-qemu` so Valgrind client requests only need `x86_64`, `aarch64`, and `arm` (open PR [kixel-ai/rind#2826](https://github.com/kixel-ai/rind/pull/2826))

## Related

- [Deduplicate flake.lock inputs and trim devShells.default](/quest/m0/ci-speed/dedup-flake-and-trim-default-shell.md) - removes `valgrind` from `devShells.default`
- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - complementary `rind` TCB and `cargo-vet` exemption cut
- [Explicit additive std, alloc, and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - builds on this quest's removal of the `__ctgrind` Cargo feature
- [Trim and deduplicate workspace dev, bench, and test dependencies](/quest/m4/trim-workspace-dev-and-bench-deps.md) - drops `libcrux-*`'s stale duplicate `crabgrind 0.3.1` in `rind-bench`
