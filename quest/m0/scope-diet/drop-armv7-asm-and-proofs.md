# [L] Drop armv7 assembly, AArch32 HOL Light proofs, and 32-bit ARM runtime CI

## Goal

Route 32-bit ARM (`armv7`) targets to `rind`'s `portable` backend, rehome the shared Lean proof modules currently living under `proofs/Rind/Armv7/`, delete the entire A32 assembly backend (`rind/src/low/arm/`), the remaining armv7-specific proofs (`proofs/Rind/Armv7/`, `proofs/hol-light/armv7/`, `thirdparty/s2n-bignum/aarch32/`), and all A32-assembly benchmark/ABI/CT tooling, and make 32-bit ARM (`armv7-unknown-linux-gnueabihf`, `armv7-linux-androideabi`, `arm-linux-androideabi`) build-only in `.github/workflows/build.yml` with zero Raspberry Pi (`public-aarch32`) runner dependency — while preserving 32-bit ARM `ctgrind` coverage (`armv6` portable memcheck) and 64-bit `aarch64-linux-android` runtime testing.

Non-goals: dropping `portable` backend testing (`x86_64` with `--cfg rind_portable`, `i686`, `wasm32`), dropping `ctgrind.yml`'s `armv6` portable 32-bit ARM constant-time job (which catches LLVM secret branches in portable A32/ARM code), making 64-bit `aarch64-linux-android` build-only (handled natively in [native-android-aarch64](/quest/m0/ci-diet/native-android-aarch64.md)), removing `x86_64` or `aarch64` assembly or proofs, or removing the `aarch64`/`i686` `ct-qemu` and `ct-sde` instruction tracers.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit):

- ✅ Cut `armv7` assembly and the custom unaudited AArch32 HOL Light model (routing `armv7` to `portable`), delete armv7-specific Lean/HOL Light proofs, and make 32-bit ARM (`armv7`, `armv7-linux-androideabi`, `arm-linux-androideabi`) build-only in `build.yml` rather than waiting on `kixel-ai/dotfiles`'s Raspberry Pi 5 runner (rejected: keeping `armv7` assembly; running portable `armv7` tests on the Raspberry Pi runner).
- Supersedes the retired `quest/m0/ci-diet/native-armv7-and-android-arm.md` and `quest/m5/armv7-bench-pi.md` quests.

Implementation steps:

1. **Prerequisite — rehome shared Lean proof sources out of `proofs/Rind/Armv7/` (preserving 32-bit portable proofs, [#3140](https://github.com/kixel-ai/rind/issues/3140)):**
   - Before deleting `proofs/Rind/Armv7/`, move every shared module referenced outside Armv7 into `proofs/Rind/Portable/` or a neutral namespace—**explicitly preserving the portable backend's 32-bit P-256/P-384/P-521, X25519, and HACL\* Poly1305 proofs** (per [m0/README.md](/quest/m0/README.md) and [#3140](https://github.com/kixel-ai/rind/issues/3140)):
     - All `proofs/copies.toml` sources mapped to `Aarch64`, `Portable`, or `Mcu`/32-bit portable (`CtrBlocks`, `AesGcm`, `GcmBackend`, `Symmetric/TypesExternal`, `Symmetric/FunsExternal`, `X25519Witnesses`, `CtEqual` → `BignumEq`, `GhashNohw`, `Rsa/Borrow`, `Curve25519/{Fiat,FiatScalar,Mont}`, plus the 32-bit NIST curve / X25519 / HACL\* Poly1305 proof modules that `Portable` and `Mcu` share through `copies.toml`).
     - Direct non-Armv7 importers: `HaclPoly1305Buffer` (imported by `proofs/Rind/X86_64/Poly1305Finish.lean:3` and `proofs/Rind/Mcu/Poly1305Radix.lean:2-3`) and `Poly1305Encoding` (imported by `proofs/Rind/Mcu/Poly1305Radix.lean:2-3` and `Mcu/Poly1305Words.lean`).
     - Direct generator inputs read outside those copies: `Armv7/FunsExternal.lean` and `Armv7/Curve25519/FunsExternal.lean` (composed in `proofs/copies.toml` to generate portable Ed25519 bindings).
   - Update `proofs/copies.toml`, `admin/prove_lib/`, `admin/lean-modules`, `admin/lean-reviewed`, `Poly1305Finish.lean`, and `Mcu/Poly1305Radix.lean`.
2. **Rust backend & build routing:**
   - Update `rind/build.rs` so all 32-bit `arm` targets select `rind_backend = "portable"` (removing `rind_backend = "arm"` and the `arm` `libc` dependency in `rind/Cargo.toml`).
   - Remove `low::arm` imports and `cfg(rind_backend = "arm")` arms across `rind/src/low/{mod,abi,aes,chacha,curves,hash,rsa,sha3}.rs` and `rind/src/low/abi/arm.rs`.
   - Delete `rind/src/low/arm/` (~19k LOC).
3. **Armv7 proofs, HOL Light fork, and ledger:**
   - Delete the remaining armv7-only modules in `proofs/Rind/Armv7/`, `proofs/hol-light/armv7/`, `admin/hol-axioms-armv7`, `admin/hol-axioms-armv7.toml`, and `thirdparty/s2n-bignum/aarch32/` (updating `thirdparty/s2n-bignum/RIND.md`).
   - Remove `armv7` translation/check/replay entries from `admin/prove_lib/`, `admin/prove-bytes`, `admin/lean-modules`, `admin/lean-reviewed`, `admin/lean-translations`, `admin/lean_dependencies.py`, `admin/ledger`, `admin/regenerate`, `admin/import-aws-lc`, `admin/import-boringssl`, `admin/import-openssl`, and `benchmarks/verified/`.
   - Note: removing `proofs/hol-light/armv7/sha{256,512}_armv4.ml` unblocks deleting `thirdparty/s2n-bignum/x86/proofs/utils/sha{256,512}_spec.ml` once [x86-sha2-kraken](/quest/m1/foundations/x86-sha2-kraken/README.md) finishes.
4. **CI, Nix shells, scripts, and docs:**
   - Delete `sh/armv7.sh`, `sh/armv7-tiers.sh`, `devShells.armv7`, and A32-assembly-only entries in `flake.nix`, `quest.toml`, `.github/workflows/prove.yml` (`hol-light-armv7`), `.github/workflows/bench.yml` (`armv7` rows), `.github/workflows/ctgrind.yml` (`armv7` and `armv7-qemu` jobs only), and `.github/workflows/fuzz.yml` (`replay-armv7`).
   - **Keep** `.github/workflows/ctgrind.yml`'s `armv6` job, `ctgrind-armv6` in `flake.nix`, and its `UPSTREAM.md` armhf Valgrind entries so 32-bit ARM retains constant-time memcheck coverage on the portable backend.
   - In `.github/workflows/build.yml`, make 32-bit ARM legs (`armv7-unknown-linux-gnueabihf`, `armv7-linux-androideabi`, `arm-linux-androideabi`) build-only (`cargo build --tests` / `cross build --tests`) with no `public-aarch32` runner references, leaving 64-bit `aarch64-linux-android` runtime testing intact for [native-android-aarch64](/quest/m0/ci-diet/native-android-aarch64.md).
   - Update `ALGORITHMS.md`, `docs/platforms.md`, `docs/architecture.md`, `docs/audit/overview.md`, `docs/audit/scope.md`, `proofs/README.md`, `proofs/docs/trust-base.md`, `UPSTREAM.md` (drop AArch32 / armv7-assembly-only entries while keeping armhf Valgrind entries used by `armv6`), and `CONTRIBUTING.md`.
5. **Verify:**
   - Run `just ci`, `just prove lean --changed` (confirming `Aarch64/AesModesLow`, `X86_64/ChaChaSealer`, and all `Portable` proofs still pass), `admin/ledger check`, and verify `cargo build -p rind --target armv7-unknown-linux-gnueabihf` compiles cleanly on the `portable` backend.

## Closes

- [#3140](https://github.com/kixel-ai/rind/issues/3140)
- [#2579](https://github.com/kixel-ai/rind/issues/2579)

## Related

- [Run build.yml's aarch64-linux-android tests natively without QEMU](/quest/m0/ci-diet/native-android-aarch64.md) - finishes [#2878](https://github.com/kixel-ai/rind/issues/2878) for 64-bit AArch64 Android without QEMU
- [Prove x86_64 SHA-2 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/README.md) - no longer needs to keep `sha{256,512}_spec.ml` alive for armv7 HOL Light proofs
- [Run weekly bench.yml on azure-ci and azure-arm](/quest/m5/azure-bench-workflow.md) - no longer shares `bench.yml` with a Raspberry Pi armv7 runner
