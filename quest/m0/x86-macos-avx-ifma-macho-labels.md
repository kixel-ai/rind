# [S] Fix x86_64 avx_ifma Mach-O .L label atomization and check x86_64 Apple builds

## Goal

Eliminate the 5,908 ELF `.L` labels emitted into Mach-O objects by `rind/src/low/x86_64/avx_ifma/*.rs` (which split naked functions into single-instruction Mach-O atoms vulnerable to `ld64 -dead_strip` stripping or reordering on `x86_64-apple-darwin` and `x86_64-apple-ios`), cover `avx_ifma` and non-private `.L*` Mach-O symbols in `admin/apple-bytes`, and reconcile `docs/platforms.md` with CI's actual `x86_64` Apple build coverage.

Non-goals: adding an Intel macOS execution runner, altering the Linux ELF machine bytes of `avx_ifma` or its Lean simulation proof in `proofs/verified-garbage/AvxIfma/`, or porting `admin/apple-bytes` to Windows PE/COFF.

## Plan

Root causes:
1. `admin/avx-ifma/convert.py:298-303` emits `.L<name>_<offset>:` before **every instruction** across all four generated modules (`rind/src/low/x86_64/avx_ifma/{vg_ed25519_verify_avx2_ifma,vg_ed25519_verify_equation_ifma,vg_x25519_exchange_ifma,vg_x25519_ifma}.rs`: 125 + 4,685 + 120 + 978 = 5,908 `.L` definitions), compiled unconditionally on all `x86_64` targets including `target_vendor = "apple"`. On Mach-O, temporary/private labels start with `L` (no leading dot), not `.L`. Under `MH_SUBSECTIONS_VIA_SYMBOLS`, each `.L*` label becomes a non-private symbol splitting the naked function into thousands of separate linker atoms that `ld64 -dead_strip` can strip or reorder.
2. `admin/apple-bytes:172` collects VG routines with `^rind::low::{arch}::vg::(\w+::)?vg_\w+$`, skipping `rind::low::x86_64::avx_ifma::*` entirely, and `extent()` (`admin/apple-bytes:362-383`) does not flag interior `.L*` labels inside Mach-O text sections.
3. `docs/platforms.md:8-9` states that CI builds for the `x86_64` iOS simulator (`x86_64-apple-ios`), while `.github/workflows/build.yml:335` only installs and builds `aarch64-apple-ios` and `aarch64-apple-ios-sim`. Neither `x86_64-apple-darwin` nor `x86_64-apple-ios` is linked in CI today.

Implementation steps:
1. **Fix `admin/avx-ifma/convert.py` and regenerate `avx_ifma/*.rs`**:
   - Emit labels only on actual jump targets (`if i in jt:`), eliminating thousands of unused per-instruction labels.
   - Use Mach-O-safe private local labels on Apple targets — either numeric local labels (`1:`/`2:`... if unambiguous across forward/backward jumps, or `#[cfg(not(target_vendor = "apple"))]` with `.L` vs `#[cfg(target_vendor = "apple")]` with `L` matching `admin/import-aws-lc`'s ELF/Mach-O convention) — while keeping emitted Linux ELF bytes identical so `proofs/verified-garbage/AvxIfma/` and `admin/vg-bytes` pass unchanged.
   - Regenerate all four `rind/src/low/x86_64/avx_ifma/*.rs` files with `admin/avx-ifma/generate`.
2. **Audit `.set .Lrk` in `rind/src/low/aarch64/aes.rs` on Mach-O**:
   - Inspect `aarch64-apple-darwin` object symbols (`llvm-nm`) for `rind/src/low/aarch64/aes.rs:461,474,504,520` (`.set .Lrk, ...`); if `.Lrk` appears in the Mach-O symbol table, rename it to a Mach-O-private label (`Lrk` on Apple or a numeric/assembler-local symbol).
3. **Harden `admin/apple-bytes` and `admin/apple-bytes-test`**:
   - Extend `admin/apple-bytes` to cover `rind::low::x86_64::avx_ifma::*` alongside `vg::*`.
   - Reject any `.L*` symbol defined in a checked routine's Mach-O text section on `x86_64-apple-darwin` or `aarch64-apple-darwin` **except** LLVM/rustc's trailing `.Lfunc_end*` markers (which rustc emits at function end and `admin/apple-bytes-test:335` already models). Add unit tests in `admin/apple-bytes-test` verifying both that trailing `.Lfunc_end*` labels continue to pass and that an interior `.L*` label (such as `.Lx25519_0`) fails the check.
4. **Apply the `## Waiting` CI decision and reconcile `docs/platforms.md`**:
   - Update `docs/platforms.md:8-9` (and `.github/workflows/build.yml` per the chosen option) so documented `x86_64` Apple build/link coverage matches CI exactly.
5. **Validation**:
   - Run `admin/apple-bytes check`, `admin/apple-bytes-test`, `admin/prove vg`, `just ci`, and (on macOS) link a release binary/test targeting `x86_64-apple-darwin` with `ld64 -dead_strip`.

## Hosts

- linux - runs `admin/avx-ifma/generate`, `admin/apple-bytes check`, and `admin/prove vg`
- macos - verifies `x86_64-apple-darwin` linking with `ld64 -dead_strip`

## Waiting

- Maintainer: Should CI add an `x86_64` Apple link check on `macos-latest`?
  - Add a `cargo test --no-run` (with `ld64 -dead_strip`) build for `x86_64-apple-darwin` (and optionally `x86_64-apple-ios`) in `.github/workflows/build.yml`'s macOS job and update `docs/platforms.md` to match (Recommended) - catches Mach-O symbol, alignment, and `-dead_strip` regressions on x86_64 Apple using the existing `macos-latest` Xcode SDK with no extra runner
  - Keep `build.yml` `aarch64`-only on macOS/iOS, rely on `admin/apple-bytes` for `x86_64-apple-darwin` object checks, and remove the stale `x86_64` iOS simulator claim from `docs/platforms.md:8-9` - avoids extra macOS runner minutes, at the cost of not exercising `ld64` linking on `x86_64` Apple targets

## Related

- [Fix Windows x64 OpenSSL AVX2 SHA-2 red-zone writes and scope unverified Windows PE/COFF](/quest/m0/windows-x64-sha2-redzone.md) - sibling non-Linux assembly portability and object-verification audit
