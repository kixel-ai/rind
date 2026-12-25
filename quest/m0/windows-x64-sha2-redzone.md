# [M] Fix Windows x64 OpenSSL AVX2 SHA-2 red-zone writes and scope unverified Windows PE/COFF

## Goal

Remove the System V `-8(%rsp)` red-zone writes from OpenSSL's x86_64 AVX2 SHA-256 and SHA-512 assembly on Windows x64 (affecting downstream `moq-dev/moq` and `moq-dev/web-transport` Windows releases), add a static no-red-zone check covering every x86_64 assembly file compiled on Windows, and explicitly scope unverified Windows PE/COFF builds out of OS-unqualified proof claims in `benchmarks/verified.toml`, `ALGORITHMS.md`, and `site/`.

Non-goals: building a Windows PE/COFF object-byte equivalence verifier (`admin/pe-bytes`) or Windows drop-glue proofs, or altering the Linux ELF / Apple Mach-O OpenSSL AVX2 assembly or their HOL Light proofs (`proofs/hol-light/x86_64/sha{256,512}_block_data_order_avx2.ml`).

## Plan

Culprit PR: [kixel-ai/rind#353](https://github.com/kixel-ai/rind/pull/353) imported OpenSSL's `elf` flavor of `sha256_block_data_order_avx2` and `sha512_block_data_order_avx2` under `#[cfg(not(target_vendor = "apple"))]`, compiling System V red-zone writes (`movq %rdi, -8(%rsp)` and `pushq {64,128}-8(%rsp); leaq 8(%rsp), %rsp`) on Windows x64, where no red zone exists and async events (APCs, interrupts, ETW) or 4 KiB guard-page crossings below `%rsp` can corrupt stack state or fault.

Decided 2026-12-24 (maintainer, `/quest-plan`):
- ✅ Import OpenSSL's `mingw64` (`extern "win64"`) flavor in `admin/import-openssl` for `#[cfg(target_os = "windows")]` so Windows x64 gets zero `-8(%rsp)` red-zone writes and native Win64 ABI / SEH unwind metadata without touching Linux `.linux.s`, Apple `.apple.s`, or either HOL Light proof (rejected: patching `.linux.s` and updating both HOL Light proofs; disabling OpenSSL AVX2 SHA-2 on Windows x64).
- ✅ Explicitly scope Windows PE/COFF as unverified at the object-byte level in `benchmarks/verified.toml`, `ALGORITHMS.md`, and `site/` and add a static no-red-zone check rather than building a full `admin/pe-bytes` verifier right now (rejected: adding `admin/pe-bytes` in this quest).

Implementation steps:
1. **Import OpenSSL `mingw64` x86_64 flavor**:
   - Extend `admin/import-openssl` to generate a third flavor `("windows", "mingw64")` from `crypto/sha/asm/sha512-x86_64.pl` at the pinned `REV` into `rind/src/low/x86_64/openssl/sha{256,512}_block_data_order_avx2.windows.s`, confirming the generated text has zero negative `%rsp` memory operands and valid Win64 prologue/epilogue and SEH directives (or clean LLVM-assemblable equivalents accepted by `naked_asm!`).
   - Update `rind/src/low/x86_64/sha256.rs` and `rind/src/low/x86_64/sha512.rs` to gate `.linux.s` on `#[cfg(all(not(target_vendor = "apple"), not(target_os = "windows")))]`, add `#[cfg(target_os = "windows")]` `unsafe extern "win64" fn` variants loading `.windows.s`, and route Windows calls through `asm_call!(unsafe extern "win64" ...)`. Keep Linux and Apple builds byte-identical so `admin/prove bytes`, `admin/apple-bytes`, and both HOL Light proofs remain untouched.
   - Update `admin/upstream-licenses.toml` and `admin/regenerate` if needed so nightly regeneration checks the new `.windows.s` files.
2. **Add static Windows x64 no-red-zone gate**:
   - Add a check (in `admin/audit` or a dedicated check run by `just ci` on `rind/src/low/x86_64/**`) that inspects every x86_64 `.s` file and `naked_asm!` routine compiled on Windows (i.e., not gated out by `target_os = "windows"` / `target_vendor = "apple"`) and fails on any negative `%rsp` memory operand (`-[0-9]+(%rsp)` or `[rsp - ...]`) or unprobed `>4 KiB` stack subtraction. Add a negative unit test proving the check rejects `-8(%rsp)`.
3. **Explicitly scope unverified Windows PE/COFF in proof docs and metadata**:
   - Update `benchmarks/verified.toml`'s header rule, `docs/benchmarks.md` / `site/src/lib/verified.ts`, `proofs/docs/trust-base.md`, and `proofs/docs/release-rust.md` to state explicitly that object-byte verification (`admin/prove-bytes`, `admin/apple-bytes`) and release drop-glue proofs cover Linux ELF (and macOS Mach-O where `apple-bytes` checks), never Windows PE/COFF.
4. **Validation**:
   - Run `just ci`, `admin/audit check`, `admin/regenerate` check against the pinned OpenSSL commit, and build & run `rind`'s SHA-256/SHA-512 + `abi-check` tests on `x86_64-pc-windows-msvc` (via the `windows` host per `HOSTS.md`).

## Related

- [Single-source ALGORITHMS.md proof marks from verified.toml](/quest/m1/foundations/algorithms-single-source-marks.md) - eliminates hand-maintained OS/badge drift in `ALGORITHMS.md`
