# [M] Prove the AVX2 SHA-2 routines that only Windows runs

## Goal

`admin/pe-bytes` holds rind's Windows PE/COFF builds (`x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc`) to the proven bytes of its Linux one, and their callers to the registers Windows expects kept. Its `UNCHECKED` lists the two routines that differ: AVX2 SHA-256 and SHA-512, where Windows runs OpenSSL's Win64 flavor. Close that, and read the objects Windows ships, so `benchmarks/verified/` and `ALGORITHMS.md` can cover Windows' assembly:

1. **Close the Win64 AVX2 SHA-2 divergence:** Either verify the Win64 flavor of AVX2 SHA-256 and SHA-512 in Lean (on Kraken, sharing the core round proof with SysV) or unify the Windows wrapper cleanly over the proven core body without reintroducing the `-8(%rsp)` red-zone bug fixed in [PR #3098](https://github.com/kixel-ai/rind/pull/3098). Then `UNCHECKED` and `WIN64` are empty.
2. **Check the objects a Windows build ships:** `admin/pe-bytes` cross-compiles the library on Linux, at 16 codegen units. Run its comparison on the objects that the Windows jobs of `build.yml` build, with MSVC's own toolchain, and fail on a difference.
3. **Decide what a Windows mark needs:** the Rust proofs are of the code Charon reads for Linux, so name each `cfg(windows)` path that a marked operation takes before any row covers Windows.

Non-goals: reviving native Windows Charon/Aeneas forks (`kixel-ai/charon`, `kixel-ai/aeneas` — permanently cut in `scope-diet`; Lean proofs continue running on Linux and check emitted Windows PE/COFF bytes), or proving Windows drop glue here (tracked in [expand-binary-level-verification](/quest/m4/expand-binary-level-verification.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ add this dedicated `[M]` quest in `m2/tcb/` to fulfill `VISION.md`'s explicit Linux ELF + macOS Mach-O + Windows PE/COFF emitted-bytes commitment without reviving Windows Charon/Aeneas forks.

1. Compare the two flavors' bytes between their prologues and epilogues. If the rounds match, prove one body and each frame apart.
2. Let `admin/pe-bytes` read a build it did not make, and run it in `build.yml`'s Windows jobs.
3. Empty `UNCHECKED` and `WIN64`, and update `benchmarks/verified/README.md`, `docs/audit/overview.md`, and `ALGORITHMS.md`.

## Hosts

- windows - builds the objects that step 2 reads
- linux - runs the Lean proofs, `admin/pe-bytes`, and `admin/pe-bytes-test`

## Related

- [Expand binary-level machine-code verification beyond Linux ELF drop glue](/quest/m4/expand-binary-level-verification.md) - extends release drop-glue proofs to Mach-O and PE/COFF
- [Prove x86_64 SHA-2 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/README.md) - Kraken-grounded SHA-2 proofs that Win64 AVX2 SHA-2 can share
