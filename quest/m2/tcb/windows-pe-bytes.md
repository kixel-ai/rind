# [M] Verify emitted Windows PE/COFF bytes and Win64/ARM64 assembly wrappers

## Goal

Extend emitted-bytes verification beyond Linux ELF (`admin/prove-bytes`) and macOS Mach-O (`admin/apple-bytes`) to **Windows PE/COFF** (`x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc`, `VISION.md` North Star #1) so `benchmarks/verified/` and `ALGORITHMS.md` can honestly cover Windows release builds instead of excluding Windows across the board (`benchmarks/verified/README.md:69-74`):

1. **PE/COFF object-byte checker (`admin/pe-bytes`, mirroring `admin/apple-bytes`):** Parse Windows release PE/COFF objects (`.rlib`/`.obj`), verify every proven assembly routine's emitted bytes, relocations, and constant-table references against the proven routine image, and verify Win64/ARM64 calling-convention wrapper clobbers and stack-probe safety (`admin/win64-stack` integration).
2. **Close the Win64 AVX2 SHA-2 divergence (`benchmarks/verified/README.md:72`):** Either verify the Win64 flavor of AVX2 SHA-256 and SHA-512 in Lean (on Kraken, sharing the core round proof with SysV) or unify the Windows wrapper cleanly over the proven core body without reintroducing the `-8(%rsp)` red-zone bug fixed in [PR #3098](https://github.com/kixel-ai/rind/pull/3098).
3. **Fail-closed CI & negative tests:** Wire `admin/pe-bytes` into Windows CI (`build.yml` / `prove.yml`) with negative tests proving a single mutated instruction byte, wrong Win64 callee-saved register clobber (`rsi`/`rdi`/`xmm6..xmm15`), or unverified Win64 symbol fails closed, and update `benchmarks/verified/README.md` and `ALGORITHMS.md` once Windows coverage is active.

Non-goals: reviving native Windows Charon/Aeneas forks (`kixel-ai/charon`, `kixel-ai/aeneas` — permanently cut in `scope-diet`; Lean proofs continue running on Linux and check emitted Windows PE/COFF bytes), or proving Windows drop glue here (tracked in [expand-binary-level-verification](/quest/m4/expand-binary-level-verification.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ add this dedicated `[M]` quest in `m2/tcb/` to fulfill `VISION.md`'s explicit Linux ELF + macOS Mach-O + Windows PE/COFF emitted-bytes commitment without reviving Windows Charon/Aeneas forks.

1. Reuse the structured routine-metadata design from [harden-prove-bytes-win64-stack-and-apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) (`admin/apple-bytes`) rather than prose regexes so `admin/pe-bytes` shares one common routine manifest with ELF and Mach-O.
2. Inventory every assembly routine whose Win64/ARM64 Windows bytes differ from Linux ELF (starting with Win64 AVX2 SHA-256/SHA-512 and any `sysv64` vs Win64 ABI wrappers) and verify that `#[cfg(windows)]` wrappers preserve `rsi`, `rdi`, and `xmm6..xmm15` and respect `admin/win64-stack`.
3. Add negative unit tests (`admin/pe-bytes-test`) mutating emitted bytes, relocations, and Win64 clobbers, wire into CI, and update `benchmarks/verified/README.md` and `ALGORITHMS.md`.

## Hosts

- windows - builds `x86_64-pc-windows-msvc` / `aarch64-pc-windows-msvc` release PE/COFF objects and runs `admin/pe-bytes`
- linux - runs Lean proof checks and `admin/pe-bytes-test` fixtures

## Related

- [Harden prove-bytes clobber checks, win64-stack tracking, and apple-bytes coverage](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) - establishes structured routine metadata and hardened `win64-stack` checks that `admin/pe-bytes` builds on
- [Expand binary-level machine-code verification beyond Linux ELF drop glue](/quest/m4/expand-binary-level-verification.md) - extends release drop-glue proofs to Mach-O and PE/COFF
- [Prove x86_64 SHA-2 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/README.md) - Kraken-grounded SHA-2 proofs that Win64 AVX2 SHA-2 can share
