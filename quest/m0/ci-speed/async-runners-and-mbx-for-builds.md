# [S] Warm mbx for the hosted Windows and macOS builds, then split windows-latest

## Goal

`build.yml`'s hosted Windows and macOS jobs hit mbx's shared cache for most compilations, and `windows-latest` runs its `test-fast` and release halves as parallel jobs, to halve its share of the nightly's critical path.

Non-goals: duplicating `ci-diet` matrix moves in [right-size-build-and-sanitizers](/quest/m0/ci-diet/right-size-build-and-sanitizers.md); running untrusted PR/fork code on self-hosted runners.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ wire read-only OIDC `setup-mbx` on hosted Windows/macOS `build.yml` legs and split `windows-latest` debug/release once warm, rather than leaving hosted Windows/macOS cold until `public-windows` lands (rejected: leaving hosted Windows/macOS uncached).

Decided 2026-12-25 ([maintainer](https://github.com/kixel-ai/rind/pull/2848#issuecomment-8072016920)): ✅ `main`'s scheduled nightly writes to the shared cache from these jobs, which then stay read-only everywhere else (rejected: dropping mbx there, or leaving every job read-only with 0 hits).

The wiring and the writer landed. Before the writer, a [dispatch](https://github.com/kixel-ai/rind/actions/runs/51795579557) had 0 hits and downloaded 0 B on all of them.

1. After two scheduled nightlies, confirm hits in the second's `mbx[cache]` lines.
2. Split `windows-latest` into parallel jobs, `test-fast` with `sh/abi-check.sh` and release, overlapping `nextest` setup with the toolchain install where that helps.

## Related

- [Right-size nightly build and sanitizers matrices and drop 32 GiB digest loops](/quest/m0/ci-diet/right-size-build-and-sanitizers.md) - complementary matrix tier split
