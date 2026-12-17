# [S] Fix s390x ctgrind uninitialised-value jump in high::asn1::tests::test_any

## Goal

Diagnose the origin of Valgrind's uninitialised-value jump in `high::asn1::tests::test_any` on `s390x` and resolve it cleanly so the `portable-targets (s390x, 3/4)` ctgrind partition passes without suppressions.

## Plan

In `ctgrind.yml` [run 49910878639](https://github.com/kixel-ai/rind/actions/runs/49910878639), `portable-targets (s390x, 3/4)` passed 126 of 127 tests and failed only on `rind::high::asn1::tests::test_any` (`Conditional jump or move depends on uninitialised value(s)` inside `test_round_trip::<rind::high::asn1::Any>`).

- Reproduce both the focused `rind::high::asn1::tests::test_any` test and the full `s390x` `3/4` partition in `nix develop .#ctgrind-s390x` on `main` with `--track-origins=yes` and disassembly to identify the exact source of the uninitialised value.
- Determine whether the report reflects a genuine uninitialised read, intentional ctgrind marking, or an s390x Valgrind/LLVM enum-padding false positive (similar to [UPSTREAM.md](/UPSTREAM.md)'s `FlatMap` entry).
- Apply a clean code or test fix without adding Valgrind suppressions and without weakening ASN.1 round-trip assertions or constant-time leak checks.
- If the root cause is an upstream Valgrind or LLVM bug, add an entry with exact reproduction steps and workaround details to `UPSTREAM.md`.
- Verify both the focused `test_any` test and the full `portable-targets (s390x, 3/4)` ctgrind partition pass cleanly.

## Hosts

- linux - requires `nix develop .#ctgrind-s390x` (Linux-only qemu-s390x and cross-built Valgrind)

## Closes

- [#2186](https://github.com/kixel-ai/rind/issues/2186)
