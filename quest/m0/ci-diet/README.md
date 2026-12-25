# Cut non-proof scheduled CI minutes in half without losing crypto or CT signal

## Goal

Remove low-signal, flaky, and redundant CI workflows and matrix overlap across `nightly.yml`, `weekly.yml`, `build.yml`, `sanitizers.yml`, `ctgrind.yml`, `fuzz.yml`, `bench.yml`, `x86-cpu.yml`, and PR `abi-check` (~21,000 job-min/mo saved), while extracting the real VG constant-time trace check (alongside `admin/ct-binsec --check`) out of `TESTING.md` so downstream test and fuzz cleanup proceeds cleanly.

Non-goals: weakening Lean proofs, Wycheproof/differential coverage, or deterministic constant-time verification (`ct-vartime`, `ct-binsec`, `ct-sde`, `ct-qemu`, release `ctgrind`); changing public Rust APIs; duplicating [kixel-ai/rind#2761](https://github.com/kixel-ai/rind/issues/2761), [kixel-ai/rind#2762](https://github.com/kixel-ai/rind/issues/2762), or [kixel-ai/rind#2763](https://github.com/kixel-ai/rind/issues/2763).

## Plan

All children except `overhaul-fuzz` are independent and can land in parallel; `overhaul-fuzz` requires [drop-testing-mirror](/quest/m0/ci-diet/drop-testing-mirror.md) so fuzz target consolidation does not churn `TESTING.md`.
