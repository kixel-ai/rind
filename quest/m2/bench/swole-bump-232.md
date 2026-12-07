# [XS] Bump swole past #232 and drop aws-lc sim env workarounds

## Goal

`flake.nix` and `rind-bench/Cargo.toml` pin `swole` past [kixel-ai/swole#232](https://github.com/kixel-ai/swole/pull/232) and the `bench` dev shell in `flake.nix` no longer sets `OPENSSL_ia32cap` or `AWS_LC_SYS_NO_JITTER_ENTROPY`, with both `swole sim` determinism and native benchmarks verified from a clean shell.

Non-goals: re-collecting the full host benchmark report or changing native runtime environments.

## Plan

[kixel-ai/swole#232](https://github.com/kixel-ai/swole/pull/232) (merged `2026-12-07T05:01:23Z` as `80e06eb967c0a7833a9a289ebac687eb301f1b91`) handles aws-lc's hardware entropy inside `swole sim` by patching `rdtsc`/`rdtscp`/`rdrand`/`rdseed` to `ud2` in a per-job copy of the benchmark executable (emulating them during setup) and setting `OPENSSL_ia32cap=~0x4000000000000000` on every Valgrind job. Once `swole` moves past `#232`, `swole sim` fails if `OPENSSL_ia32cap` is already set in the environment, and `AWS_LC_SYS_NO_JITTER_ENTROPY` is no longer needed.

- Update the pinned commit hash in both `flake.nix:25` (`swole.url`) and `rind-bench/Cargo.toml:64` together to `80e06eb967c0a7833a9a289ebac687eb301f1b91` (or newer on `kixel-ai/swole`'s `main`), then re-lock `flake.lock` and `Cargo.lock` so the dev shell and benchmark harness move together.
- Remove `env.AWS_LC_SYS_NO_JITTER_ENTROPY = "1";` and `env.OPENSSL_ia32cap = "~0x4000000000000000";` (and their explanatory comment) from the `bench` dev shell in `flake.nix`, keeping `VALGRIND_BUG_494162`.
- Verify from a clean `nix develop .#bench` shell that `swole sim` runs cleanly and repeats deterministically (checking representative `mlkem` and `rustls` rows across fresh runs) and that a native benchmark run (`nix run .#swole -- bench`) works without simulated setup overrides leaking into it. Compare pre- and post-bump `sim` instruction counts and note any expected counter shift from re-enabling jitter entropy setup.

## Closes

- [#1627](https://github.com/kixel-ai/rind/issues/1627)
