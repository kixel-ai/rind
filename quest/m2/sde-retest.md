# [S] The SDE workarounds are retested on SDE 10.13.1

## Goal

The flake runs Intel SDE 10.13.1 or later, and each SDE workaround is kept only if it still reproduces there: `sh/fuzz-replay.sh` drops `ASAN_OPTIONS=detect_leaks=0` for the `x86_64-sde` tiers if LeakSanitizer no longer hangs, and `x86-cpu.yml`'s Diamond Rapids job runs the offline ACVP test under `sde -dmr --` as its cargo runner, dropping `RIND_ACVP_WRAPPER_RUNNER`, if SDE no longer aborts `acvptool` on an AMD host. `UPSTREAM.md`'s "LeakSanitizer deadlocks under Intel SDE" and "Intel SDE aborts Go's `acvptool`" entries go, or name the version they were retested on.

## Plan

The flake pins SDE 9.53.0 through `ctz/intel-sde`; SDE 10.13.1 was current on 2026-12-09. Bump the pin (or fetch Intel's release directly, if the mirror lacks it), then rerun each entry's reproduction: a few dozen corpus replays under `sde -dmr` for the leak-check hang, and the offline ACVP test with SDE as the cargo runner on an AMD x86_64 host. If `RIND_ACVP_WRAPPER_RUNNER` loses its only user, remove it from `rind-acvp/tests/offline.rs` and `rind-acvp/README.md` too.

## Hosts

- linux - the flake's `sde` shell is `x86_64-linux` only, and the `acvptool` abort reproduces on AMD x86_64 Linux hosts
