# [S] Gate merges on compiling the thumbv6m memcheck program

## Goal

After [kixel-ai/rind#2733](https://github.com/kixel-ai/rind/pull/2733) lands `rind-tests/thumbv6m`, add a Linux compile check (`cargo check -p rind-tests --test thumbv6m --features __ctgrind --target thumbv6m-none-eabi --locked`) in a lightweight Nix shell (libclang, Valgrind headers, and an ARM C compiler — without building patched ARM Valgrind or pulling QEMU) as a `pr`-tier merge-gating task in `quest.toml` (falling back to `nightly` only if measured queue cost is too high), so ordinary edits to `rind` or `rind-tests` cannot break weekly `ctgrind.yml`'s `thumbv6m` job.

Non-goals: running `thumbv6m` under Valgrind or QEMU in PRs or the merge queue (that remains in weekly `ctgrind.yml`), or moving the existing host `__ctgrind` compile checks out of `rs-extended`.

## Plan

Decided 2026-12-24 (`/quest-import` triage of [kixel-ai/rind#2736](https://github.com/kixel-ai/rind/issues/2736)): ✅ add a dedicated `pr`-tier Linux compile-check task in `quest.toml` using a Valgrind-free Nix shell, falling back to `nightly` only if measured merge-queue cost is too high (rejected: placing the check in `rs-extended`, which has `tier = "nightly"` and does not gate merges; reusing `ctgrind-thumbv6m`, which builds patched ARM Valgrind).

Implementation steps:

1. **Lightweight Nix shell (`flake.nix`)**: Add a small Linux dev shell (for example `ctgrind-thumbv6m-check`, sharing the build-only environment with `ctgrind-thumbv6m`) containing `rust-stable.minimal` with the `thumbv6m-none-eabi` target, `LIBCLANG_PATH`, `VALGRIND_INCLUDE = "${pkgs.valgrind.dev}/include"`, and the ARM C compiler (`CC_thumbv6m_none_eabi` with `CFLAGS_thumbv6m_none_eabi = "-march=armv7-a -mfloat-abi=soft -fno-stack-protector"`), without building `cross.valgrind` or pulling `qemu-user`.
2. **Dispatcher and merge-queue task (`quest.toml`, `sh/dispatch.sh`)**:
   - Add a `pr`-tier, `os = ["linux"]` task in `quest.toml` (following `[tests.kani]` and `[tests.esp32s3-poly1305]`, with `cache = true` if inputs are complete) whose `paths` cover `rind-tests/thumbv6m/`, `rind-tests/tests/it/unit/`, `rind-tests/Cargo.toml`, `rind/src/`, `rind/Cargo.toml`, `rind/build.rs`, `Cargo.toml`, `Cargo.lock`, `flake.nix`, and `flake.lock`.
   - Add the matching `check:<task> | task:<task>` handler in `sh/dispatch.sh` running `RUSTC_WORKSPACE_WRAPPER='' RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }--cfg getrandom_backend=\"custom\"" run sh/subshell.sh <shell> -- cargo check -p rind-tests --test thumbv6m --features __ctgrind --target thumbv6m-none-eabi --locked` on Linux.
   - Keep `sh/test-dispatch.sh`, `sh/test_affected.py`, and `CONTRIBUTING.md` aligned with the new task.
3. **Measure and verify**:
   - Measure cold and cached shell-entry + `cargo check` wall time on Linux; if the measured merge-queue cost is too high, downgrade the task to `tier = "nightly"` and record the numbers in the PR's `## Validation`.
   - Verify with a temporary compile error in a `rind-tests/tests/it/unit/high/` file included by `rind-tests/thumbv6m/main.rs` that the task is selected and fails, then revert and run `just check` and `just ci`.

## Waiting

- PR: https://github.com/kixel-ai/rind/pull/2733 - adds `rind-tests/thumbv6m` and the weekly `ctgrind.yml` `thumbv6m` job

## Closes

- [kixel-ai/rind#2736](https://github.com/kixel-ai/rind/issues/2736)

## Related

- [Overhaul ctgrind.yml to cut ~60% runtime and eliminate flakes](/quest/m0/ci-diet/overhaul-ctgrind.md) - weekly `ctgrind.yml` maintenance
