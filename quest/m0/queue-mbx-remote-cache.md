# [S] Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml

## Goal

`.github/workflows/queue-build.yml` inherits the self-hosted runner's remote `mbx` cache and host-installed `mbx` binary on x86_64 `Build` (instead of setting `backend: local` and pinning `version: 2.0.0`), and configures `mbx` (queue guard, runner remote-cache inheritance, version-stamp private-state cleanup, and `mbx setup --yes` Cargo shim assertion) on `Build aarch64 Linux` (`public-linux-arm64`), eliminating cold builds and remote cache misses across both merge-queue jobs.

Non-goals: changing merge-queue runner groups, changing `CHECK_QUEUE=1` test scope, or modifying hosted nightly/dispatched workflows.

## Plan

Verified state on `main` (`.github/workflows/queue-build.yml`):

- `build` (lines 73-77) invokes `jdx/mr-boxington-action` with `version: 2.0.0` and `backend: local`, overriding the self-hosted runner slot's configured remote `mbx` cache and pinning a fixed version instead of inheriting the runner's `mbx` binary (mirroring the fixes in [moq-dev/moq#11255](https://github.com/moq-dev/moq/pull/11255), [moq-dev/moq#11203](https://github.com/moq-dev/moq/pull/11203), and [kixel-ai/rust2#1564](https://github.com/kixel-ai/rust2/pull/1564)).
- `linux-aarch64` (`Build aarch64 Linux`, lines 119-141) has no `mbx` setup at all (no `Require main's merge queue` guard, no `mbx` activation, no version-stamp private-state cleanup, and no `mbx setup --yes` Cargo shim check), even though `flake.nix:620-635` already carries the `mbx-shim` hook to place the shim ahead of the dev shell's toolchain once installed.

Implementation guidance:

- In `build`: stop setting `backend: local` so `mbx` inherits the self-hosted runner slot's global remote cache config, and unpin `version: 2.0.0` so the job uses the runner's installed `mbx` (keeping the version >= 1.31.0 floor check, `Require main's merge queue` guard, version-stamp `mbx clean --under "$RUNNER_WORKSPACE"`, and `mbx setup --yes` executable-shim assertion). Match the exact self-hosted runner pattern landed in [moq-dev/moq#11255](https://github.com/moq-dev/moq/pull/11255) and [kixel-ai/rust2#1564](https://github.com/kixel-ai/rust2/pull/1564).
- In `linux-aarch64`: add the same `Require main's merge queue` guard, runner `mbx` and remote-cache inheritance, per-workspace version-stamp private-state cleanup, and `mbx setup --yes` Cargo shim assertion before `nix develop --command quest gate just ci "$BASE"`. Confirm `public-linux-arm64` (configured in `kixel-ai/dotfiles`'s `mini/`) already installs `mbx` and remote cache config; if any runner-side config is missing there, file a follow-up in `kixel-ai/dotfiles`.
- After landing on `main`, inspect merge-group logs for both `Build` and `Build aarch64 Linux` to verify remote `mbx` cache hits and wall-time/write reductions (coordinating with [queue-warm-measure](/quest/m0/queue-warm-measure.md)).

## Related

- [Measure the merge queue's writes once it builds through mbx](/quest/m0/queue-warm-measure.md) - measures `Build` disk writes after switching to `mbx`
- [rind's dev shell builds through the shared compile cache](/quest/m2/mbx-dev-shell.md) - local `mbx` dev-shell shim follow-up
- [CI stops making PRs wait](/quest/m0/ci-speed/README.md) - broader CI velocity epic
