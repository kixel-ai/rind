# [S] Enable the remote mbx cache for the aarch64 merge queue build

## Goal

Enable `mbx` on `Build aarch64 Linux` in `.github/workflows/queue-build.yml` once the `public-linux-arm64` runner is provisioned. Inherit the runner's remote cache and keep its local store and managed targets bounded.

**Non-goals** are changing merge-queue runner groups, the `CHECK_QUEUE=1` test scope, or hosted nightly and dispatched workflows.

## Plan

The maintainer settled the order on 2026-12-10 in [kixel-ai/rind#1750](https://github.com/kixel-ai/rind/pull/1750): provision mbx and its cache configuration on `public-linux-arm64` in kixel-ai/dotfiles before enabling the ARM workflow steps.

Once the runner rollout is live, mirror the x86_64 `Build` steps in `linux-aarch64`. Keep the merge-queue guard, the mbx 1.31.0 floor, the version-stamped `mbx clean --under "$RUNNER_WORKSPACE"`, and the executable Cargo shim assertion after `mbx setup --yes`. The existing `mbx-shim` hook puts the shim ahead of each dev shell's toolchain (`flake.nix:626-647,656-657`).

Use the pinned `jdx/mr-boxington-action` v1.8.1 (`03efec5a4a796908e6d590288858f9781069173b`) with explicit `backend: remote`. The [backend defaults to GitHub](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/action.yml#L9-L15), and [local mode clears `MBX_REMOTE_URL`](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L481-L487). Omit `version` to use the runner's `mbx` on PATH, with latest as the fallback if the PATH probe fails ([PATH probe](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L298-L325), [setup](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L327-L354)).

Leave `remote-url`, `server-url`, `namespace`, `token`, `token-file`, `oidc-audience`, `remote-mode`, and its alias `server-mode` unset so the action preserves the runner's `MBX_REMOTE_*` environment ([inputs](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/action.yml#L73-L96), [exports](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/lib.ts#L160-L184)). The action runs [`mbx doctor --json`](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L377-L429). Missing or invalid configuration fails setup, unreachable or unknown status warns and lets the build continue, and ready status logs `Remote cache: ...`.

After the [x86_64 change](https://github.com/kixel-ai/rind/pull/1885) lands, check the next merge-group `Build` logs for remote cache readiness, remote hits, and improvement in build wall time and disk writes. Repeat for `Build aarch64 Linux` after its workflow change lands. Merge groups call the workflow from `main`.

## Waiting

- kixel-ai/dotfiles: Provision `public-linux-arm64` in `mini/public-linux-arm64-guest.sh` with `mbx` on PATH, bounded `MBX_CACHE_DIR` and `MBX_TARGET_ROOT`, `MBX_GC_AUTO=false` with job-boundary `mbx gc`, and `MBX_REMOTE_URL`, `MBX_REMOTE_NAMESPACE`, `MBX_REMOTE_TOKEN_FILE`, and `MBX_REMOTE_TRUST_WRITES=true`. Verify the live runner's environment on `mini-public-linux-arm64` with `mbx --version` and `mbx doctor --json`.

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - settles shared `public` remote `mbx` cache for `rind`
- [Measure CI and the thinner merge gate after ci-speed's changes](/quest/m1/ci-speed.md) - measures PR wait times and merge-gate compute
