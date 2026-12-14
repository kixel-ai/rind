# [S] Enable local mbx caching for the aarch64 merge queue build

## Goal

Run `Build aarch64 Linux` in `.github/workflows/queue-build.yml` through the `public-linux-arm64` runner's local mbx store and managed targets. Verify reuse across merge groups and bounded disk use.

Keep the runner groups, `CHECK_MODULES=rs`, `CHECK_QUEUE=1`, hosted nightly and dispatched workflows unchanged. The [x86_64 cold-target investigation](https://github.com/kixel-ai/rind/pull/1889) owns diagnosing lost targets between jobs.

## Plan

The maintainer chose runner provisioning before ARM workflow activation on 2026-12-10 in [kixel-ai/rind#1750](https://github.com/kixel-ai/rind/pull/1750). The original goal assumed a shared remote cache on the mini VM.

Decided 2026-12-13 (afk, /quest-afk): propose the provisioned local cache, pending maintainer approval below. The mini VM retired. On `azure-arm`, `kx-arm64` serves `public-linux-arm64` with targets on `/scratch` and a 64 GiB public scheduler memory budget. The deployed slot has `remoteMbx: false`, with no proxy or remote grant (kixel-ai/dotfiles `ci-slot/README.md`, `ci-slot/slots.nix`, `ci-slot/guest.nix` and `mbx/README.md`). Waiting for shared ARM infrastructure would defer local reuse for cross-host hits the slot cannot get today.

1. Verify provisioning in the runner guest before activation. Check `mbx --version` (at least 1.31.0), `mbx doctor --json`, and the effective store and managed-target paths and disk limits. Preserve `MBX_CACHE_DIR`, `MBX_TARGET_ROOT`, `MBX_GC_AUTO=false` and the guest's job-completion `mbx gc` hook (at most once per 15 minutes). Check the guest config and GC output for actual storage bounds, separately from scheduler memory (`ci-slot/package.nix`).
2. Keep the repository and merge-group job guard. Before accessing persistent state, copy `Build`'s check for the `Queue` caller and `refs/heads/gh-readonly-queue/main/`. Use the same pinned `jdx/mr-boxington-action` v1.8.1 with explicit [`backend: local`](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L481-L497). This clears `MBX_REMOTE_URL` and uses the local store. Supply no remote inputs. Omit `version` and verify the action uses the runner binary ([a failed PATH probe falls back to latest](https://github.com/jdx/mr-boxington-action/blob/03efec5a4a796908e6d590288858f9781069173b/src/index.ts#L298-L354)).
3. Mirror `Build`'s per-workspace version stamp and `mbx clean --under "$RUNNER_WORKSPACE"` on version change. Run `mbx setup --yes` and require an executable Cargo shim from `mbx setup --status`. Check that `flake.nix`'s `mbx-shim` puts it before Cargo in the dev shell. Correct the retired VM reference in the workflow comment.
4. Merge groups call the workflow from `main`. After rollout, compare similar ARM Rust builds before and after, including successive jobs on the same slot. Record local hits and misses, wall time, disk writes and store and target sizes across GC. Separately check x86_64 `Build` logs after [the remote rollout](https://github.com/kixel-ai/rind/pull/1885) for remote readiness, remote hits, wall time and disk writes. Keep its `backend: remote` and inherited remote settings intact.

## Waiting

- Maintainer: Should the ARM queue use the deployed local cache now that the mini VM has retired and Azure ARM has no remote grant?
  - Use local mbx (Recommended) - reuse work on the current runner while preserving its isolation and GC policy
  - Wait for shared ARM infrastructure - retain the remote-cache goal and defer activation until the runner has a proxy and grant

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - shared remote cache for release checks
- [Measure CI and the thinner merge gate after ci-speed's changes](/quest/m1/ci-speed.md) - measures PR wait times and merge-gate compute
