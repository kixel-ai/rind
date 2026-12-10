# [S] Enable remote mbx caching on Build aarch64 Linux in queue-build.yml

## Goal

`.github/workflows/queue-build.yml`'s `Build aarch64 Linux` (`public-linux-arm64`) job builds through `mbx` with remote cache inheritance, the `Require main's merge queue` guard, version-stamp private-state cleanup, and the `mbx setup --yes` executable-shim assertion, once `public-linux-arm64` is provisioned with `mbx` in `kixel-ai/dotfiles`.

Non-goals: changing merge-queue runner groups or `CHECK_QUEUE=1` test scope.

## Plan

Split from [queue-mbx-remote-cache](/quest/m1/queue-mbx-remote-cache.md) on 2026-12-10 (`/quest-plan` backlog audit) so x86_64 remote-cache inheritance can land cleanly without waiting on `public-linux-arm64` provisioning.

- `flake.nix:620-635` already carries the `mbx-shim` hook to place the shim ahead of the dev shell's toolchain once `mbx` is installed and configured on `public-linux-arm64`.
- Once `kixel-ai/dotfiles`' `mini/public-linux-arm64-guest.sh` provisions `mbx` on `PATH`, bounded store/target config (`MBX_CACHE_DIR`, `MBX_TARGET_ROOT`, `MBX_GC_AUTO=false`, job-boundary `mbx gc`), and remote-cache settings (`MBX_REMOTE_URL`, `MBX_REMOTE_NAMESPACE`, `MBX_REMOTE_TOKEN_FILE`, `MBX_REMOTE_TRUST_WRITES=true`), add the matching `Require main's merge queue` guard, `jdx/mr-boxington-action` (`backend: remote`, no `version:` pin), per-workspace version-stamp cleanup, and `mbx setup --yes` executable-shim assertion to `linux-aarch64` in `.github/workflows/queue-build.yml`.
- After landing, inspect merge-group logs for `Build aarch64 Linux` to verify `mbx doctor` reports the remote cache ready and wall time / disk writes improve.

## Waiting

- kixel-ai/dotfiles: `mini/public-linux-arm64-guest.sh` provisions `mbx` on `PATH`, bounded cache/target GC, and `MBX_REMOTE_*` settings on `public-linux-arm64`, verified live on `mini-public-linux-arm64` (`mbx --version` and `mbx doctor --json`).

## Required

- [Inherit runner remote mbx cache on x86_64 in queue-build.yml](/quest/m1/queue-mbx-remote-cache.md) - establishes the remote `mbx` workflow pattern in `queue-build.yml`
