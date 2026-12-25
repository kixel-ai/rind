# [S] Fix check.yml's 7.58 GB cache quota bomb, enable mbx on public-async, and add OIDC to queue-build.yml

## Goal

Reclaim `7.58 GB` (`92.5%`) of the repository's 10 GB GitHub Actions cache quota by stopping `check.yml` from uploading `Swatinem/rust-cache` on `public-async`, enable `mbx` (`jdx/mr-boxington-action`) on `check.yml`'s `public-async` runs, publish `check.yml`'s missing Nix subshells in `quest.toml`, and add `id-token: write` to protected `queue-build.yml` jobs so merge-queue runs populate Kixel Quest's remote task cache.

Non-goals: changing Kixel Quest's batch-vs-per-crate Cargo cache key schema in `kixel-ai/quest` (tracked upstream in [kixel-ai/quest#2466](https://github.com/kixel-ai/quest/issues/2466)); exposing `id-token: write` or write caches to untrusted PR or fork code.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` review): ✅ grant `id-token: write` on `.github/workflows/queue-build.yml` so protected `refs/heads/quest-queue/main/candidate` builds publish remote task passes (matching `MBX_REMOTE_TRUST_WRITES=true` and `kixel-ai/quest`'s `taskCacheTrusted`, and updating `.github/workflows/check.yml:40`'s comment that only scheduled `main` runs record passes) (rejected: keeping `queue-build.yml` read-only).

Observed 30-day empirical baseline (`caches.json`, `task_cache_events`, `51433988491`):
- `v0-rust-Check-check` occupies **`7,577.9 MB` (`92.5%`) of `8.19 GB / 10 GB`** Actions cache quota across 10 generations from `public-async` (`kx-async` already mounts persistent `/var/cache/cargo` in `dotfiles/ci-slot/guest.nix:162`), risking LRU eviction of all 576 proof verdict caches (`53.2 MB`, `0.65%`).
- `check.yml:59-68` explicitly rejects `mbx` on `public-async` even though `kx-async` already runs `remoteMbx = true` with a 500 GiB NVMe `/var/cache/mbx` pool at `MBX_SCHEDULER_PRIORITY=low` (`dotfiles/ci-slot/package.nix:356`), forcing `1,156` cold Rust compilations nightly.
- `check.yml` built `42` Nix derivations cold because `devShells.{ct-vartime,msrv,armv7,aarch64,ctgrind,site}` are missing from `quest.toml:15` `[repo] cache`.
- `queue-build.yml:17-18` omits `id-token: write`, so all `4,183` queue runs/30d (`44,101` lookups) run unauthenticated (`0.03%` hit rate) and never publish passes despite `quest/packages/protocol/src/task-cache.ts:318` explicitly trusting protected `refs/heads/quest-queue/main/candidate`.

Implementation guidance:
1. **Guard `Rust cache` to hosted runners (`.github/workflows/check.yml:86-87`)**:
   - Add `if: runner.environment == 'github-hosted'` on `.github/actions/rust-cache` so `public-async` uses its persistent `/var/cache/cargo` instead of uploading ~758 MB/day into GitHub Actions Cache.
2. **Enable `mbx` on `check.yml`'s `public-async` runs (`.github/workflows/check.yml:59-68`)**:
   - Replace `Reject inherited mbx shim` on `runner.environment != 'github-hosted'` with pinned `jdx/mr-boxington-action@3f106fb3da31d787c9c05b5b3fdb3f9b4ffca0b6` (`backend: remote`), the per-workspace mbx version stamp, and `mbx setup --yes` (matching `.github/workflows/queue-build.yml:93-122`), and include `mbx stats --json` in `check.yml`'s `Cache report` on `public-async` as well as hosted runners.
3. **Cache `check.yml`'s subshells (`quest.toml:15`)**:
   - Add `devShells.ct-vartime`, `devShells.msrv`, `devShells.armv7`, `devShells.aarch64`, `devShells.ctgrind`, and `devShells.site` to `[repo] cache` in `quest.toml` so `nix-cache.yml` publishes them to `nix.kixel.quest` and `check.yml` builds zero Nix derivations cold.
4. **Add `id-token: write` to `.github/workflows/queue-build.yml`**:
   - Grant `permissions: contents: read, id-token: write` on `build` and `linux-aarch64` (both already enforce `refs/heads/quest-queue/main/candidate` via `if:` and `Require main's queue` before checkout, satisfying `ci.md` and `taskCacheTrusted`), and update `.github/workflows/check.yml:40`'s comment so it matches the settled policy. Green candidates will publish remote passes for non-Cargo tasks (`ledger`, `ledger-test`, `prove-test`, `bench-test`, `gh`, `audit`, `license`, `deny`, `vet`, etc.).
   - **Guard against narrowed PR `abi-check` poisoning nightly `check.yml`**: [trim-bench-sde-and-pr-abi](/quest/m0/ci-diet/trim-bench-sde-and-pr-abi.md) narrows queue `abi-check` to `rind --lib` while keeping full `-p rind -p rind-tests` in nightly `check.yml`. Ensure the narrowed PR `abi-check` uses its own task name or distinct cached key (or leave `[tests.abi-check]` `cache = false` until split) before `queue-build.yml` publishes `abi-check` passes, so nightly `check.yml` can never reuse a narrower `rind --lib` pass.
   - Keep `rs`/`rs-extended` per-crate sharing tracked in [kixel-ai/quest#2466](https://github.com/kixel-ai/quest/issues/2466).
5. **Verify**: Run `actionlint`, `zizmor --offline .github`, `just ci`, and verify on `main` that `check.yml` shows `mbx` hits, zero cold Nix builds, zero `v0-rust-Check-check` uploads from `public-async`, and authenticated task-cache uploads from `queue-build.yml`.

## Related

- [Confirm deterministic nightly task cache on main](/quest/m4/cache-deterministic-nightly-tasks.md) - confirms consecutive `check.yml` task-cache hits on `main`
- [kixel-ai/quest#2466](https://github.com/kixel-ai/quest/issues/2466) - upstream fix for per-crate `workspace = "cargo"` remote cache keys
