# [S] Cache subshell dev environments as a bridge and deduplicate just check

## Goal

Eliminate local host CPU/wait overhead across the inner dev loop (**2,861 `sh/subshell.sh` calls/wk**, and **403 `just check` + 631 `just ci` runs/wk** that duplicate compilation and linting):

1. **Temporary bridge — sound cached `nix print-dev-env` snapshots in `sh/subshell.sh`:** Avoid re-evaluating `flake.nix` + `shellHook` on every `sh/subshell.sh <shell> -- <cmd>` call (2,861/wk) by caching exported dev-shell env scripts under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/dev-shells/<shell>-<hash>.env` keyed on `flake.nix`, `flake.lock`, and **every repository file `flake.nix` reads** (enforced mechanically by a test scanning `flake.nix` for `./` path literals and `readFile`, covering `Cargo.toml`, `Cargo.lock`, `admin/ct-qemu-plugin.c`, `admin/binsec-alias.patch`, `admin/binsec-vreg-zero.patch`, `admin/lake-cache-sync`, `site/package.json`, etc.) plus host system, backed by a Nix GC root (auto-pruned after 14 days) so no store path in a cached env can be garbage-collected while cached. **Deletion trigger:** tracked in [retire-proof-caches-and-caps](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) once paired measurements show no material startup cost across the actual command mix.
2. **Deduplicate `just check` vs `just ci` (`sh/tasks/lib.sh`, `CONTRIBUTING.md`):** Remove `always` from `shell` and `nix` in `sh/tasks/lib.sh:215-216` (so routine Rust edits stop running repo-wide `shellcheck` and `nixfmt` on every `just check`), and update `CONTRIBUTING.md` so callers run `just ci` directly before a PR instead of running `just check` immediately followed by `just ci` (which repeats the same uncached `just check` work inside `quest test`).

Non-goals: adding a lightweight Lean cgroup slot profile in `admin/memory-budget` (dropped 2027-01-01—shrink Lean `.olean`/proof RSS at the root cause instead of adding mixed light/full cgroup slot complexity), relying on a `--fast` skip-replay mode (dropped 2027-01-01), bypassing `quest gate` for heavy builds/proofs, weakening `sh/memory-cap.sh` OOM protection (`24G`/`28G`/`4G` settled by `#3199`), changing `AGENTS.md` or agent skills without maintainer approval, or modifying `kixel-ai/quest` itself.

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit; amended 2027-01-01 by Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ land the `sh/subshell.sh` dev-shell env cache with complete `flake.nix` input hashing + Nix GC roots strictly as a temporary bridge (with deletion trigger in [retire-proof-caches-and-caps](/quest/m0/proof-speed/retire-proof-caches-and-caps.md)), remove `always` / double-run overlap from `just check`, and **drop** the lightweight Lean cgroup slot class and `--fast` references in favor of shrinking Lean RSS at the root cause (rejected: adding mixed light/full Lean cgroup slots in `admin/memory-budget`; partial `flake.nix` cache keys without GC roots).

Implementation steps:
1. **Sound cached `nix print-dev-env` in `sh/subshell.sh`:**
   - Compute a cache key from `flake.nix`, `flake.lock`, every repo file `flake.nix` reads (mechanically verified by a test in `sh/test-subshell.sh` or `sh/test_affected.py` that parses `flake.nix`'s `./...` path references and `readFile` targets), `uname -sm`, and `$subshell`.
   - When populating the cache atomically under an exclusive flock, also register a Nix GC root for the dev shell (`nix build --out-link` / `nix-store --add-root` in the cache dir, pruning entries unused >14 days) so garbage collection cannot break any store path referenced by the cached env; fall back to `nix develop` if the GC root symlink is absent or dangling, in GitHub Actions, or when `RIND_SUBSHELL_NO_CACHE=1`.
   - Preserve `sh/memory-cap.sh` `cap_gate_scope` / `systemd-run --user` wrapping and extend `sh/test-subshell.sh` with cache hit, `admin/ct-qemu-plugin.c` / `Cargo.lock` invalidation, dangling-GC-root fallback, and concurrent-writer tests.
2. **Slim `just check` (`sh/tasks/lib.sh`, `sh/test-dispatch.sh`, `CONTRIBUTING.md`):**
   - Drop `always` from `module shell` and `module nix` in `sh/tasks/lib.sh:215-216` so `sh/affected.py` triggers them only when `sh/`, `justfile`, `.github/workflows/`, or `*.nix` change (matching `quest.toml`).
   - Document in `CONTRIBUTING.md` that `just check` is the fast inner edit loop and `just ci` is a strict superset (no need to run `just check` immediately before `just ci`).
3. **Verify:**
   - Run `sh/test-subshell.sh`, `sh/test-dispatch.sh`, `just check`, and `just ci`, recording before/after `sh/subshell.sh` startup latency in the PR body.

## Hosts

- linux - verifies `sh/memory-cap.sh`, `nix print-dev-env` GC-rooted caching, and `sh/test-subshell.sh`

## Related

- [Retire temporary proof/CI caches, timeout checkpoints, and thread/memory caps once root causes are fast](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) - deletion trigger for the `sh/subshell.sh` env cache based on measured uncached startup, including top-level calls
