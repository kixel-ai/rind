# [S] Cache subshell dev environments, add measured light Lean slots, and deduplicate just check

## Goal

Eliminate local host CPU/wait overhead across the inner dev loop (**218.4h/wk gate wait**, **2,861 cold `sh/subshell.sh` calls/wk**, and **403 `just check` + 631 `just ci` runs/wk** that duplicate compilation and linting):

1. **Sound cached `nix print-dev-env` snapshots in `sh/subshell.sh`:** Avoid re-evaluating `flake.nix` + `shellHook` on every `sh/subshell.sh <shell> -- <cmd>` call (2,861/wk) by caching exported dev-shell env scripts under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/dev-shells/<shell>-<hash>.env` keyed on `flake.nix`, `flake.lock`, and **every repository file `flake.nix` reads** (enforced mechanically by a test scanning `flake.nix` for `./` path literals and `readFile`, covering `Cargo.toml`, `Cargo.lock`, `admin/ct-qemu-plugin.c`, `admin/binsec-alias.patch`, `admin/binsec-vreg-zero.patch`, `admin/lake-cache-sync`, `site/package.json`, etc.) plus host system, backed by a Nix GC root (auto-pruned after 14 days) so no store path in a cached env can be garbage-collected while cached.
2. **Add a measured lightweight Lean slot class (`admin/memory-budget`, `admin/prove_lib/host.py`):** Today `admin/memory-budget:148-150` reserves **`SLOT_RAM = 32 GiB`, `SLOT_CPUS = 8`** for every Lean run, including tiny single-module builds (`just prove lean Rind.X86_64.Foo` without `--replay`), creating artificial serialization and 64.4h/wk of `subshell.sh` queue wait on shared hosts. Measure actual anonymous peak RSS per run class first on `azure-x64`, and admit **only** run classes proven to fit comfortably inside a smaller cap (e.g., bounded single-module builds without `--replay`, never blanket full-fanout `--changed --fast` edits such as `rind/src/low/mod.rs` whose real anonymous peak RSS reaches 10.7–15.6+ GiB).
3. **Deduplicate `just check` vs `just ci` (`sh/tasks/lib.sh`, `CONTRIBUTING.md`):** Remove `always` from `shell` and `nix` in `sh/tasks/lib.sh:215-216` (so routine Rust edits stop running repo-wide `shellcheck` and `nixfmt` on every `just check`), and update `CONTRIBUTING.md` so callers run `just ci` directly before a PR instead of running `just check` immediately followed by `just ci` (which repeats the same uncached `just check` work inside `quest test`).

Non-goals: bypassing `quest gate` for heavy builds/proofs, weakening `sh/memory-cap.sh` OOM protection (`24G`/`28G`/`4G` settled by `#3199`), putting full-fanout `--changed --fast` runs under an under-sized memory cap, changing `AGENTS.md` or agent skills without maintainer approval, or modifying `kixel-ai/quest` itself.

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit): ✅ cache `sh/subshell.sh` dev-shell environments with complete `flake.nix` input hashing + Nix GC roots, gate lightweight Lean slots on measured peak RSS (single-module / bounded-closure runs only), and remove `always` / double-run overlap from `just check` (rejected: partial `flake.nix` cache keys without GC roots; hardcoding `MemoryMax=10G` for unbounded `--changed --fast` runs).

Implementation steps:
1. **Sound cached `nix print-dev-env` in `sh/subshell.sh`:**
   - Compute a cache key from `flake.nix`, `flake.lock`, every repo file `flake.nix` reads (mechanically verified by a test in `sh/test-subshell.sh` or `sh/test_affected.py` that parses `flake.nix`'s `./...` path references and `readFile` targets), `uname -sm`, and `$subshell`.
   - When populating the cache atomically under an exclusive flock, also register a Nix GC root for the dev shell (`nix build --out-link` / `nix-store --add-root` in the cache dir, pruning entries unused >14 days) so garbage collection cannot break any store path referenced by the cached env; fall back to `nix develop` if the GC root symlink is absent or dangling, in GitHub Actions, or when `RIND_SUBSHELL_NO_CACHE=1`.
   - Preserve `sh/memory-cap.sh` `cap_gate_scope` / `systemd-run --user` wrapping and extend `sh/test-subshell.sh` with cache hit, `admin/ct-qemu-plugin.c` / `Cargo.lock` invalidation, dangling-GC-root fallback, and concurrent-writer tests.
2. **Measured lightweight Lean slot class (`admin/memory-budget`, `admin/prove_lib/host.py`, `sh/memory-cap.sh`):**
   - Measure real anonymous peak RSS (`memory.peak` / `anon`) on `azure-x64` for: (a) single-module `just prove lean <Module>` without `--replay`, (b) small single-family `--changed --fast`, and (c) full-fanout `--changed --fast` (e.g., editing `rind/src/low/mod.rs`). Record measurements in the PR body.
   - Add a lightweight slot profile in `admin/memory-budget --lean-slot` sized strictly above the measured peak + headroom (with `refusal()` accounting for exact per-scope `memory.max` growth across mixed light and full slots), and route **only** run classes proven to fit into it (leaving full-fanout `--changed --fast` and all replay runs on the full `24G`/`28G`/`4G` slot).
   - Add unit tests in `admin/memory-budget-test` covering mixed light + full slot admission and RAM-cap refusal.
3. **Slim `just check` (`sh/tasks/lib.sh`, `sh/test-dispatch.sh`, `CONTRIBUTING.md`):**
   - Drop `always` from `module shell` and `module nix` in `sh/tasks/lib.sh:215-216` so `sh/affected.py` triggers them only when `sh/`, `justfile`, `.github/workflows/`, or `*.nix` change (matching `quest.toml`).
   - Document in `CONTRIBUTING.md` that `just check` is the fast inner edit loop and `just ci` is a strict superset (no need to run `just check` immediately before `just ci`).
4. **Verify:**
   - Run `sh/test-subshell.sh`, `sh/test-dispatch.sh`, `admin/memory-budget-test`, `just check`, and `just ci`, recording before/after `sh/subshell.sh` startup latency and measured Lean peak RSS in the PR body.

## Hosts

- linux - verifies `sh/memory-cap.sh`, `admin/memory-budget` cgroup slot tests, `nix print-dev-env` GC-rooted caching, and peak RSS measurements

## Related

- [Cut local just prove lean CPU burn, double-run verdict refreshes, and over-broad fanout](/quest/m0/proof-speed/cut-local-prove-cpu-burn-and-verdict-reruns.md) - adds the `--fast` inner-loop mode whose small-closure vs full-fanout RSS this quest measures
- [Split vartime by backend and trim just ci](/quest/m0/ci-speed/split-vartime-and-cache-pr-tasks.md) - companion `just ci` speedup
