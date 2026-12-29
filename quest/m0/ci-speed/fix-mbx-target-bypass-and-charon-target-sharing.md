# [S] Fix mbx target bypasses and seed Charon targets across worktrees

## Goal

Stop proof and check scripts from bypassing `mbx`'s managed `target/` symlink or duplicating hundreds of MiB of unshared Cargo build artifacts per worktree, without introducing cross-worktree Cargo lock contention:

- Fix every script that writes under `target/` before `mbx` initializes it — `admin/prove_lib/extract.py` (`prepare_target`), `sh/tasks/fixtures.sh`, `sh/patch.sh`, `admin/ct-vartime`, `admin/win64-stack` (`sh/tasks/win64-stack.sh`), and `admin/adapter-api` (`sh/tasks/adapters.sh`) — to invoke the `link_target` idiom (`sh/tasks/lib.sh`) before creating subdirectories under `target/`, so fresh worktrees never end up with a plain `target/` directory that disables `mbx` managed targets.
- Move `admin/prove_lib/asm.py` and `admin/apple-bytes` from `--target-dir .tmp/prove/asm` (`291 MiB` unshared outside `target/` per worktree) to `target/prove-asm` under the `mbx`-managed `target` symlink.
- Eliminate cold Charon dependency rebuilds in fresh worktrees (`target/prove-<key>/<target_dir or triple>`, `172 MiB` per worktree across up to 5 target dirs, bypassing `mbx`) by seeding each worktree's own per-target directory from a locked, age-swept cold dependency cache under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/charon-seed/<key>-<lock-hash>/<target_dir or triple>` (via `cp -a --reflink=auto` / hardlink copy) — keeping per-worktree Cargo locks isolated so concurrent agents never serialize on one shared Cargo lock or delete another worktree's live build.

Non-goals: changing `mbx` itself or host `/var/cache/mbx` GC policy (`kixel-ai/dotfiles#1878`), changing `rind` compiler flags or emitted assembly bytes, or skipping Charon/Aeneas translation soundness checks.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `admin/prove_lib/extract.py` (`prepare_target`) only calls `mbx` when `target.is_symlink() and not target.exists()`, then runs `target.mkdir(exist_ok=True)`. Confirmed live on this host: sibling worktree `t3-f208f79b/target` is a plain directory (`drwxr-xr-x`) instead of an `mbx` symlink into `/var/cache/mbx/targets/v1/...`, permanently preventing `mbx` from managing `target/` in that worktree (`sh/tasks/lib.sh`).
- `sh/tasks/fixtures.sh`, `sh/patch.sh`, `admin/ct-vartime`, `admin/win64-stack` (`sh/tasks/win64-stack.sh`), and `admin/adapter-api` (`sh/tasks/adapters.sh`) similarly pass `--target-dir target...` without calling `link_target` first.
- `admin/prove_lib/asm.py` (`Build.__init__`) and `admin/apple-bytes` build `rind --lib --release` into `--target-dir .tmp/prove/asm` (`291 MiB` in `t3-f9771a2b/.tmp/prove/asm`), outside `target/` and `mbx` GC.
- `admin/prove_lib/extract.py` builds Charon into per-worktree `target/prove-<key>/<triple>` (`172 MiB` in `t3-f9771a2b`), re-running cold dependency builds in every new worktree because Charon invokes `rust-charon` nightly directly without `mbx`. Sharing one live `CARGO_TARGET_DIR` across worktrees would serialize concurrent agents on Cargo's per-directory lock (`extract.py` already notes 59 translations take `199 s`, mostly waiting on that lock) and risk cross-branch eviction if `prepare_target`'s delete-other-keys sweep remained.

Implementation guidance:

1. **Always link `target` via `mbx` before creating subdirs:**
   - In `admin/prove_lib/extract.py` (`prepare_target`) and a shared helper used by `admin/prove_lib/asm.py` and `drop_listings.py`, when `CARGO_TARGET_DIR` is unset and `target` does not exist (or is a dangling symlink), run `cargo check -p rind --bins --locked` (the zero-compile `link_target` idiom from `sh/tasks/lib.sh`) before creating any subdirectory under `target/`.
   - Call `link_target` in `sh/tasks/fixtures.sh`, `sh/patch.sh`, `sh/tasks/win64-stack.sh` (or `admin/win64-stack`), `sh/tasks/adapters.sh` (or `admin/adapter-api`), and `admin/ct-vartime` before writing under `target/`.
   - Add a regression test in `admin/translation-cache-test` covering a fresh worktree where `target` does not exist yet (in addition to the dangling-symlink test).
2. **Move `asm.py` and `apple-bytes` build outputs under `target/prove-asm`:**
   - Default `Build.__init__` in `admin/prove_lib/asm.py` (and `admin/apple-bytes`) to `${CARGO_TARGET_DIR:-target}/prove-asm` (after ensuring `target` is linked), keeping `host.hold("scratch")` and checking that `admin/prove bytes`, `hol-light`, `lean`, `vg`, and `apple-bytes` reuse it cleanly.
3. **Seed per-worktree Charon target directories from a locked, age-swept cold dependency cache:**
   - Keep each worktree's live Charon `CARGO_TARGET_DIR` isolated under `<worktree>/target/prove-<key>/<target_dir or triple>` so concurrent worktrees never contend on the same Cargo directory lock.
   - Maintain a host-shared cold seed at `${XDG_CACHE_HOME:-$HOME/.cache}/rind/charon-seed/<key>-<lock-hash>/<target_dir or triple>` (using `translation.target_dir or translation.triple` so `portable` and `x86_64`, which share `x86_64-unknown-linux-gnu` with different `RUSTFLAGS`, stay distinct) with a per-entry `flock` and a 14-day age-based sweep that takes the entry lock before removing, matching `admin/prove_lib/lake.py`'s `lean_packages` — never deleting other toolchains' live builds unconditionally.
   - When a worktree's `target/prove-<key>/<target_dir or triple>` is absent and a matching seed exists, populate it with `cp -a --reflink=auto` (instant and zero extra disk on XFS/btrfs/APFS); after the first cold build for a `(key, lock-hash, target_dir or triple)` succeeds, publish the compiled dependency artifacts into the seed atomically.
   - Verify `rooted()` in `admin/prove_lib/host.py` produces identical Aeneas cache keys across worktrees.
4. **Validate:**
   - Measure both single cold-worktree Charon time/disk AND concurrent multi-worktree (`>= 2` simultaneous worktrees) Charon wall time before/after to confirm zero serialization regression.
   - Verify with `admin/translation-cache-test`, `admin/prove-lib-test`, `sh/test-dispatch.sh`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - exercises `mbx` managed targets and Charon target seeding on Linux

## Related

- [Enable VG Lake artifact caching, share upstream clones, and prune prove scratch](/quest/m0/proof-speed/vg-lake-artifact-cache-and-prove-cleanup.md) - cleans remaining `.tmp/prove/` scratch and enables VG Lake caching
