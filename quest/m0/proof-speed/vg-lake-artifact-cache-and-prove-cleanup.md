# [S] Enable VG Lake artifact caching, share upstream clones, and prune prove scratch

## Goal

Stop every fresh worktree from rebuilding standalone `proofs/verified-garbage/` Lean targets cold, re-fetching pinned upstream Git repositories over the network into per-worktree `.tmp/upstream/`, and leaving hundreds of MiB of transient `.llbc` / replay scratch behind:

- Enable `enableArtifactCache = true` and `restoreAllArtifacts = true` in `proofs/verified-garbage/lakefile.toml` (matching `proofs/lakefile.toml` and `proofs/spec/lakefile.toml`) and route standalone `proofs/verified-garbage/` Lake calls through `admin/lean_cache.py`, so `lake build` invoked with `cwd=proofs/verified-garbage` (`admin/prove_lib/isa.py`, `admin/prove_lib/vg.py`, `admin/prove_lib/replay.py`) shares compiled artifacts across worktrees and hosts while keeping the empty-`.olean` recovery workaround (`UPSTREAM.md`).
- Cache `admin/upstream` shallow checkouts under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/upstream/<name>@<rev>` (locked per key and published atomically, mirroring `admin/prove_lib/lake.py`'s `lean_packages`) so concurrent worktrees reuse pinned upstream trees (`aws-lc`, `hacl-star`, `verified-garbage`, `s2n-bignum`, `fiat-crypto`, `mlkem-native`, `aws-lc-verification`, `rattle`) without redundant GitHub fetches or duplicate clones.
- Clean transient `.tmp/prove/*.llbc` files and `.tmp/prove/changed-replay` (once verdicts match) on successful `admin/prove lean` completion.

Non-goals: replacing `admin/lake-cache-sync` before Lean 4.38 (`/quest/m0/proof-speed/lake-on-demand-cache.md`), altering VG proof soundness or `olean-audit` checks, modifying `proofs/lakefile.toml`'s dependencies, or deleting `.tmp/prove/changed-replay/lean-proofs.json` when verdicts are stale and the caller needs to copy it.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `proofs/lakefile.toml` and `proofs/spec/lakefile.toml` enable `enableArtifactCache = true` and `restoreAllArtifacts = true`, whereas `proofs/verified-garbage/lakefile.toml` omits both. Every worktree running `isa.rind_isa()`, `vg.main()`, or `replay.arm_pilot()` (`cwd=proofs/verified-garbage`) compiles `VerifiedGarbage`/`RindIsa`/`ArmPilot`/`AvxIfma`/`Cosim` and `155 MiB` of executables cold.
- `admin/upstream` runs a fresh `git fetch --depth 1` into per-worktree `.tmp/upstream/<name>` whenever a worktree runs `admin/prove bytes`, `cosim`, or `vg`.
- A sibling worktree after a Lean run held `949 MiB` in `.tmp/prove/` (`223 MiB` `changed-replay`, `~200 MiB` of `.llbc` files, `51 MiB` `rind-isa`, `291 MiB` `asm`).

Implementation guidance:

1. **Enable Lake artifact caching in `proofs/verified-garbage/lakefile.toml` with empty-`.olean` recovery:**
   - Add `enableArtifactCache = true` and `restoreAllArtifacts = true` at the top of `proofs/verified-garbage/lakefile.toml`.
   - Extend `admin/lean_cache.py` and `admin/prove_lib/lake.py` so standalone `proofs/verified-garbage/` Lake builds and `lake env lean` calls (`isa.rind_isa()`, `vg.main()`, `replay.arm_pilot()`, `lake.lean()`) also run through `admin/lean_cache.py`'s empty-`.olean` unlinking and isolated-cache retry (`UPSTREAM.md`, "Lake restores empty artifacts"), keeping `admin/prove_lib/lake.py`'s docstring in sync.
   - Add a test in `admin/test-lean-cache` covering recovery from an empty restored `.olean` in a `verified-garbage`-shaped standalone workspace.
   - Verify that both standalone `lake build rind-asm vg-words RindIsa` (from `proofs/verified-garbage`) and parent `proofs/` builds work cleanly without cache conflicts, and confirm hardlink reuse (`stat -c '%h'`) across two worktrees on the same host.
2. **Share immutable upstream checkouts in `admin/upstream`:**
   - Cache each `<name>@<rev>` under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/upstream/` behind a per-key `flock`, fetching into a temporary sibling directory and publishing by atomic rename (with a 14-day mtime sweep matching `admin/prove_lib/cache.py` and `admin/prove_lib/lake.py`).
   - Populate `.tmp/upstream/<name>` (or `<name>@<rev>`) as a clean read-only symlink or reflink copy from the shared cache (confirming no caller mutates `.tmp/upstream/*`; if any caller writes inside it, keep that caller isolated or copy via `cp --reflink=auto`).
   - Add a fixture test covering concurrent/repeated `admin/upstream` calls against a local bare Git repo.
3. **Prune transient `.tmp/prove/` scratch after passing Lean runs:**
   - In `admin/prove_lib/lean.py`, remove `.tmp/prove/*.llbc` once translation and normalization succeed (verify `key()` and `reusable()` do not read `.llbc` files — `key()` hashes `proofs/` and `*External_Template.lean`, not `.llbc`).
   - Remove `.tmp/prove/changed-replay` on a passing `--changed` run (preserving `.tmp/prove/changed-replay/lean-proofs.json` and `dependencies` whenever `self.stale` is true so `cp .tmp/prove/changed-replay/lean-proofs.json benchmarks/` and `--reach` still work).
4. **Validate:**
   - Verify with `admin/test-lean-cache`, `admin/prove-lib-test`, `admin/translation-cache-test`, `just prove lean --changed` on two worktrees confirming VG artifact hardlink reuse, and `just ci`.

## Hosts

- linux - exercises Lake artifact caching and `admin/prove` Lean/VG runs on Linux

## Related

- [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) - retires `admin/lake-cache-sync` once Lean 4.38 lands
- [Fix mbx target bypasses and seed Charon targets across worktrees](/quest/m0/ci-speed/fix-mbx-target-bypass-and-charon-target-sharing.md) - moves `.tmp/prove/asm` (`291 MiB`) under `mbx`-managed `target/`
