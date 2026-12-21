# [M] Fix kernel-replay scheduling on mixed verdict-cache hits

## Goal

Add a three-module cache fixture and fix `admin/kernel-replay.lean` replay scheduling and cache-hit selection so mixed verdict-cache state—where a cached middle module sits between an uncached local dependency and an uncached same-chunk consumer—replays cleanly while preserving kernel declaration validation, the full compiled axiom audit, and useful cache reuse on unrelated cached modules.

Non-goals: weakening kernel declaration replay or what `trust` / `env.replay` accepts, changing verdict cache key identity in `admin/kernel-replay-cache.py`, or altering `proofs/KernelReplayFixture.lean` rejection semantics.

## Plan

Culprit PR: [kixel-ai/rind#2300](https://github.com/kixel-ai/rind/pull/2300) added `--skip-replay=<file>` to `admin/kernel-replay.lean:415-418`, filtering cached hits out of `order` before slicing `replayOrder` into `chunkSize` (`16`) chunks.

Root cause: `buildChunkEnv` (`admin/kernel-replay.lean:123-144`) populates `trusted` from imported local modules outside the current chunk (`!own.contains m`). When local modules form `A → B → C` (`C` imports `B`, `B` imports `A`), `B` is in `skipped`, and cache misses `A` and `C` land in the same chunk (`own` contains `A` and `C`, not `B`), `buildChunkEnv` adds `B`'s declarations (such as an inductive referencing a constant from `A`) via `trust` before `env.replay` checks `A` in `newConstants`, failing with `cannot add ...: (kernel) unknown constant '...'` (observed on [kixel-ai/rind#2241](https://github.com/kixel-ai/rind/pull/2241) with `Rind.X86_64.RsazBinding` cached while its import `Rind.X86_64.Rsa.AssemblyExternal` was a miss).

Decided 2026-12-21 (maintainer, `/quest-import` for [#2452](https://github.com/kixel-ai/rind/issues/2452)): ✅ fix replay scheduling and cache-hit selection in `admin/kernel-replay.lean` by computing a dependency-closed effective skip set—promoting any cached hit to replay if any local transitive import in `order` will be replayed—while keeping unrelated valid hits and the full compiled axiom audit, and cover it with a three-module mixed-cache fixture (rejected: altering verdict key identity in `admin/kernel-replay-cache.py`, relaxing `trust` / `addDeclWithoutChecking`, or disabling the per-module verdict cache).

Implementation steps:

1. **Compute a dependency-closed effective skip set in `admin/kernel-replay.lean`:**
   - Before filtering `order` into `replayOrder` (`admin/kernel-replay.lean:415-418`), walk `order` (already in topological postorder, dependencies before importers) so a module stays skipped only if it is in `skipped` and every local import present in `mods` is also effectively skipped.
   - Keep `audit mods members env allowed unused graph` (`admin/kernel-replay.lean:414`) over all `members` unchanged so cache hits never bypass axiom auditing.
   - Report how many cached hits were promoted to replay due to uncached local ancestors (concise stderr line when nonzero) so future work can judge whether finer chunking is ever needed.
2. **Add a three-module mixed-cache fixture in `admin/kernel-replay-cache-test`:**
   - Compile a real Lake chain `A → B → C` (`C` imports `B`, `B` imports `A`, where `B` declares an inductive referencing a declaration from `A` and `C` references `B`'s inductive) plus an unrelated cached module `D` so cache reuse outside the uncached-ancestor cone is verifiable.
   - Exercise `admin/kernel-replay.lean` with `--skip-replay` listing only `B` and `D` (so `A` and `C` land in the same chunk, given `chunkSize := 16`):
     - Valid declarations pass, matching all-hit and uncached control runs, while `D` remains skipped.
     - An invalid/unchecked declaration (matching `proofs/KernelReplayFixture.lean`) in either miss (`A` or `C`) is still rejected by the kernel.
     - An unpermitted axiom (even in a cached module) still fails the full compiled axiom audit.
3. **Verify:**
   - Run `admin/kernel-replay-cache-test` (and a scoped `admin/prove lean --replay` smoke check on `azure-x64` or `azure-arm`) to confirm mixed cache replay and fixture rejection pass cleanly.

## Closes

- [#2452](https://github.com/kixel-ai/rind/issues/2452)

## Related

- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - owns the per-module verdict cache and live measurement work ([#2031](https://github.com/kixel-ai/rind/issues/2031))
