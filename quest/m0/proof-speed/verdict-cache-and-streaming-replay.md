# [M] Cache per-module kernel-replay verdicts via main-only actions/cache

## Goal

`admin/kernel-replay.lean` streams module chunks lazily with a bounded worker pool instead of eagerly memory-mapping all `.olean*` parts and submitting every chunk upfront, and `admin/prove lean` caches per-module `kernel-replay` verdicts using the exact `main`-only `actions/cache` trust boundary already shipped for HOL Light in `.github/actions/prove/action.yml:26-45` (storing per-module markers under `.tmp/prove/keys/lean.d`, keyed on every loaded `.olean`/`.olean.server`/`.olean.private` part of the module and its transitive imports plus toolchain, replay script and replay mode, restored only for pushes and six-hour `mode: push` batches on `main`, saved only on `main`), batching only uncached modules into `chunkSize := 16` chunks so unchanged VG and `Rind` modules never re-replay on unrelated edits without introducing a second VG cache or trusting branch/local caches for releases.

Non-goals: trusting local `${XDG_CACHE_HOME}` or shared `artifacts.kixel.quest` caches for release-gating verdicts (untrusted artifact caches remain strictly for translations/artifacts checked downstream), weakening `admin/kernel-replay.lean` or `proofs/KernelReplayFixture.lean`, adding a custom Rust/C NDJSON filter for weekly `nanoda_bin` (measure weekly `Rind`-only `nanoda`), or duplicating cgroup cross-checkout serialization ([kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md)).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan` + `/quest-advice`): ✅ close [#2031](https://github.com/kixel-ai/rind/issues/2031) by adopting one unified `main`-only `actions/cache` per-module Lean verdict cache (`.tmp/prove/keys/lean.d`) matching HOL Light's security boundary, owning lazy/streaming chunk replay in `admin/kernel-replay.lean` (partitioned cleanly from [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md)'s cgroup locking and worker sizing), and retiring the redundant `lean-fast-<hash>` replay-skipping tier once `push` replays only changed modules to produce real strict `lean-<hash>` verdicts (rejected: trusting shared `artifacts.kixel.quest` or host caches for strict verdicts; maintaining a second VG-specific source-tree verdict cache; pre-Charon `key lean` short-circuiting; premature Rust/C NDJSON tooling for weekly `nanoda`).

Decided 2026-12-17 (maintainer, [kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198)): a push to `main` no longer checks Lean unless it lands a release PR. The nightly, dispatches and release pushes check it, so per-module Lean verdicts serve release pushes and six-hour `mode: push` batches, not every push.

Updated 2026-12-18 (maintainer, `/quest-plan` after [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)): ✅ [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224) moved scheduled Lean to weekly on Sunday (`0 18 * * 0`) and already landed the bounded `Std.Mutex` worker pool (`--workers=<N>`, largest-chunk-first scheduling) and reachable-only `buildChunkEnv` (dropping `trusted` before `env.replay`) in `admin/kernel-replay.lean`. Keep this quest focused on the `main`-only per-module `lean.d` verdict cache (plus lazy `.olean` mapping only if live measurements in [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md) show upfront `readModule` mapping still dominates RSS).

- **Remaining streaming check in `admin/kernel-replay.lean`:**
  - Confirm whether lazy `.olean*` mapping (`readModule` per group/chunk instead of upfront across all modules) is still needed given #2224's bounded worker pool and reachable-only `buildChunkEnv`; keep `proofs/KernelReplayFixture.lean` failing when a declaration skips the kernel.
- **Single `main`-only per-module verdict cache (`.tmp/prove/keys/lean.d`):**
  - For each module in the replay manifest (both `Rind`/local repo modules and `ArmPilot`), compute a per-module content key hashing **every loaded part** (`.olean`, `.olean.server`, `.olean.private`) of that module AND of every transitive imported module, plus the Lean toolchain store path, `admin/kernel-replay.lean` hash and replay mode (`--total` for `ArmPilot`). Cache only kernel replay per module. Always audit the complete compiled environment against the current axiom allowlist, including cache hits. Bind the strict aggregate `lean-<hash>` verdict to all allowlist inputs so pin edits invalidate it without forcing unrelated modules through replay.
  - Keying per **module** (not per `chunkSize := 16` chunk) ensures adding a new `Rind` module never shifts chunk boundaries and never invalidates unchanged VG or sibling-family verdicts; `admin/kernel-replay.lean` skips modules whose marker exists in the restored `lean.d` directory and batches only the remaining uncached modules into `chunkSize := 16` chunks.
  - Restore `lean.d` by prefix from `main` only when `github.ref == 'refs/heads/main' && (github.event_name == 'push' || inputs.mode == 'push')`. This includes six-hour dispatched batches after the push trigger retires. Save only on `main` after successful verification. Weekly/full runs start cold. Strict release runs may reuse a matching aggregate verdict from `main`, but replay from scratch on a miss.
  - Keep `admin/prove` local dev `--verdict-dir` opt-in for fast developer iteration only, explicitly disabled/isolated in CI so host caches can never satisfy a release verdict.
- **Validation:** measure a 1-line edit in one algorithm family (`admin/prove lean` wall time, peak RSS, modules replayed) and a full uncached run before and after; add negative tests verifying mutating any of `.olean`, `.olean.server`, `.olean.private`, a transitive import's private part, or `--total` invalidates the module key and fails replay on a bad declaration. With all module keys warm, remove a required allowlist entry and verify that the aggregate verdict misses and the audit fails.

## Closes

- [#2031](https://github.com/kixel-ai/rind/issues/2031)

## Related

- [Validate bounded kernel_replay memory and concurrency on Linux cgroup v2](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - live Linux cgroup v2 validation of #2224's per-user `lean.lock` and bounded replay workers
- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers single-module kernel memory floor
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - unchanged pruned VG modules hit this unified per-module cache automatically
