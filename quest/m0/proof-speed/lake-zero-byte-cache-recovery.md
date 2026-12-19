# [S] Recover cleanly from zero-byte Lake cache artifacts in admin/prove

## Goal

Make `admin/prove` detect and recover cleanly from zero-byte Lake cache artifacts in a single bounded retry without racing concurrent shared-cache writers, backed by a disposable-cache regression test.

## Plan

On shared hosts, an interrupted Lean/Lake writer can leave zero-byte `.olean`, `.olean.private`, `.olean.server`, or `.ilean` files in Lake's per-toolchain shared artifact cache (`~/.elan/toolchains/.../lake/cache/`) alongside output records in `cache/outputs/rind/*.json`. Lake hard-links those zero-byte files into a checkout's `.lake/build`, causing `lake env lean` (for example `proof-core-models`) to fail with `invalid header` even after `lake build` reports success.

Decided 2026-12-17 (maintainer, `/quest-import`): ✅ detect invalid or zero-byte Lean artifacts on failure and run one bounded recovery attempt (cleaning stale checkout `.lake/build` hard links and retrying via an isolated cache or lock-coordinated removal of only the verified zero-byte cache object and its referencing output records), backed by a disposable-cache regression test (rejected: unconditionally sweeping Lake's shared cache before every `lake build`, which races concurrent shared-cache writers and misses stale hard links already in `.lake/build`).

- Preserve Lake's shared hard-linked artifact cache across worktrees ([kixel-ai/rind#718](https://github.com/kixel-ai/rind/pull/718)) so healthy warm artifacts stay reusable.
- When `admin/prove`'s Lean build or check fails on an invalid/zero-byte artifact:
  1. Find and unlink any zero-byte artifacts already hard-linked under the checkout's `proofs/.lake/build`.
  2. Perform at most one bounded retry: either coordinate under a shared lock to remove only the verified zero-byte cache object and the `cache/outputs/rind/*.json` records referencing its hash, or fall back to an isolated cache for the retry so concurrent shared-cache writers are never disrupted.
  3. If the bounded retry still fails, fail loudly naming the bad artifact and output record paths.
- Add an automated regression test using a disposable Lake cache seeded with a zero-byte artifact, its referencing output record, and an existing checkout hard link, verifying that the actual Lean check recovers and passes while healthy warm cache entries remain reusable.
- Non-blocking cross-repo upload guard is already filed at [kixel-ai/dotfiles#1211](https://github.com/kixel-ai/dotfiles/issues/1211) (`bin/lake-cache-sync` zero-byte and hash-mismatch guard). The longer-term upstream atomic fetch upgrade stays in [lake-on-demand-cache](/quest/m4/lake-on-demand-cache.md).

## Closes

- [#2199](https://github.com/kixel-ai/rind/issues/2199)

## Related

- [Share Lake builds with on-demand lake cache get/put](/quest/m4/lake-on-demand-cache.md) - upstream atomic fetch upgrade (#1776), kept separate because it does not repair already-corrupted local cache entries
