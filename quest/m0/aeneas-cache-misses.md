# [S] Concurrent proof builds share one Aeneas translation per cache key

## Goal

When several worktrees on one host miss the same translation in `admin/prove`, only one runs Aeneas. Each gets the checked output in its own directory. Unrelated keys can still run concurrently.

## Plan

During [kixel-ai/rind#1797](https://github.com/kixel-ai/rind/pull/1797), two scoped Lean builds spent over 18 minutes concurrently translating byte-identical `x86_64.llbc` inputs (SHA-256 `39d95017d19525e87977abdebfae266670474948ead9a7827a4d1744ed4f35bf`) with the same Aeneas executable and arguments. The worktree's `lean.lock` protects its own output. The shared `cached` function checks for an archive before translation but does not coordinate writers.

- Coordinate cache misses per key across worktrees, rechecking for the archive after acquiring the lock. Keep publication atomic and release the lock on failure or cancellation. Preserve the existing artifact store and Windows behavior.
- Test with a controlled fake translator and two destinations. Count invocations, compare the outputs, and exercise a failed producer and separate keys without running heavy builds concurrently.
