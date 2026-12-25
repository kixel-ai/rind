# [M] Trim avoidable stdlib hand-models from Rind/Core.lean

## Goal

Shrink `proofs/Rind/Core.lean` (91 hand-rolled Rust `core`/`alloc` models, 20 of them queued for maintainer sign-off) by rewriting avoidable stdlib combinators on hot-tier `✓` paths (`Option::unwrap_or_else`, `split_first`, `Bool::then_some`, `Array::map`, `Iterator::{chain,find_map}`, etc.) into plain `match`/indexed loops that Aeneas translates natively without regressing benchmarks. The models nothing used are gone, as are `Option::and_then`, `usize::ilog2` and `u32::div_ceil`.

Non-goals: rewriting `rind` where plain Rust would regress benchmarks past `AGENTS.md`'s budget, eliminating genuinely unavoidable primitives (`getrandom::fill`, `core::hint::black_box`, `ManuallyDrop`/`MaybeUninit`, `Vec::try_reserve_exact`), or waiting on upstream `Aeneas.Std` (which remains in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ actively prune dead `Rind/Core.lean` definitions and replace avoidable Rust stdlib combinators on `✓` paths in `m1` to cut the `HUMAN_REVIEWED_FOUNDATIONS` (`core-or-shim`) review surface before release (rejected: keeping all 104 `Core.lean` models as-is for manual sign-off).

1. **Replace avoidable combinators on `✓` paths**:
   - Prioritize the `Rind.Core` items already reached by live/near-`✓` closures (`unwrap_or_else`, `Option::copied`, `Result::map`, `Result::ok`, `Slice::first`/`last`/`split_first`/`first_chunk`/`split_first_chunk`, `Array::map`, `Bool::then_some`, `Usize::div_ceil`, `Iterator::chain`/`find_map`, `wrapping_neg`, etc.).
   - Rewrite trivial single-line combinator call sites in `rind/src/{mid,high}/` (and `low/generic/` where not performance-critical) to plain `match` / explicit slice indexing (with targeted `#[expect]` only where needed, preserving panic-freedom), verifying Aeneas translates the Rust directly with zero new `Core.lean` entries.
   - Keep performance-sensitive or genuinely ergonomic primitives where rewriting hurts clarity or speed (`as_chunks`, `as_chunks_mut`, `getrandom.fill`, `black_box`, etc.) and document the minimal retained set.
2. **Validation**:
   - Report before/after `Rind/Core.lean` declaration count, LOC, and `admin/foundation-sources.toml` `Rind.Core` count.
   - Run `just prove lean --changed`, `admin/spec-tests/check-core-models`, `admin/ledger check`, and `just ci`, plus paired `swole` checks on any hot-path Rust edit.

## Hosts

- linux - Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - shrinks the other major `core-or-shim` hand-model bucket
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - retires any remaining unavoidable `Core.lean` models once `Aeneas.Std` adds them
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs only the minimal retained `Core.lean` slice
