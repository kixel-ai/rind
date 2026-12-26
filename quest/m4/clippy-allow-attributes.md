# [M] Enforce clippy::allow_attributes across rind and non-ring adapters

## Goal

Enable `#![warn(clippy::allow_attributes)]` (alongside existing `clippy::allow_attributes_without_reason` and panic lints) in `rind/src/lib.rs` and every non-`rind-ring` adapter crate so Clippy mechanically enforces `#[expect(lint, reason = "...")]` over `#[allow(...)]` on non-test code and catches stale lint suppressions automatically.

Non-goals: enabling panic lints on `rind-ring` (which mirrors `ring`'s panicking API), changing test-only `#[cfg(test)]` lint exemptions in `clippy.toml`, or duplicating Lean panic-freedom proof mapping ([expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ enable `#![warn(clippy::allow_attributes)]` across `rind` and non-`rind-ring` adapters so `#[expect]` is enforced mechanically rather than by prose in `AGENTS.md:9` (rejected: skipping `clippy::allow_attributes` to avoid migrating ~184 existing non-test `#[allow(...)]` sites).

Implementation scope:

1. Add `clippy::allow_attributes` to the crate-level `#![warn(...)]` list in:
   - `rind/src/lib.rs`
   - `rind-aws-lc-rs/src/lib.rs`
   - `rind-dimpl/src/lib.rs`
   - `rind-jsonwebtoken/src/lib.rs`
   - `rind-object-store/src/lib.rs`
   - `rind-rcgen/src/lib.rs`
   - `rind-rustls/src/lib.rs`
   - `rind-str0m/src/lib.rs`
2. Convert existing non-test `#[allow(...)]` attributes (~184 sites across those crates) to `#[expect(..., reason = "...")]` wherever the lint reliably fires across targets and features:
   - Audit generated/feature-gated files such as `rind/src/low/generic/limb32.rs` and `limb64.rs` (which currently use `#[allow(clippy::all, clippy::allow_attributes_without_reason, clippy::indexing_slicing, ...)]`), keeping a targeted `#[allow(clippy::allow_attributes, reason = "...")]` only where an attribute is genuinely cfg-conditional across backends/features (e.g., `dead_code` in macros or target-specific helpers) so `just powerset` and `cross` stay warning-free on every target and feature set.
   - Verify no `#[allow(...)]` bypasses `clippy::panic`, `clippy::unwrap_used`, `clippy::indexing_slicing`, or `clippy::arithmetic_side_effects` without an explicit `reason` and genuine cross-cfg justification.
3. Update `AGENTS.md` to drop the remaining `#[expect]` prose clause once Clippy enforces it mechanically.
4. **Verify:** run `just ci` (`rs`, `rs-extended`, `cross`, `wasm`, `nostd`, `msrv`) and `just powerset` (plus `just portable` / `just armv7` where available) to ensure zero spurious `unfulfilled_lint_expectations` warnings on any target or feature combination.

## Related

- [Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements](/quest/m2/tcb/panic-freedom/expect-guard.md) - maps translated `#[expect]` sites to Lean `PanicFree` theorems
- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - keeps the concise `#[expect]` clause in `AGENTS.md` until this quest lands
