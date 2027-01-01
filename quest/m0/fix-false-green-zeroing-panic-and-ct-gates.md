# [M] Close false-green holes in zeroing tests, panic-lints, and constant-time gates

## Goal

Fix confirmed false-green bugs and blind spots in `rind`'s automated zeroing, panic-lint, and constant-time gates, proving every closed hole with a negative test (`AGENTS.md`):

1. **Zeroing tests:** done. Every check in `rind-tests/tests/zeroing.rs` covers the heap, and refuses an inline value that is zero before its drop.
2. **Panic lints (`admin/panic-lints`):** add `clippy::expect_used` and `clippy::unreachable` to the lints every published crate warns on, removing the panicking call or stating with an `#[expect]` why it holds at each of the more than 110 sites they flag (coordinating cleanly with [the panic guard](/proofs/docs/panic-freedom.md#panic-freedom)).
3. **Constant-time gate holes:** done.

Non-goals: loosening any check, requiring public ML-DSA verification caches to be wiped on drop, rewriting `admin/ct-vartime`'s Thumb-1 analyzer or consolidating `admin/`'s parsers (owned by [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), or fixing `prove-bytes`/`win64-stack`/`apple-bytes` (split into [harden-prove-bytes-win64-stack-and-apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ keep these false-green zeroing, `panic-lints`, and CT-gate fixes in `m0` and require a negative test for every closed bypass (`AGENTS.md`), preserving `zeroing.rs`'s `HEAP` gate for `ml_dsa`'s public cache while wrapping every secret-holding caller in `check_heap_wiped`, and splitting out `prove-bytes`/`win64-stack`/`apple-bytes` into a sibling `[S]` quest so both stay `[S]`–`[M]` and land in parallel (rejected: dropping the `HEAP` gate and breaking `ml_dsa`'s public-expansion check; cramming all verification-script fixes into one `[L]` quest).

Implementation steps:

1. Zeroing tests: done.
2. **Finish `admin/panic-lints`:**
   - Enforce `clippy::expect_used` and `clippy::unreachable`, fixing or annotating each site.
3. **Close CT-gate holes and add negative tests:** done.
4. **Verify:**
   - Run `cargo nextest run -p rind-tests --test zeroing --test heap_scratch`, `admin/panic-lints`, `sh/dispatch.sh task vg-traces`, `sh/subshell.sh ct-vartime -- admin/ct-vartime`, `sh/subshell.sh binsec -- admin/ct-binsec` on new/changed harnesses, `admin/ct-sde-test`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - runs `ct-binsec`, `ct-vartime`, `ct-sde`, `ctgrind`, and `just ci`

## Related

- [Harden prove-bytes clobber checks, win64-stack tracking, and apple-bytes coverage](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) - sibling verification-gate hardening quest
- [Panic freedom](/proofs/docs/panic-freedom.md#panic-freedom) - `admin/panic-guard`, which checks `#[expect]` sites against the Lean proofs
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - later consolidation of duplicated `admin/` Rust parsers
