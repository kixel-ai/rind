# [S] Enable Clippy panic lints in rind-ring and enforce primitive test-oracle coverage

## Goal

Convert two remaining prose-only `AGENTS.md` security rules into mechanical PR-tier CI checks:

- Enable `#![warn(clippy::indexing_slicing, clippy::panic, clippy::unwrap_used, clippy::arithmetic_side_effects, clippy::allow_attributes, clippy::allow_attributes_without_reason)]` in `rind-ring/src/lib.rs`—matching `rind` and all 7 other adapters—rewriting avoidable panic sites to return errors, annotating intentional `ring`-parity panics with targeted `#[expect(..., reason = "...")]`, adding a lint check verifying `rind` and every `rind-*` adapter declares the panic lint set, and removing `rind-ring`'s exception from `AGENTS.md`.
- Add a PR-tier manifest check in `admin/` verifying every exported primitive family in `rind` declares and wires (a) Wycheproof vectors (or an explicit `no-wycheproof` rationale), (b) differential tests against `aws-lc-rs` (or an explicit rationale where `aws-lc-rs` lacks the algorithm), (c) an independent Rust oracle sharing no code with `rind`, and (d) a fuzz target in `fuzz/fuzzer/` (declared as a `[[bin]]` entry in `fuzz/Cargo.toml`), with a negative test proving an omitted oracle or unmapped family fails CI.

Non-goals: changing `rind-ring`'s observable upstream-parity panic behavior (`.claude/rules/adapters.md`), replacing [expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md)'s Lean panic-freedom guard on `rind` core, or adding new third-party oracle crates where existing oracles already cover the primitive.

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ enable Clippy panic lints in `rind-ring` (retiring the last adapter exemption) and mechanically check primitive test-oracle completeness in CI (rejected: keeping `rind-ring` exempt and keeping `AGENTS.md`'s Wycheproof/differential/oracle/fuzz testing rule prose-only).

Implementation steps:

1. **Enable Clippy panic lints in `rind-ring`:**
   - Add the standard crate-level panic lints (`clippy::allow_attributes`, `clippy::allow_attributes_without_reason`, `clippy::indexing_slicing`, `clippy::panic`, `clippy::unwrap_used`, and `#![cfg_attr(not(test), warn(clippy::arithmetic_side_effects))]`) to `rind-ring/src/lib.rs` (matching `rind-aws-lc-rs/src/lib.rs`).
   - Audit every flagged site in `rind-ring/src/`: rewrite avoidable panics/slicing to non-panicking code, and document intentional upstream `ring` panics with targeted `#[expect(..., reason = "...")]`.
   - Extend `admin/structure` (or `admin/audit`) to fail if `rind` or any published `rind-*` adapter crate omits the panic lints, and delete the `rind-ring` exception clause from `AGENTS.md`.
2. **Mechanical primitive test-oracle manifest (`admin/test-scope.toml` / `admin/test-scope`):**
   - Add a compact `[oracles.<family>]` table in `admin/test-scope.toml` (covering every exported primitive family in `rind`) naming its live Wycheproof test/vector, `aws-lc-rs` differential test (or explicit reason if absent in `aws-lc-rs`, e.g. HPKE, XChaCha20-Poly1305, X-Wing), independent Rust oracle test, and `fuzz/fuzzer/` target (`[[bin]]` entry in `fuzz/Cargo.toml`).
   - Teach `admin/test-scope` (already run in PR-tier `[tests.structure-source]` / `[tests.scope]`) to verify every exported family is listed and every named test/file exists, with a negative unit test proving a missing family or deleted oracle entry fails loud.
3. **Verify:**
   - Run `just check`, `just ci`, and verify `cargo clippy -p rind-ring --all-targets -- -D warnings` passes cleanly.

## Related

- [Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements](/quest/m2/tcb/panic-freedom/expect-guard.md) - binds `rind` core's `#[expect]` sites to Lean `PanicFree` theorems
- [Replace vendored upstream aws-lc-rs and ring test suites with differential API-parity suites](/quest/m0/test-diet/replace-vendored-adapter-suites.md) - sibling `rind-ring` test cleanup
