# [S] Replace regex Rust wrapper scraping with a syn AST ABI parser

## Goal

Replace the fragile whitespace-stripping `compact()` regex Rust wrapper parsers in `admin/assembly-wrapper-bindings` (~458 LOC) and the wrapper-scraping portion of `admin/hol-axioms` / `admin/hol-axioms-armv7` with a small, standalone `syn`-based Rust AST extractor (zero Charon dependency, runnable directly inside `devShells.hol-light` during `.github/workflows/prove.yml`'s `bytes` job) that emits a canonical JSON ABI manifest (`extern "C"` signatures, `asm_call!` / `asm!` operand register bindings, mutability, and slice/pointer lengths) resilient to benign Rust formatting and comments.

Non-goals: rewriting the HOL Light theorem translation logic in `admin/hol-axioms:1106-3567` / `admin/hol-axioms-armv7:551+`, adding Charon to `devShells.hol-light` or the `bytes` job, or changing generated theorem statements in `proofs/Rind/<Arch>/Generated/*.lean`.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan` + `/quest-advice`): ✅ replace the ~400–600 LOC of whitespace-stripping `compact()` regex Rust wrapper scraping with a small standalone `syn`-based Rust AST extractor that runs cleanly inside `devShells.hol-light` during `bytes` with zero Charon dependency (rejected: reading Charon LLBC JSON, since `bytes` runs without Charon and Charon treats inline `asm!` as opaque; dropping the cleanup completely).

- **Audit the exact wrapper-scraping surface:**
  - Inventory every `compact()` / regex parse over Rust `rind/src/low/{x86_64,aarch64,arm}/` wrappers in `admin/assembly-wrapper-bindings` and `admin/hol-axioms*` (`extern "C"` declarations, `asm_call!` / `asm!` operand-to-register constraints, `&` vs `&mut` mutability, fixed array/slice lengths, and return types).
- **Build a small standalone `syn` AST extractor (`admin/wrapper-abi/` or workspace helper crate):**
  - Parse target Rust wrapper files with `syn` (available via Cargo in `devShells.hol-light` and `devShells.prove`, no Charon or nightly rustc required) and emit one canonical JSON manifest per target (`{symbol, calling_conv, params: [{name, reg, mutability, ty, len_expr}], ret, clobbers}`).
  - Update `admin/assembly-wrapper-bindings` and `admin/hol-axioms*` to consume the JSON manifest instead of scraping whitespace-stripped Rust text, keeping HOL Light theorem translation untouched and verifying byte-for-byte identical generated Lean axioms in `proofs/Rind/<Arch>/Generated/*.lean`.
- **Negative tests:**
  - Verify reformatting or adding comments/docstrings inside a wrapper succeeds cleanly, while swapping two register operands, flipping `&` to `&mut`, or changing an argument width fails axiom generation loudly.
- **Validation:** run `nix develop .#hol-light --command admin/prove bytes`, `admin/test-hol-axioms`, `admin/prove lean`, and `just ci`.

## Related

- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - parent axiom-generation epic
- [Axioms restating Lean theorems are generated from them](/quest/m2/verified/axiom-generation/lean-sources.md) - consumer of `admin/assembly-wrapper-bindings`
