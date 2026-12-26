# [L] Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml

## Goal

Emit all Aeneas translations and cross-target instantiated proofs into a single gitignored `proofs/.generated/` directory (shrinking `.gitignore` from 642 individual `.lean` lines to 1 line), replace the 179 `sed` calls, docstring-sentence slicing, and 5 `git check-ignore` manifest queries with a declarative `proofs/copies.toml` + typed Python generator (`admin/lean-copies`), so cold checkouts, warm worktrees, and comment/docstring edits stop silently breaking cross-target proofs.

Non-goals: rewriting the 75 cross-target proof files into typeclass-parametric Lean modules upfront (tracked in the follow-up quest `/quest/m0/proof-ergonomics/parametric-cross-target-proofs.md`), changing theorem names in `benchmarks/verified.toml`, or modifying Aeneas itself.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ isolate generated Lean in `proofs/.generated/` + declarative `proofs/copies.toml` first, then convert the heaviest multi-target comment-directive files to Lean typeclasses in a follow-up quest (rejected: skipping the `.generated/` overlay to do an upfront `[XL]` 75-file typeclass rewrite).

Evidence: `.gitignore` currently lists 642 individual `proofs/Rind/*.lean` paths out of 666 lines (96.4%; 56 commits in last 600); 5 scripts (`admin/lean-copies:40`, `admin/lean-modules:238,416`, `admin/lean-translations:62`, `admin/prove:4937`, `admin/vg-bridges:793`) abuse `git check-ignore` as their generated-file database; `admin/prove` runs 179 `sed` calls including 61 comment-directive / docstring-sentence slicing rules (e.g., `sed -n '/^\/-- The flag \`low::ct::is_zero\` folds/,$p'`, `sed -e '/^\/-- A \`sec1::decode\`/,$d'`, `sed -n '/^\/-- The bitwise-or of a difference/,$p'`) across 1,426 directive lines in 75 tracked files. This drove repeated cold-checkout and stale-copy fixes ([kixel-ai/rind#2409](https://github.com/kixel-ai/rind/pull/2409), [kixel-ai/rind#2415](https://github.com/kixel-ai/rind/pull/2415), [kixel-ai/rind#2458](https://github.com/kixel-ai/rind/pull/2458), [kixel-ai/rind#2459](https://github.com/kixel-ai/rind/pull/2459), [kixel-ai/rind#2692](https://github.com/kixel-ai/rind/pull/2692), [kixel-ai/rind#2646](https://github.com/kixel-ai/rind/issues/2646), [kixel-ai/rind#2727](https://github.com/kixel-ai/rind/pull/2727)) and 15 `unknown module prefix` Codex errors.

Implementation guidance:
1. **Verify Lake overlay layout first (quick spike in implementation PR)**:
   - Confirm in Lean 4.36 Lake how `proofs/lakefile.toml` cleanly compiles generated `Rind.<Arch>.*` modules from `proofs/.generated/` alongside committed `proofs/Rind/` modules without renaming theorem roots in `benchmarks/verified.toml` (e.g., a second `[[lean_lib]]` with `srcDir = ".generated"` and explicit generated roots/globs, or staging a combined `.generated/` build view / separate `Rind.Aeneas` + `Rind.Copy` roots if Lake disallows overlapping library roots—documenting the verified Lake rule).
   - Replace the 642 individual `proofs/Rind/*.lean` lines in `.gitignore` with `proofs/.generated/` (and delete `admin/lean-copies --clean`'s hardcoded `retired=()` array, since regenerating a family or cleaning `proofs/.generated/` automatically removes retired outputs).
2. **Declarative `proofs/copies.toml` + typed Python `admin/lean-copies`**:
   - Move every cross-target copy rule, namespace rename, and `COPY_RENAMES` entry (`admin/lean_foundations.py`) into one declarative manifest `proofs/copies.toml` consumed by `admin/lean-copies`, `admin/lean-modules`, `admin/lean-translations`, `admin/lean_foundations.py`, `admin/prove`, and `admin/vg-bridges` — eliminating all 5 `git check-ignore` queries.
   - Replace every docstring-sentence `sed` anchor (`/^\/-- .../` in `admin/prove`) with explicit structured markers (`-- COPY-BEGIN <tag>` / `-- COPY-END <tag>`) checked by `admin/lean-copies` so missing/unbalanced markers fail loudly in <1s before Lake runs, and never match arbitrary prose or docstrings.
   - Verify byte-for-byte (or AST-equivalent) generated output for every target (`X86_64`, `Aarch64`, `Armv7`, `Portable`, `Mcu`, `Argon2`) before deleting the legacy `sed` blocks from `admin/prove`.
3. **Verify**:
   - Run `admin/lean-modules-test`, `admin/lean-translations-test`, `admin/test-lean-dependencies`, `admin/ledger-test`, a cold-checkout `just prove lean --changed` test (with empty `proofs/.generated/`), and `just ci`.
   - Note: `admin/lean_foundations.py` and `admin/translation-cache.sh` are in `.github/CODEOWNERS`; keep trust-boundary classification semantics unchanged and coordinate maintainer approval if touched.

## Hosts

- linux - Lean proof checking and Lake overlay verification run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Convert multi-target comment-directive proofs into typeclass-parametric Lean modules](/quest/m0/proof-ergonomics/parametric-cross-target-proofs.md) - follow-up retiring comment directives completely for the heaviest families
- [Decompose the 7,437-line admin/prove Bash monolith into modular Python](/quest/m0/proof-ergonomics/decompose-admin-prove.md) - removes the remaining Bash orchestration once copy generation moves to `admin/lean-copies`
