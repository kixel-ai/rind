# [S] Split Plain vs Footnoted checkmarks on /verified and guard new specs in STATED_MODULES

## Goal

Tighten three presentation and soundness edges left by [PR #3224](https://github.com/kixel-ai/rind/pull/3224) while keeping its `-6.4k`-LOC simplification and leaving `upstream-hol` un-footnoted:

1. **Split `Plain ✓` vs `Footnoted ✓¹–⁶` in `/verified`'s progress summary (`site/src/lib/verified.ts:154-160`, `site/src/pages/verified.astro`):** Currently only 15 theorems are plain `✓` (zero footnotes) while every hot-tier crypto proof carries `✓¹–⁶`, yet the top-level summary collapses all of them into a single `Proven` count. Display `Plain ✓` and `Footnoted ✓¹–⁶` distinctly so audited-only coverage is transparent at a glance.
2. **Guard against unflagged Rind-authored specs added inside existing `STATED_MODULES` (`admin/lean_foundations.py:829-845`, `admin/lean_dependencies.py`):** Because `#3224` replaced per-declaration SHA-256 tracking (`admin/lean-reviewed`) with module-level `STATED_MODULES` + `unclassified()`, adding a new spec definition inside an already-listed module (or under `Generated`/`Release`/`Abi` at line `839`) silently skips footnote `⁴` (`SPECS_AWAITING_GROUNDING`). Add a mechanical check (with a negative test in `admin/test-lean-dependencies` / `admin/lean-verdicts-test`) that fails closed when a new non-theorem definition appears in a `STATED_MODULES` / `Generated` / `Release` / `Abi` module's statement closure without explicit classification.
3. **Fix mislabeled `unclassified module` blocker text (`admin/bench-report:2047`):** Stop printing `"reaches unpermitted axiom unclassified module <Mod>"` when `why` is an unclassified module blocker from `admin/lean_dependencies.py:259`; emit an accurate message and cover it in `admin/bench-report-test`.

Non-goals: reverting `#3224`, reviving manual human-signing gates (`admin/lean-reviewed` / `foundation-sources.toml`), adding a footnote to `upstream-hol` (`s2n-bignum`/`mlkem-native` HOL Light axioms), or duplicating direct non-audited proof source links in [link-non-audited-proofs](/quest/m1/foundations/link-non-audited-proofs.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ keep [PR #3224](https://github.com/kixel-ai/rind/pull/3224)'s `-6.4k`-LOC simplification and leave `upstream-hol` un-footnoted, while splitting `Plain ✓` vs `Footnoted ✓¹–⁶` on `/verified`, adding a mechanical guard catching new Rind-authored specs added inside existing `STATED_MODULES`, and fixing `admin/bench-report:2047`'s blocker text (rejected: adding a footnote for `upstream-hol`; fixing only the `bench-report:2047` typo).

Implementation steps:

1. **Split `Plain ✓` vs `Footnoted ✓¹–⁶` on `/verified`:**
   - Update `site/src/lib/verified.ts:154-160`, `site/src/lib/verified.test.ts`, and `site/src/pages/verified.astro` to track and render `plain` (zero footnotes) vs `footnoted` (`✓¹–⁶`) counts clearly in the top summary bar/legend.
2. **Add a mechanical guard for new definitions in `STATED_MODULES`:**
   - Track the expected set (or structural signature/inventory) of non-spec statement-closure declarations inside `STATED_MODULES` (and `Generated`/`Release`/`Abi`) in `admin/lean_foundations.py` / `admin/lean_dependencies.py`—or flag any newly introduced non-proof definition in statement closures that is not explicitly classified as spec-awaiting-grounding (`⁴`) or non-spec glue—so a new Rind-authored spec cannot slip in without footnote `⁴`.
   - Add a negative test in `admin/test-lean-dependencies` proving that adding an unclassified spec definition to an already-listed module in `STATED_MODULES` fails closed (`AGENTS.md`).
3. **Fix `admin/bench-report:2047`:**
   - Format `unclassified module ...` blockers distinctly from `unpermitted axiom` blockers in `admin/bench-report:2047`, with a unit test in `admin/bench-report-test`.
4. **Verify:**
   - Run `admin/test-lean-dependencies`, `admin/lean-verdicts-test`, `admin/bench-report-test`, `admin/ledger-test`, `site` tests/build, and `just ci`.

## Related

- [Link every non-audited proof, model, and spec directly on rind.kixel.me](/quest/m1/foundations/link-non-audited-proofs.md) - complementary `/verified` and `/foundations` transparency work
