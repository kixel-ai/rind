# [S] Require direct source links to every non-audited proof behind footnoted ✓ marks

## Goal

Extend [PR #3224](https://github.com/kixel-ai/rind/pull/3224)'s loosened
allowlisted-axiom and trust-base footnote model so every footnoted `✓¹–⁶` mark
mechanically exposes and links straight to the exact non-audited proof, model,
spec, ABI rule, or HOL Light source files that triggered each footnote—never
leaving a footnote as an unlinked category label:

- Record per-footnote non-audited source references (`footnote_sources`) in the
  compiled proof evidence (`benchmarks/lean-proofs/` and `report.json`),
  mapping each triggered footnote (`¹` Arm Sail ISA, `²` Cosimulated x86-64
  ISA, `³` ABI call axiom, `⁴` Rind-authored spec, `⁵` Rind/forked HOL Light,
  `⁶` SIMD/Rust hand model) to the exact committed Lean/HOL files and
  declarations in that proof's transitive closure (covering non-axiom
  definitions such as `ArmPilot`, `RindIsa`/VG models, Rind specs, hand-models
  including `proofs/Rind/ReuseCache/TypesExternal.lean` where tagged, and
  Rind/forked HOL Light `.ml` proofs—not only Lean `axiom` cards).
- Render direct GitHub source links under every footnote on
  `rind.kixel.me/verified/<slug>` (`#trust-base-footnotes`) and
  `rind.kixel.me/foundations#trust-base-footnotes`, and link each footnoted
  benchmark row / footnote legend entry (`¹`–`⁶`) in `README.md` and
  `docs/benchmarks.md` directly to its corresponding `/verified` or
  `/foundations` anchor.
- Ensure `VISION.md` and `AGENTS.md` explicitly state the direct-link
  requirement for every non-audited proof/model/spec behind a footnoted `✓`.
- Fail closed in `admin/bench-report check`, `admin/ledger check`, and
  `site/scripts/check.ts` (with negative unit tests) whenever any triggered
  footnote on a `✓` proof lacks at least one concrete, reachable source link.

Non-goals: reintroducing manual maintainer hash-signing
(`HUMAN_REVIEWED_FOUNDATIONS`), duplicating PR `#3224`'s initial `VISION.md` /
`AGENTS.md` rewrite and axiom-allowlist migration, writing new Lean proofs, or
introducing a separate non-`✓` badge tier.

## Plan

Decided 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ back
[PR #3224](https://github.com/kixel-ai/rind/pull/3224)'s direction updating
`VISION.md` to loosen proof requirements off manual maintainer reviews
(requiring a non-cryptographer/non-Lean maintainer to sign every Lean
declaration stalls formal verification at near-zero), and require direct links
to every non-audited proof/model/spec as the transparency middle ground
(rejected: keeping manual maintainer signing via `foundation-signature-gate`;
holding `✓` at 5/157 entries behind manual review).

Amended 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ promote from `m1/foundations/` to `m0` beside [tighten-proof-bar-site-and-stated-modules](/quest/m0/tighten-proof-bar-site-and-stated-modules.md) and drop the stale `## Waiting` on [PR #3224](https://github.com/kixel-ai/rind/pull/3224) (merged at `7562c263a5`) so direct source links land immediately behind every `✓¹–⁶` footnote without blocking `0.6.0`'s release gate.

Implementation steps:

1. **Emit per-footnote non-audited source links in `admin/lean_dependencies.py`:**
   - Extend the theorem summary emitted by `Graph` so every triggered footnote
     tag (`sail`, `cosim-isa`, `abi`, `rind-spec`, `rind-hol`, `hand-model`)
     records the deduplicated list of committed source paths (and
     declaration/symbol names where applicable) in that theorem's closure that
     triggered it—covering both reached axioms and non-axiom stated definitions
     (e.g., `ArmPilot` modules, `RindIsa`/VG ISA modules, `SPECS_AWAITING_GROUNDING`
     specs, forked/Rind HOL Light `.ml` proofs, and hand-models including
     `proofs/Rind/ReuseCache/TypesExternal.lean` if `#3224` tagged it `⁶`).
   - Propagate component `footnote_sources` across composites in
     `admin/bench-report`'s `add_component_footnotes()` alongside footnote IDs.
2. **Render direct links across `site/`, `README.md`, and `docs/benchmarks.md`:**
   - In `site/src/pages/verified/[slug].astro`, list direct GitHub links to the
     non-audited source files/declarations right under each footnote item in
     `#trust-base-footnotes`, and in `site/src/pages/foundations.astro` add
     per-footnote `id="footnote-<id>"` anchors and list direct GitHub source
     links under each footnote definition.
   - In `admin/bench-report`'s `README.md` and `docs/benchmarks.md` renderers,
     link each footnote legend entry (`¹`–`⁶`) to its exact
     `https://rind.kixel.me/foundations#footnote-<id>` anchor and link each
     footnoted `✓` mark (or row) to its coverage breakdown so readers are one
     click away from the exact non-audited proofs.
   - Confirm `VISION.md` and `AGENTS.md` explicitly require direct source links
     to every non-audited proof/model/spec behind a footnoted `✓`, tightening
     their wording if PR `#3224` only mentions verbatim axioms.
3. **Enforce fail-closed checks and negative tests:**
   - Fail `admin/bench-report check` and `admin/ledger check` if any `full`
     (`✓`) entry triggers a footnote tag whose `footnote_sources` list is empty
     or points to a non-existent repo path, and confirm `site/scripts/check.ts`
     verifies every rendered anchor and link.
   - Add negative tests in `admin/test-lean-dependencies`,
     `admin/bench-report-test`, and `site/src/lib/` proving an unlinked
     non-audited footnote is rejected.
   - Verify with `just prove lean --changed` (if `benchmarks/lean-proofs/`
     schema updates) and `just ci`.

## Hosts

- linux - runs `admin/test-lean-dependencies`, `admin/bench-report-test`, site checks, and `just ci`

## Related

- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - parent foundation epic
- [The correctness post and rind.kixel.me are announced](/quest/m2/correctness-announcement.md) - relies on transparent non-audited proof links on `rind.kixel.me`
- [Tighten README positioning, fix broken proof links, and remove stale benchmark bullets](/quest/m0/readme-positioning-and-checked-claims.md) - aligns README proof claims and links
