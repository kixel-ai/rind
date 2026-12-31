# [S] Split CONTRIBUTING.md into a concise dev guide, docs/ci.md, and docs/releases.md

## Goal

Restructure the 35.8 KB (479-line) `CONTRIBUTING.md`—which recent transcripts show agents almost never read (1 explicit `Read` across ~700 5-day Claude sessions)—into a short, scannable daily developer guide plus two dedicated operational runbooks, with every internal, quest, script, and site link updated cleanly:

- Add a **Quick Commands** table right at the top of `CONTRIBUTING.md` (`quest gate`, `just check`, `just ci`, `just test`, `cargo nextest run --cargo-profile test-fast`, `just prove lean <Module>` / `--changed`, `swole`, and CT tools), keeping Getting oriented, Building and testing, Running the tools, Benchmark proof marks, Signed foundations (or Axioms and footnotes if [PR #3224](https://github.com/kixel-ai/rind/pull/3224) has landed), Commits & PRs, AI, Vulnerabilities, and Upstream intact—preserving all authoritative rules and the `#building-and-testing`, `#running-the-tools`, `#benchmark-proof-marks`, `#prs`, `#upstream`, and `#signed-foundations` / `#axioms-and-footnotes` anchors without deleting or paraphrasing them.
- Move `## Scheduled workflows` (lines 354–394, including `Benchmark runners` and `Proofs on public-async-arm64`) and `## Merge queue` (lines 395–406) into `docs/ci.md`.
- Move `# Releases` (lines 437–479: `release-plz`, `crate-attest.yml`, `just release-check`, adapter semver rules, crates.io trusted publishing) into `docs/releases.md`.
- Update `docs/README.md`, `docs/stability.md`, `CONTRIBUTING.md` cross-links, live quests referencing `CONTRIBUTING.md#releases` (`quest/m4/rind-rustls-0.24.md`, `quest/m4/publish-internal-crates.md`), `site/inputs.txt`, and `quest.toml` (`[tests.site]`) so `admin/audit`, `sh/test_affected.py`, `quest check`, and `site/scripts/check.ts` all pass with zero broken links.

Non-goals: rewriting historical `CHANGELOG.md` prose that mentions "CONTRIBUTING.md's Releases section", changing release or CI policies themselves, or editing `AGENTS.md` / `.claude/rules/adapters.md` (owned by [trim-agents-md-and-fold-adapter-rules](/quest/m0/trim-agents-md-and-fold-adapter-rules.md)).

## Plan

Decided 2026-12-31 (maintainer, `/quest-plan` context audit): ✅ plan a parallel `[S]` `m0` quest to split `CONTRIBUTING.md` by adding a top Quick Commands table and extracting the CI/merge-queue and release runbooks (~96 lines) into `docs/ci.md` and `docs/releases.md`, keeping the remaining authoritative dev/proof sections and anchors intact and updating all ~20 repo/site links (rejected: adding only a top Quick Commands table without splitting; skipping `CONTRIBUTING.md` changes).

Implementation steps:

1. **Create `docs/ci.md` and `docs/releases.md` and tighten `CONTRIBUTING.md`:**
   - Extract `## Scheduled workflows` (with `### Benchmark runners` and `### Proofs on public-async-arm64`) and `## Merge queue` verbatim into `docs/ci.md`, fixing any relative paths (e.g. `.github/workflows/...` → `../.github/workflows/...`, `quest.toml` → `../quest.toml`, `docs/...` → sibling filenames, `CONTRIBUTING.md` → `../CONTRIBUTING.md`).
   - Extract `# Releases` verbatim into `docs/releases.md`, fixing relative paths (`docs/stability.md` → `stability.md`, `docs/benchmarks.md` → `benchmarks.md`, etc.).
   - Add a crisp **Quick Commands** table at the top of `CONTRIBUTING.md` covering `quest gate`, `just check`, `just ci`, `just test <family>`, `cargo nextest run --cargo-profile test-fast`, `just prove lean <Module>` / `--changed`, `swole`, and CT tools, and replace the moved sections with one-line pointers to `docs/ci.md` and `docs/releases.md`. Preserve any changes already landed on `main` from [PR #3224](https://github.com/kixel-ai/rind/pull/3224) or [PR #3255](https://github.com/kixel-ai/rind/pull/3255).
2. **Update indexes, links, and site/CI inputs:**
   - Add `docs/ci.md` and `docs/releases.md` to `docs/README.md` and refresh the `CONTRIBUTING.md` description there.
   - Update `docs/stability.md:15,21` (`../CONTRIBUTING.md#releases` → `releases.md`) and any other non-CHANGELOG links to moved `#releases`, `#scheduled-workflows`, `#benchmark-runners`, `#proofs-on-public-async-arm64`, or `#merge-queue` anchors across `docs/`, `proofs/`, `admin/`, `site/`, and `quest/` (`quest/m4/rind-rustls-0.24.md`, `quest/m4/publish-internal-crates.md`).
   - Check `site/inputs.txt` and `quest.toml` (`[tests.site]` `paths`) and update both in lockstep if `site/` references `docs/ci.md` or `docs/releases.md` (verified by `sh/test_affected.py`).
3. **Verify:**
   - Run `rg -n 'CONTRIBUTING\.md#(releases|scheduled-workflows|merge-queue|benchmark-runners|proofs-on-public-async-arm64)' --glob '!target' --glob '!thirdparty'` to confirm zero stale links remain.
   - Run `quest check`, `admin/audit`, `python3 sh/test_affected.py`, and `quest gate just ci` (`audit`, `hygiene`, `quest`, `shell`, `site`).

## Related

- [Trim AGENTS.md, fold adapter rules, and guard private-repo leaks](/quest/m0/trim-agents-md-and-fold-adapter-rules.md) - trims tool/path inventories out of `AGENTS.md` that belong in `CONTRIBUTING.md`
- [Enforce dev-command best practices with mechanical guards instead of AGENTS.md prose](/quest/m0/guard-dev-commands.md) - adds the dev-shell guards and auto-gating documented in the Quick Commands table
