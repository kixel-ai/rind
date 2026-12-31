# [S] Trim AGENTS.md, fold adapter rules, and guard private-repo leaks

## Goal

Shrink always-loaded `AGENTS.md` from ~6.1 KB to ~2.7–3.0 KB (>50% reduction) so it holds only durable engineering invariants that require judgment—cutting redundant, obvious, private, stateful, and mechanically enforced prose—while folding `.claude/rules/adapters.md` into `AGENTS.md` and adding an `admin/audit` guard against private-repo references:

- Cut rules already covered by global instructions, `quest context`, or mechanical checks: `Posting:`, `Org tooling:`, `PRs target main.`, redundant `Quests:` `quest context` line, and `Downstreams:` (which names private repositories `kixel-ai/kixel.ai` and `moq-dev/moq.pro` in a public repo).
- Add a mechanical `PRIVATE_REPO` check in `admin/audit` (`hygiene_errors`, with negative test in `admin/audit-test`) rejecting private org repo names (`kixel-ai/kixel.ai`, `moq-dev/moq.pro`) in tracked public files so they cannot creep back in.
- Replace stateful table/script/footnote/fork inventories (`HUMAN_REVIEWED_FOUNDATIONS`, `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, `PINNED_UPSTREAM`, `TRUST_FOOTNOTES`, `thirdparty/s2n-bignum`, `admin/lean_foundations.py`, `admin/kernel-replay.lean`, `admin/olean-audit.lean`, and per-bullet test/script file lists) with durable invariants linking `proofs/docs/trust-base.md` and `CONTRIBUTING.md`, including trimming any inline footnote/script lists introduced by [PR #3224](https://github.com/kixel-ai/rind/pull/3224).
- Clarify the LLM-generated project rule so it bars audited-foundation claims and external/marketing copy (`README.md`, landing pages) without falsely flagging technical audit/ledger references on `site/`.
- Fold `.claude/rules/adapters.md` (6 lines, 440 B; 0/184 auto-loads in recent Codex sessions on `azure-arm`) into a single self-contained bullet under `# Required` in `AGENTS.md`, delete `.claude/rules/adapters.md` and `.agents/rules`, and update every reference (`REVIEW.md`, `admin/audit`, and any live quests).
- Keep operational command rules (`quest gate`, `cargo nextest`, `just prove lean <Module>`, non-`x86_64` Kraken host checks, merge-queue proof-shard freshness) **out** of `AGENTS.md`—those are enforced mechanically by [guard-dev-commands](/quest/m0/guard-dev-commands.md), [PR #3255](https://github.com/kixel-ai/rind/pull/3255), and [PR #3267](https://github.com/kixel-ai/rind/pull/3267). Keep `#required` and `#development` anchors intact.

Non-goals: loosening any security, constant-time, zeroing, panic-freedom, or formal-verification invariant; adding prose for behaviors that belong in mechanical guards; editing `VISION.md` or `quest`-managed `.claude/skills/quest-*/SKILL.md` stubs; or restructuring `CONTRIBUTING.md` (handled in parallel by [split-contributing-docs](/quest/m0/split-contributing-docs.md)).

## Plan

Decided 2026-12-31 (maintainer, `/quest-plan` context audit): ✅ plan the `AGENTS.md` trim as an `[S]` `m0` quest waiting on [PR #3224](https://github.com/kixel-ai/rind/pull/3224) (avoiding `AGENTS.md:20-25` merge conflicts and trimming `#3224`'s inline footnote/script lists in one pass), fold `.claude/rules/adapters.md` into 1 sentence in `AGENTS.md` while deleting `.claude/rules/adapters.md` + `.agents/rules` to fix Codex's auto-load blind spot, and prefer mechanical guards ([guard-dev-commands](/quest/m0/guard-dev-commands.md) + `admin/audit` private-repo check) over keeping or adding operational prose in `AGENTS.md` (rejected: editing `AGENTS.md` inline before `#3224`; keeping `.claude/rules/adapters.md` separate; adding operational command prose to `AGENTS.md`; leaving `AGENTS.md` unchanged).

Implementation steps:

1. **Rewrite `AGENTS.md` (~2.7–3.0 KB target, preserving `# Required` and `# Development` anchors):**
   - Keep the short intro and links to `VISION.md`, `docs/architecture.md`, `docs/platforms.md`, and `CONTRIBUTING.md`.
   - Under `# Required` → `## Security & API`: keep only durable invariants—single backend per target; hostile-input panic freedom + bounded cost; constant time (no secret-dependent branch, memory index, or variable-time instruction); Wycheproof + differential `aws-lc-rs` (dev-dep) + independent Rust oracle + property/fuzz testing; monomorphic strictest standard-compliant core API (`aws-lc-rs` tiebreaker only, legacy/compat quirks isolated in `::legacy` or adapters); the exact zeroing boundary (wipe keys, keyed state, private-derived heap scratch, and RSA-OAEP plaintexts; leave ordinary plaintexts, digest contexts, and stack temporaries unwiped; keep built-in wipes in imported proven routines); `swole` against `main` and `aws-lc-rs`/`OpenSSL`/`BoringSSL`; and the folded 1-sentence `rind-*` adapter rule (separate `rind-<consumer>` crate, exact upstream provider API adding nothing, README lists unsupported items, divergences fixed in patch releases, concise differential parity tests over vendored suites). Omit raw test/script file lists (`rind-tests/tests/zeroing.rs`, `admin/ct-*`, etc.) already documented in `CONTRIBUTING.md` and enforced mechanically.
   - Under `# Required` → `## Formal Verification, TCB & Pruning`: keep Lean proof in same PR for new hot-tier/portable paths; ruthless TCB pruning and 20% unproven fast-path drop bar; LLM-generated project rule clarified for marketing copy vs technical audit/ledger pages; durable `✓` / trust-base rule aligned with post-`#3224` policy without hardcoded table/script/footnote lists (linking `proofs/docs/trust-base.md` and `CONTRIBUTING.md`); and the anti-loosening + negative-test rule.
   - Under `# Development`: cut `PRs target main.`, `Org tooling:`, `Downstreams:` (including private repos), `Posting:`, redundant `Quests:` `quest context` line, and stateful `thirdparty/s2n-bignum` path prose. Keep only the concise Lean check pointer (`just prove lean --changed`; fix failed nightlies before other proof work) and the 1-sentence upstream rule banning forks/expansions of trusted verifiers, specs, or ISA foundations (`Lean`, `Aeneas`, `Charon`, `Kraken`, `s2n-bignum`) and upstream feature requests just to unblock `rind` (linking `CONTRIBUTING.md#upstream`). Do **not** add prose for `quest gate`, `cargo nextest`, bare `lake build`, non-`x86_64` Kraken checks, or merge-queue proof checks (enforced mechanically).
2. **Delete `.claude/rules/adapters.md` + `.agents/rules`, add private-repo hygiene guard, and update references:**
   - Remove `.claude/rules/adapters.md`, the empty `.claude/rules/` directory, and the `.agents/rules` symlink.
   - Update `REVIEW.md:5` so it references `[AGENTS.md's Required rules](AGENTS.md#required)` alone (no broken `.claude/rules/adapters.md` link).
   - In `admin/audit`: remove `".claude/rules/*.md"` from `DOCS` (`admin/audit:652`), add a `PRIVATE_REPO` regex guard in `hygiene_errors` rejecting `kixel-ai/kixel.ai` and `moq-dev/moq.pro` in tracked public files (excluding `admin/audit` / `admin/audit-test`), and add a negative test in `admin/audit-test` proving a tracked file naming a private repo fails `admin/audit hygiene`.
   - Update `CONTRIBUTING.md:420` and `UPSTREAM.md:477` so neither dangles on the removed `Posting:` bullet in `AGENTS.md#development`, and update any still-open quests referencing `.claude/rules/adapters.md` (`quest/m4/c-abi/openssl-3-provider.md`, `quest/m4/c-abi/boringssl-libcrypto-dropin.md`, `quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md`, `quest/m0/fix-rsa-prime-floor-and-multiprime-der.md`) to cite `AGENTS.md`.
3. **Verify:**
   - Confirm `AGENTS.md` is ~2.7–3.0 KB and `rg -n 'adapters\.md|\.agents/rules|\.claude/rules|kixel\.ai|moq\.pro' --glob '!target' --glob '!thirdparty'` finds only the `admin/audit` guard and its negative test.
   - Run `quest check`, `admin/audit`, `admin/audit-test`, and `quest gate just ci` (`audit`, `audit-test`, `hygiene`, `quest`, `site`, `shell`).
   - Note: because this PR edits `AGENTS.md` (agent rules), its review will trigger `askFirst: agent_rules` and require maintainer approval before landing.

## Waiting

- kixel-ai/rind: [PR #3224](https://github.com/kixel-ai/rind/pull/3224) is resolved on `main` (it edits `AGENTS.md:20-25` and `CONTRIBUTING.md`; landing after `#3224` avoids merge conflicts and trims `#3224`'s inline footnote/script lists in one pass). Check with `gh pr view 3224 --repo kixel-ai/rind --json state`.

## Related

- [Enforce dev-command best practices with mechanical guards instead of AGENTS.md prose](/quest/m0/guard-dev-commands.md) - mechanical guards that let `AGENTS.md` omit operational command prose
- [Split CONTRIBUTING.md into a concise dev guide, docs/ci.md, and docs/releases.md](/quest/m0/split-contributing-docs.md) - parallel doc restructuring receiving trimmed path/tool details
- [Un-vendor thirdparty/s2n-bignum into admin/upstream plus a minimal patch overlay](/quest/m0/scope-diet/unvendor-s2n-bignum.md) - retires the vendored `thirdparty/s2n-bignum` path referenced in the current `AGENTS.md`
