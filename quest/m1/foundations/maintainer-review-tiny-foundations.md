# [XS] Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms

## Goal

After statement-level classification and `proofs/Foundations/` quarantine isolate the minimal definitions, the maintainer reviews the eligible tiny standard specs (RFC 9001 5-byte AES/ChaCha header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA) and quarantined minimal ABI call axioms (`sysv_x86_64_call` / `aapcs64_call` statement definitions), approves their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` via a bot-opened PR, confirms GitHub rulesets enforce `.github/CODEOWNERS` with no merge-queue App bypass on trust-boundary paths, and refreshes `benchmarks/lean-proofs.json` and `benchmarks/verified.toml`.

Non-goals: reviewing `Rind.Der` or ISA models, which remain mechanically grounded.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ only the maintainer (never an agent) signs off entries in `HUMAN_REVIEWED_FOUNDATIONS`, and trust-boundary PRs are opened from a bot account so `@kixelated` can submit the required GitHub CODEOWNERS approval without hitting self-approval deadlock or granting the queue App a bypass.

- Wait for all three required quests so file paths under `proofs/Foundations/` and statement-level dependency closures are stable before computing hashes (avoiding double review when `quarantine-layout` moves files).
- Open a bot-authored PR adding the verified reviewer (`@kixelated`), date, and transitive-closure SHA-256 digests in `HUMAN_REVIEWED_FOUNDATIONS`, have `@kixelated` review each definition and approve the PR, verify GitHub rulesets require `.github/CODEOWNERS` review on trust-boundary paths with no queue-App bypass (following the `repo-settings` policy), and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, `docs/benchmarks.md`, and `benchmarks/report.json`.

## Waiting

- Maintainer (action): inspect the eligible tiny standard specs and quarantined minimal ABI call axioms, approve their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` on a bot-opened PR, and configure GitHub rulesets to enforce `.github/CODEOWNERS` on trust-boundary paths with no queue-App bypass (agents cannot self-approve human foundation reviews or change repository rulesets without maintainer action). Check: `admin/ledger check` passes with the signed hashes and `gh api repos/kixel-ai/rind/rulesets` shows code-owner review required on `main` without bypass for trust-boundary paths.

## Required

- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, and hash-pinned human review for tiny specs and minimal ABI axioms](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - provides the transitive hash-pinned review registry and `.github/CODEOWNERS`
- [Classify proof marks from statement-level dependencies and publish full blocker burndown](/quest/m1/foundations/statement-level-trust-and-burndown.md) - strips proof scripts out of the reviewed statement closure
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - moves minimal specs and ABI axioms to their final paths so pinned hashes do not churn immediately after review
