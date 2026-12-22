# [M] Add trust-boundary CODEOWNERS, s2n-bignum fork guard, and hash-pinned human review for tiny specs and minimal ABI axioms

## Goal

Protect Rind's trust-boundary and proof-evidence files with `.github/CODEOWNERS` (designed for bot-opened PRs approved by `@kixelated` with no merge-queue App bypass), exclude fork-modified and peephole-rewritten `s2n-bignum` HOL Light axioms (`mlkem_reduce_generated`, `mlkem_tobytes_generated`, `bignum_mul_p521_spec_generated`) structurally in `admin/lean_dependencies.py` using `thirdparty/s2n-bignum/RIND.md` (`self.fork`) and `peephole` without overloading `rind = true`, and implement transitive-closure content-hash-pinned human-reviewed foundation records in `admin/lean_foundations.py` restricted strictly to tiny standard specs and quarantined minimal ABI call axioms—updating `AGENTS.md` to record the revised foundation rule.

Non-goals: signing off the actual maintainer reviews in this PR (tracked in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), or allowing `Rind.Der` or ISA models to earn `✓` via human review.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit, amending the 2026-12-20 strict external-only rule in `AGENTS.md` and `quest/m1/foundations/README.md`):
- ✅ Allow content-hash-pinned maintainer review under `.github/CODEOWNERS` for tiny standard specs (e.g., RFC 9001 5-byte header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA) and quarantined minimal ABI call axioms (`sysv_x86_64_call` / `aapcs64_call` statement definitions stripped of proof helpers) only, while keeping `Rind.Der` and all ISA models mechanically grounded (rejected: keeping external-only for tiny specs and minimal ABI axioms; allowing `Rind.Der` via human review).
- ✅ Enforce `.github/CODEOWNERS` on trust-boundary and proof-evidence files using bot-opened PRs approved by `@kixelated` with **no** merge-queue App bypass on those paths, avoiding GitHub's sole-owner self-approval deadlock (rejected: advisory-only CODEOWNERS; allowing `@kixelated`-authored PRs to stall or bypassing via the queue App).

- **Trust-boundary `.github/CODEOWNERS`:**
  - Add `.github/CODEOWNERS` assigning `@kixelated` to every file that can alter proof marks or trust rules on its own: `.github/CODEOWNERS`, `admin/lean-reviewed`, `admin/lean_foundations.py`, `admin/lean_dependencies.py`, `admin/ledger`, `admin/kernel-replay.lean`, `admin/bench-report`, `proofs/allowed-axioms.jsonl`, `admin/hol-axioms*.toml`, `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, and `proofs/Foundations/`.
  - Document the bot-opened PR workflow (e.g., PRs editing trust-boundary paths are opened by a bot account so `@kixelated` can submit the required GitHub CODEOWNERS approval, with no merge-queue App bypass on those paths).
- **Structural `s2n-bignum` fork & peephole guard (`admin/lean_dependencies.py` + `admin/ledger`):**
  - Do **not** set `rind = true` on `mlkem_reduce_generated`, `mlkem_tobytes_generated`, or `bignum_mul_p521_spec_generated` (`admin/hol-axioms:1148, 4094` uses `rind = true` as the local-proof loader for `proofs/hol-light/<arch>/` and rejects `x86/proofs/*.ml` paths).
  - Instead, share `admin/hol-axioms:1158-1174`'s `RIND.md` `## Changed files` parsing (`self.fork`) with `admin/lean_dependencies.py:97-111` (`audited_axioms()`), and exclude from `audited_axioms()` every `admin/hol-axioms*.toml` entry that has **any** of: `entry.get("rind")`, `entry.get("peephole")`, or a `file` / assembly source listed in `thirdparty/s2n-bignum/RIND.md`.
  - This automatically reclassifies `mlkem_reduce_generated`, `mlkem_tobytes_generated`, and `bignum_mul_p521_spec_generated` as unaudited without breaking the HOL Light proof loader, and makes future fork-edited or peephole-rewritten axioms impossible to misclassify.
  - Add regression tests in `admin/test-lean-dependencies` and `admin/ledger-test` confirming fork-modified and peephole entries are excluded from `audited_axioms()`.
- **Transitive-closure content-hash-pinned human-reviewed foundation records (`admin/lean_foundations.py`, `admin/lean_dependencies.py`, `admin/ledger`):**
  - Add a dedicated, initially empty `HUMAN_REVIEWED_FOUNDATIONS` registry in `admin/lean_foundations.py` (or a sibling manifest under `CODEOWNERS`) recording: canonical module/definition, category (`tiny-spec` or `minimal-abi-axiom`), reviewer (`@kixelated`), review date, justification, and SHA-256 digest.
  - **Transitive closure hashing:** compute and pin the SHA-256 digest over the **entire transitive closure of non-upstream definitions** reached by the reviewed declaration (or require every called non-upstream definition to be either already grounded or itself hash-pinned), so editing a helper in another file (e.g., `nist.ecdsaSign` in `proofs/Rind/Spec.lean` called by `ecdsaP384Sign` in `proofs/Rind/Nist.lean`) immediately invalidates the hash and drops the mark back to `?` until re-reviewed under `CODEOWNERS`.
  - Enforce mechanically in `admin/ledger` and `admin/lean_dependencies.py`:
    1. Any transitive-closure hash mismatch fails/invalidates the review and reverts the mark to `?`.
    2. Entries are hard-rejected for `Rind.Der.*`, `proofs/verified-garbage/`, `proofs/Foundations/Isa/`, `RindIsa`, `ArmPilot`, `proofs/curve25519-dalek/`, `proofs/elliptic-curve/`, and any closure exceeding a tight declaration-LOC cap so large specs or ISA models can never slip in.
    3. Entries publish transparently in the TCB & Axiom Ledger and `/rigor#foundations` as human-reviewed simple foundations distinct from upstream-audited foundations.
- **Update policy docs & tests:**
  - Update `AGENTS.md` (Required section) to record the 2026-12-21 amendment alongside the `CODEOWNERS` and transitive-hash requirements.
  - Add unit tests in `admin/test-lean-dependencies` and `admin/ledger-test` for valid transitive hash-pinned entries, invalidation when an indirect helper definition changes, and hard rejection of `Rind.Der.*` / ISA modules; run `just ci`.

## Role

- advice - defines trust-boundary enforcement rules, transitive-closure hashing, and `AGENTS.md` foundation policy

## Related

- [Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - performs the actual human sign-off once this machinery lands
- [Classify proof marks from statement-level dependencies and publish full blocker burndown](/quest/m1/foundations/statement-level-trust-and-burndown.md) - isolates statement-level definitions so minimal ABI axioms stay tiny
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the quarantined minimal specs and ABI axioms
