# [XS] Maintainer reviews and hash-pins the foundations of today's live ✓ entries

## Goal

Immediately after `.github/CODEOWNERS` and transitive-closure hash pinning land—without waiting on `quarantine-layout` or ABI axioms—the maintainer reviews and signs off in `HUMAN_REVIEWED_FOUNDATIONS` (via a bot-opened PR approved by `@kixelated` with no merge-queue App bypass) every non-upstream Lean item reached by today's four live `✓` entries (`aarch64 x25519-ecdh`, `aarch64 sha3`, `x86_64 sha3` added by [kixel-ai/rind#2542](https://github.com/kixel-ai/rind/pull/2542), and `portable sha3`): the six generated HOL Light axioms (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`), their reached transliterated specs (`HolX25519`, `Keccak`), and their reached slice of `Rind/Core.lean` and `Dispatch.lean`, and confirms GitHub rulesets enforce `.github/CODEOWNERS` on trust-boundary paths with no queue-App bypass.

Non-goals: signing off post-quarantine tiny specs or ABI call axioms (tracked in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), or reviewing `Rind.Der` or ISA models.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ split immediate human sign-off for today's live `✓` entries away from `quarantine-layout` and ABI axioms so our live `✓` marks carry real maintainer signatures over their generated HOL axioms and reached specs/shims right away (rejected: holding all sign-off behind `quarantine-layout`).

- Print the exact statement/axiom transitive closure of `aarch64 x25519-ecdh`, `aarch64 sha3`, `x86_64 sha3`, and `portable sha3` using `admin/lean_dependencies.py` once statement-level classification and `HUMAN_REVIEWED_FOUNDATIONS` land.
- Open a bot-authored PR populating `HUMAN_REVIEWED_FOUNDATIONS` with the verified reviewer (`@kixelated`), review date, upstream links/pins, and transitive-closure SHA-256 digests for every non-upstream Lean item in those four closures.
- Have `@kixelated` inspect each declaration against its upstream theorem/spec/Rust source, approve the bot-opened PR, confirm GitHub rulesets enforce `.github/CODEOWNERS` on trust-boundary paths with no queue-App bypass (following `repo-settings`), and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, and `docs/benchmarks.md` (keeping compatible with [rerun-upstream-hol-proofs](/quest/m1/foundations/rerun-upstream-hol-proofs.md)).

## Role

- advice - human review of the exact axiom, spec, and shim closures behind live `✓` entries

## Waiting

- Maintainer (action): inspect the six generated HOL Light axioms, reached transliterated specs (`HolX25519`, `Keccak`), and reached `Core.lean`/dispatch shims for today's four live `✓` entries, approve their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` on a bot-opened PR, and configure GitHub rulesets to enforce `.github/CODEOWNERS` on trust-boundary paths with no merge-queue App bypass. Check: `admin/ledger check` passes with the signed hashes and `gh api repos/kixel-ai/rind/rulesets` shows code-owner review required on `main` without bypass for trust-boundary paths.

## Required

- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, upstream metadata, and hash-pinned human review for all non-upstream ✓ foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - provides `HUMAN_REVIEWED_FOUNDATIONS`, transitive hashing, and `.github/CODEOWNERS`
- [Classify proof marks from statement-level dependencies and publish full blocker burndown](/quest/m1/foundations/statement-level-trust-and-burndown.md) - isolates statement-level closures so only reached declarations need review

## Related

- [Rerun upstream HOL Light proofs for every HOL axiom under ✓](/quest/m1/foundations/rerun-upstream-hol-proofs.md) - replays the six upstream HOL Light proofs locally
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - renders these signed declarations verbatim on `rind.kixel.me`
- [Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - covers the post-quarantine wave
