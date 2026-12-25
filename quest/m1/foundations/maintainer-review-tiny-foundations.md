# [XS] Maintainer reviews and hash-pins the post-quarantine wave of tiny specs, generic ABI rules, and reached closures

## Goal

After statement-level classification, `proofs/Foundations/` quarantine, and the generic calling-convention descriptor replace the 35 bespoke `*Binding.lean` files, the maintainer reviews the post-quarantine wave of non-upstream declarations reached by newly promotable `✓` entries—eligible tiny standard specs (RFC 9001 5-byte AES/ChaCha header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA), the two quarantined generic ABI calling-convention rules (`SysV` and `Aapcs64`, ~100 LOC each) plus their ~5-line `CallDesc` descriptors, and any reached `api-policy` (`KeyOk`, `PrivKeyOk`), `routine-contract`, `core-or-shim`, `transliterated-spec`, `quoted-upstream-axiom`, or `generated-hol-axiom` entries—approves their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` via a bot-opened PR, and refreshes `benchmarks/lean-proofs.json` and `benchmarks/verified.toml`.

Non-goals: signing off today's five live `✓` entries' six HOL axioms and reached specs/shims (split out to run immediately in [maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md)), signing bespoke `*Binding.lean` files scheduled for deletion, or reviewing `Rind.Der`'s specs or ISA models, which remain mechanically grounded.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ only the maintainer (never an agent) signs off entries in `HUMAN_REVIEWED_FOUNDATIONS`, and trust-boundary PRs are opened from a bot account so `@kixelated` can submit the required GitHub CODEOWNERS approval without hitting self-approval deadlock or granting the queue App a bypass.

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ split immediate sign-off for today's live `✓` entries into [maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md) so they don't wait on `quarantine-layout`, and wait on [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) here so `@kixelated` signs the two ~100-line generic ABI rules once instead of 35 bespoke `*Binding.lean` files that get deleted (rejected: holding all sign-offs behind `quarantine-layout`; signing bespoke bindings before migration).

Decided 2026-12-23 (maintainer): ✅ add an eighth category, `quoted-upstream-axiom`, for the axioms that quote fiat-crypto's, Vale's, SAW's and NSym's theorems. `proofs/allowed-axioms.jsonl` pins each one's name and `admin/proof-quotes` checks its quote, so the signature covers how rind restated it. It must link the upstream theorem (rejected: widening `generated-hol-axiom`, whose statements `admin/hol-axioms` writes; exempting them as pinned quotes, which leaves nobody signing the hand-written restatement).

- No ABI axiom can be signed today, because each one's type reaches an instruction model (`RindIsa`, VG's, or `ArmPilot`), which `admin/lean_dependencies.py` refuses. A generic rule must reach only audited ISA semantics ([armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md), [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) before it can be.
- The portable backend's AES-GCM and AES header protection, like armv7's AES, state their round keys through `Rind.AesSbox`'s `bsByte`, how eight bitsliced words hold a byte. `admin/lean-reviewed` does not list that module, which blocks a `✓` before any signature counts. The maintainer reads it with the other small definitions before it is listed.
- Wait for both required quests so file paths under `proofs/Foundations/`, statement-level closures, and the two generic ABI rules are stable before computing hashes.
- Open a bot-authored PR adding the verified reviewer (`@kixelated`), date, and transitive-closure SHA-256 digests in `HUMAN_REVIEWED_FOUNDATIONS` across every category reached by the post-quarantine wave, have `@kixelated` review each definition and approve the PR, and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, `docs/benchmarks.md`, and `benchmarks/report.json`.

## Waiting

- Maintainer (action): inspect the post-quarantine wave's eligible tiny standard specs, the two quarantined generic ABI rules (`SysV` and `Aapcs64`), and any reached API policies, routine contracts, shims, or generated HOL or quoted upstream axioms, and approve their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` on a bot-opened PR. Check: `admin/ledger check` passes with the signed hashes.

## Required

- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - moves minimal specs and ABI rules to their final paths so pinned hashes do not churn immediately after review
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - collapses 35 bespoke `*Binding.lean` files into the two ~100-line generic rules signed here

## Related

- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - signs off today's five live `✓` entries without waiting on quarantine
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures no legacy ABI axiom constructor is vacuous during migration
