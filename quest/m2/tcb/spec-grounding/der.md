# [XS] Retire is_zero and into_public hand models in Rind.Der.FunsExternal

## Goal

Translate `crate::low::ct`'s `is_zero` and `into_public` in `Rind.Der` and remove their hand models from `Rind.Der.FunsExternal` (retaining or sharing only the `opaque_u64` compiler-barrier model from `rind/src/low/ct.rs:126-127` that Aeneas cannot translate), while keeping `Rind.Der.{Oid,Keys,EcdsaSig}` in `SPECS_AWAITING_GROUNDING` (disclosed via footnote `⁴`) for the RFC schemas EverParse lacks.

Non-goals: changing which encodings rind accepts relative to `aws-lc-rs`, eliminating `opaque_u64`'s `asm!`/`black_box` compiler-barrier model, or removing `Rind.Der.{Oid,Keys,EcdsaSig}` from `SPECS_AWAITING_GROUNDING` without an audited upstream schema formalization (`AGENTS.md`).

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ keep `Rind.Der` mechanically grounded (`UNSIGNABLE`) and replace `rind/src/high/asn1.rs`'s macro DSL with a macro-free slice cursor, grounded against a publicly maintained upstream X.690 formalization (rejected: letting a human sign `Rind.Der`'s rules as `tiny-spec`; leaving `Rind.Der` ungrounded behind the `Rind.Der.FunsExternal` carve-out).

[rind#3130](https://github.com/kixel-ai/rind/pull/3130) and [rind#3247](https://github.com/kixel-ai/rind/pull/3247) did that: every reader uses `rind/src/high/asn1/der.rs`, and `Rind/Der/X690.lean` proves each equal to `Rind.EverParseDer`, which transliterates EverParse's ASN1*, up to the cursor's 65539 bytes. EverParse's commits from 2026 on are LLM-assisted, so do not move the pin past `de81a0f33893b61309ee78c583f47bf35b7648e8` without a new review.

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ keep footnote `⁴` (`SPECS_AWAITING_GROUNDING`) for the RFC schemas EverParse lacks (`integerPair`, `rsaPrivateKey`, `ecPrivateKey`, `oneAsymmetricKey`, `mlDsaPrivateKey`, `ecAlgorithms`, `rsaAlgorithms`) and immediately finish the remaining `Rind.Der.FunsExternal` cleanup:

1. Translate `crate::low::ct`'s `is_zero` and `into_public` in `Rind.Der`, removing their hand models from `Rind.Der.FunsExternal` and keeping/sharing only the `opaque_u64` barrier model (`rind/src/low/ct.rs:126-127`).
2. Verify with `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Charon/Aeneas extraction and Lean proof checking run on Linux

## Related

- [Ground Rind-authored specs in publicly maintained upstream specs](/quest/m2/tcb/spec-grounding/README.md) - parent epic tracking `SPECS_AWAITING_GROUNDING` burn-down
- [Trim Core/FunsExternal shims and DerLink](/quest/m1/foundations/trim-core-shims-and-retire-graph-alias.md) - sibling hand-model cleanup
