# [XS] Maintainer signs CrtRelations and x962Hybrid

## Goal

`@kixelated` has read `CrtRelations` (`Rind.RsaCrt:rind.spec.rsa.CrtRelations`, 3 lines without comments, against RFC 8017 section 3.2) and `x962Hybrid` (`Rind.X86_64.P256Signature:rind.x86_64.x962Hybrid`, 2 lines without comments, against ANSI X9.62's hybrid point encoding), and signed their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` as `tiny-spec`, so `Rind.RsaCrt` and `Rind.X86_64.P256Signature` leave `SPECS_AWAITING_GROUNDING`.

Non-goal: a `✓` for RSA CRT or NIST curve rows, which still wait on their other foundations. All other entries originally tracked in [#2610](https://github.com/kixel-ai/rind/issues/2610) (ML-KEM and ML-DSA) and [#2608](https://github.com/kixel-ai/rind/issues/2608) (HACL* P-256 and AFP P-384/P-521 + digest conversions) already landed in [rind#2663](https://github.com/kixel-ai/rind/pull/2663), [rind#2685](https://github.com/kixel-ai/rind/pull/2685), [rind#2657](https://github.com/kixel-ai/rind/pull/2657), [rind#2674](https://github.com/kixel-ai/rind/pull/2674), and [rind#2677](https://github.com/kixel-ai/rind/pull/2677).

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ add `CrtRelations` (`Rind.RsaCrt:rind.spec.rsa.CrtRelations`) and `x962Hybrid` (`Rind.X86_64.P256Signature:rind.x86_64.x962Hybrid`) to the `tiny-spec` signing list so `@kixelated` can read and sign their hashes in `HUMAN_REVIEWED_FOUNDATIONS` with `admin/foundation-sources.toml`, removing both from `SPECS_AWAITING_GROUNDING` (rejected: waiting for audited upstream specs; closing and leaving RSA CRT and hybrid-encoding rows at `?`).

- Ask separately from the [remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md), so neither holds up the other; [rind#2702](https://github.com/kixel-ai/rind/pull/2702) already allows a signature to precede its `✓`.
- [ground-or-prep-hot-tier-specs](/quest/m1/foundations/ground-or-prep-hot-tier-specs.md) does the preparation, since it waits on nobody; only the signature waits here. It adds the `admin/foundation-sources.toml` entries (linking `proofs/Rind/RsaCrt.lean:24-26` to `RFC 8017, section 3.2`, and `proofs/Rind/X86_64/P256Signature.lean:144` via a pinned GitHub link stating ANSI X9.62's `0x06`/`0x07` hybrid form, an `unknown:` note, or an extended `STANDARD` pattern in `admin/foundation_sources.py` so `admin/ledger check` accepts it), computes the transitive-closure digests as [signed foundations](/CONTRIBUTING.md#signed-foundations) describes, and opens a bot-authored PR for `@kixelated` to inspect and approve.

## Waiting

- Maintainer (action): read `CrtRelations` (`proofs/Rind/RsaCrt.lean:24-26`) against RFC 8017 section 3.2 and `x962Hybrid` (`proofs/Rind/X86_64/P256Signature.lean:144`) against ANSI X9.62's hybrid point encoding, and approve their hashes in `HUMAN_REVIEWED_FOUNDATIONS` on the bot PR [ground-or-prep-hot-tier-specs](/quest/m1/foundations/ground-or-prep-hot-tier-specs.md) opens. Check: `admin/ledger check` passes with `Rind.RsaCrt` and `Rind.X86_64.P256Signature` gone from `SPECS_AWAITING_GROUNDING`.

## Closes

- [#2608](https://github.com/kixel-ai/rind/issues/2608)
- [#2610](https://github.com/kixel-ai/rind/issues/2610)

## Related

- [Maintainer signs X-Wing's spec](/quest/m2/tcb/spec-grounding/xwing.md) - same `tiny-spec` signing pattern
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the other tiny specs
