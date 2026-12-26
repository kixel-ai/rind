# [XS] Maintainer signs remaining short HPKE spec definitions

## Goal

`@kixelated` has read the remaining short HPKE spec definitions not covered by HACL*'s `Spec.Agile.HPKE` (P-384 and P-521 DHKEM scalar derivation `scalarValue`, `candidate`, `deriveNist` in `Rind.Exec.HpkeSpec`; post-quantum KEM seed derivation `deriveSeedInput` in `Rind.Exec.HpkeSpec`; the general suite-ID definitions `kemSuiteId`, `hpkeSuiteId`, and `extractAndExpand`; the DHKEM shared secret `transcript` in `Rind.X86_64.HpkeConstructors`; and the export-only suite ID and secret, `exportOnlySuiteId` and `exportOnlySecret`), and signed their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` as `tiny-spec`, removing those entries from `SPECS_AWAITING_GROUNDING`.

Non-goals: grounding or wiring the published P-256 and X25519 HPKE rows (including P-256/X25519 export-only, which `proofs/Rind/HaclHpke.lean` already covers via `idAead .exportOnly` and `keyScheduleEnd_eq`) onto HACL*'s `Spec.Agile.HPKE` (tracked independently in [hpke-hacl](/quest/m1/foundations/hpke-hacl.md)), or promoting HPKE rows to `✓` before their other foundations are signed.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ allow `@kixelated` to read and sign the remaining short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only) in `Rind.Exec.HpkeSpec` and `Rind.X86_64.HpkeConstructors` as `tiny-spec` in `HUMAN_REVIEWED_FOUNDATIONS`, separately from wiring P-256 and X25519 HPKE rows onto HACL* (rejected: wiring P-256/X25519 only while waiting on audited upstream sources for P-384/P-521/PQ; leaving [#2609](https://github.com/kixel-ai/rind/issues/2609) unimported).

- Run independently of [hpke-hacl](/quest/m1/foundations/hpke-hacl.md) and the [remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md); [rind#2702](https://github.com/kixel-ai/rind/pull/2702) already lets a signature precede its `✓`.
- [rind#2831](https://github.com/kixel-ai/rind/pull/2831) did the preparation. It took `transcript` over an abstract PRF, deleted `seedBytes` for `shake256` and `deriveSeedInput`, and split `exportOnlySuiteId` and `exportOnlySecret` out of `ExportOnly`, whose claim about Rust state is now a routine contract. `admin/foundation-sources.toml` links each definition, and all it rests on, to its source. The largest closure is 41 of `tiny-spec`'s 100 lines, and the PR's description lists the digests.
- Open a bot-authored PR that adds the signatures `@kixelated` accepts, as [signed foundations](/CONTRIBUTING.md#signed-foundations) describes, for `@kixelated` to approve.
- Include `scalarValue` alongside `candidate` and `deriveNist`: `candidate` calls it for P-384 and P-521 too. It has left `SPECS_AWAITING_GROUNDING`, since `proofs/Rind/HaclHpke.lean` proves it equal to HACL*'s `nat_from_intseq_be` on every input, but still needs its signature. X25519 never uses it; leave only `deriveX25519` in `SPECS_AWAITING_GROUNDING` if [hpke-hacl](/quest/m1/foundations/hpke-hacl.md) has not yet removed it.

## Waiting

- Maintainer (action): read the remaining short HPKE definitions in `proofs/Rind/Exec/HpkeSpec.lean` and `proofs/Rind/X86_64/HpkeConstructors.lean` against RFC 9180 and `draft-ietf-hpke-pq`, and approve their hashes in `HUMAN_REVIEWED_FOUNDATIONS` on the bot-authored PR this quest opens. Check: `admin/ledger check` passes with the signed HPKE entries gone from `SPECS_AWAITING_GROUNDING`.

## Related

- [Wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems](/quest/m1/foundations/hpke-hacl.md) - wires published P-256/X25519 HPKE rows onto HACL*'s `Spec.Agile.HPKE`
- [Maintainer signs X-Wing's spec](/quest/m2/tcb/spec-grounding/xwing.md) - same `tiny-spec` signing pattern
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the other tiny specs
