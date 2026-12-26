# [XS] Maintainer signs remaining short HPKE spec definitions

## Goal

`@kixelated` has read the remaining short HPKE spec definitions not covered by HACL*'s `Spec.Agile.HPKE` (P-384 and P-521 DHKEM scalar derivation `scalarValue`, `candidate`, `deriveNist` in `Rind.Exec.HpkeSpec`; post-quantum KEM seed derivation `deriveSeedInput` in `Rind.Exec.HpkeSpec`; the general suite-ID definitions `kemSuiteId`, `hpkeSuiteId`, and `extractAndExpand`; and what [ground-or-prep-hot-tier-specs](/quest/m1/foundations/ground-or-prep-hot-tier-specs.md) leaves of `seedBytes`, `transcript`, and `ExportOnly` once they fit `tiny-spec`'s 100-line closure cap), and signed their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` as `tiny-spec`, removing those entries from `SPECS_AWAITING_GROUNDING`.

Non-goals: grounding or wiring the published P-256 and X25519 HPKE rows (including P-256/X25519 export-only, which `proofs/Rind/HaclHpke.lean` already covers via `idAead .exportOnly` and `keyScheduleEnd_eq`) onto HACL*'s `Spec.Agile.HPKE` (tracked independently in [hpke-hacl](/quest/m1/foundations/hpke-hacl.md)), or promoting HPKE rows to `✓` before their other foundations are signed.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ allow `@kixelated` to read and sign the remaining short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only) in `Rind.Exec.HpkeSpec`, `Rind.X86_64.HpkeConstructors`, and `Rind.X86_64.HpkeSetup` as `tiny-spec` in `HUMAN_REVIEWED_FOUNDATIONS`, separately from wiring P-256 and X25519 HPKE rows onto HACL* (rejected: wiring P-256/X25519 only while waiting on audited upstream sources for P-384/P-521/PQ; leaving [#2609](https://github.com/kixel-ai/rind/issues/2609) unimported).

- Run independently of [hpke-hacl](/quest/m1/foundations/hpke-hacl.md) and the [remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md); [rind#2702](https://github.com/kixel-ai/rind/pull/2702) already lets a signature precede its `✓`.
- [ground-or-prep-hot-tier-specs](/quest/m1/foundations/ground-or-prep-hot-tier-specs.md) does the preparation, since it waits on nobody: it restates the definitions below, links each to its RFC 9180 section or pinned `draft-ietf-hpke-pq` source in `admin/foundation-sources.toml`, and opens the bot-authored PR. Only the signature waits here.
- Measure each declaration's transitive-closure line count first, as [signed foundations](/CONTRIBUTING.md#signed-foundations) describes: `CATEGORIES["tiny-spec"]` in `admin/lean_foundations.py` caps each closure at 100 lines. Definitions generic over `prf` (`scalarValue`, `candidate`, `deriveNist`, `deriveSeedInput`, `kemSuiteId`, `hpkeSuiteId`, `extractAndExpand`) should fit directly. Three do not:
  - `transcript` (`Rind.X86_64.HpkeConstructors`) dispatches through `hmacOf` to the concrete hash specs, so restate it over an abstract PRF.
  - `seedBytes` (`Rind.X86_64.HpkeConstructors`) applies the concrete `shake256`, which reaches all of Keccak. State the theorems over `shake256` and `deriveSeedInput` directly and delete it, or take the XOF as a parameter.
  - `ExportOnly` (`Rind.X86_64.HpkeSetup`) reaches `KeyOf`'s midstate invariants through `ExporterOf` as well as `hmacOf`, so an abstract PRF alone is not enough. Split out the RFC 9180 part, the suite ID with AEAD `0xffff` and `scheduleExporterSecret` over an abstract PRF, as the signed spec, and leave `ExporterOf`'s claim about Rust state outside it, as `Ready` does.
- Include `scalarValue` alongside `candidate` and `deriveNist`: `candidate` calls it for P-384 and P-521 too. It has left `SPECS_AWAITING_GROUNDING`, since `proofs/Rind/HaclHpke.lean` proves it equal to HACL*'s `nat_from_intseq_be` on every input, but still needs its signature. X25519 never uses it; leave only `deriveX25519` in `SPECS_AWAITING_GROUNDING` if [hpke-hacl](/quest/m1/foundations/hpke-hacl.md) has not yet removed it.

## Waiting

- Maintainer (action): read the remaining short HPKE definitions in `proofs/Rind/Exec/HpkeSpec.lean`, `proofs/Rind/X86_64/HpkeConstructors.lean`, and `proofs/Rind/X86_64/HpkeSetup.lean` against RFC 9180 and `draft-ietf-hpke-pq`, and approve their hashes in `HUMAN_REVIEWED_FOUNDATIONS` on the bot PR [ground-or-prep-hot-tier-specs](/quest/m1/foundations/ground-or-prep-hot-tier-specs.md) opens. Check: `admin/ledger check` passes with the signed HPKE entries gone from `SPECS_AWAITING_GROUNDING`.

## Related

- [Wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems](/quest/m1/foundations/hpke-hacl.md) - wires published P-256/X25519 HPKE rows onto HACL*'s `Spec.Agile.HPKE`
- [Maintainer signs X-Wing's spec](/quest/m2/tcb/spec-grounding/xwing.md) - same `tiny-spec` signing pattern
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the other tiny specs
