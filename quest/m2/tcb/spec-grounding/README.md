# Ground Rind-authored specs in publicly maintained upstream specs

## Goal

Every spec `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` lists is proven equal to a publicly maintained upstream spec with named human reviewers (with any LLM-transliterated non-Lean upstream spec also hash-pinned in `HUMAN_REVIEWED_FOUNDATIONS`) and leaves the list, so the rows it holds at `?` can earn a ✓ on their other foundations.

## Plan

Decided 2026-12-20 (maintainer, `/quest-yolo`, [rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): ✅ strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one; a vector-tested one leaves a row `?` at best (rejected: accepting vector-tested standard specs; holding only VG-derived specs to external equivalence).

Amended 2026-12-21 & 2026-12-22 (maintainer, `/quest-plan` pre-announcement & `✓` audits):
- ✅ Tiny standard specs (RFC 9001 5-byte AES/ChaCha header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA) may leave `SPECS_AWAITING_GROUNDING` early via transitive-closure content-hash-pinned maintainer review in `HUMAN_REVIEWED_FOUNDATIONS` (`tiny-spec`) under `.github/CODEOWNERS` ([signed foundations](/CONTRIBUTING.md#signed-foundations), [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), while larger specs (including `Rind.Der`) still require external upstream grounding.
- ✅ Zero-loophole rule: only verbatim vendored upstream Lean specs (such as `Rind.SymCrypt.*`) pass without an inventory entry; any LLM-transliterated non-Lean upstream spec (HACL* F*, Vale, Cryptol, HOL Light) reached by `✓` ALSO requires transitive-closure hash-pinned CODEOWNERS sign-off in `HUMAN_REVIEWED_FOUNDATIONS` (`transliterated-spec`) and verbatim website display before unblocking `✓`.

Amended 2026-12-24 (maintainer): ✅ X-Wing's spec, `Rind.XWing`, joins those tiny specs, since nobody audits one of [draft-connolly-cfrg-xwing-kem](https://github.com/dconnolly/draft-connolly-cfrg-xwing-kem) and it only composes SymCrypt's ML-KEM and SHA-3 with X25519. [Its own quest](/quest/m2/tcb/spec-grounding/xwing.md) asks for the signature (rejected: waiting for an audited spec; dropping X-Wing).

Amended 2026-12-25 (maintainer, `/quest-import`): ✅ `Rind.RsaCrt`'s `CrtRelations` ([rind#2610](https://github.com/kixel-ai/rind/issues/2610)), `Rind.X86_64.P256Signature`'s `x962Hybrid` ([rind#2608](https://github.com/kixel-ai/rind/issues/2608)), and the remaining short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only) in `Rind.Exec.HpkeSpec`, `Rind.X86_64.HpkeConstructors`, and `Rind.X86_64.HpkeSetup` ([rind#2609](https://github.com/kixel-ai/rind/issues/2609)) join those tiny specs so `@kixelated` can sign them as `tiny-spec` in `HUMAN_REVIEWED_FOUNDATIONS`, while published P-256 and X25519 HPKE rows wire onto HACL*-grounded theorems. [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) and [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) ask for those signatures, and [rind#2997](https://github.com/kixel-ai/rind/pull/2997) wires P-256 and X25519 HPKE onto HACL* (rejected: waiting for audited upstream specs for `CrtRelations`, `x962Hybrid`, and the non-HACL* HPKE definitions; leaving those rows at `?`).

- Ground a spec by preferring verbatim vendored upstream Lean (like `Rind.SymCrypt.*`), or by transliterating pinned publicly maintained upstream definitions with named human reviewers (HACL*'s F*, Vale's, aws-lc-verification's Cryptol, HOL Light's) into Lean, registering the transliteration in `HUMAN_REVIEWED_FOUNDATIONS` (`transliterated-spec`), and proving the Rind spec equal to it in Lean. Keep the Rind spec as the statement, delete its `SPECS_AWAITING_GROUNDING` entry, and refresh `benchmarks/lean-proofs.json` and any row it unblocks.
- A Lean port of an unaudited spec, such as Galois's `cryptol-specs` outside what aws-lc-verification proves, grounds nothing. Where no publicly maintained upstream spec exists and the spec is not signed off in `HUMAN_REVIEWED_FOUNDATIONS`, the quest waits on one.
- Thin glue over grounded specs, such as RFC 9001's five-byte masks, stays in `SPECS_AWAITING_GROUNDING` until either grounded externally or explicitly signed off by the maintainer with a transitive content hash in `HUMAN_REVIEWED_FOUNDATIONS`.

## Hosts

- linux - `admin/prove lean` replays the proofs on Linux
- macos - `admin/prove lean` replays the proofs on aarch64 macOS
