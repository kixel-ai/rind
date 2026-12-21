# Ground Rind-authored specs in audited upstream specs

## Goal

Every spec `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` lists is proven equal to an audited upstream spec and leaves the list, so the rows it holds at `?` can earn a ✓ on their other foundations.

## Plan

Decided 2026-12-20 (maintainer, `/quest-yolo`, [rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): ✅ strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one; a vector-tested one leaves a row `?` at best (rejected: accepting vector-tested standard specs; holding only VG-derived specs to external equivalence).

Amended 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ tiny standard specs (RFC 9001 5-byte AES/ChaCha header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA) may leave `SPECS_AWAITING_GROUNDING` early via transitive-closure content-hash-pinned maintainer review in `HUMAN_REVIEWED_FOUNDATIONS` under `.github/CODEOWNERS` ([codeowners-and-human-reviewed-foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md), [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), while larger specs (including `Rind.Der`) still require external upstream grounding.

- Ground a spec the way `Rind.Vale` and `Rind.Sha2` ground AES and SHA-512: transliterate the pinned upstream definitions (HACL*'s F*, Vale's, aws-lc-verification's Cryptol, HOL Light's) into Lean as the composition rule asks, then prove the Rind spec equal to the transliteration in Lean. Keep the Rind spec as the statement, delete its entry, and refresh `benchmarks/lean-proofs.json` and any row it unblocks.
- A Lean port of an unaudited spec, such as Galois's `cryptol-specs` outside what aws-lc-verification proves, grounds nothing. Where no audited spec exists and the spec is not signed off in `HUMAN_REVIEWED_FOUNDATIONS`, the quest waits on one.
- Thin glue over grounded specs, such as RFC 9001's five-byte masks, stays in `SPECS_AWAITING_GROUNDING` until either grounded externally or explicitly signed off by the maintainer with a transitive content hash in `HUMAN_REVIEWED_FOUNDATIONS`.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows
