# Ground Rind-authored specs in audited upstream specs

## Goal

Every spec `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` lists is proven equal to an audited upstream spec and leaves the list, so the rows it holds at `?` can earn a ✓ on their other foundations.

## Plan

Decided 2026-12-20 (maintainer, `/quest-yolo`, [rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): ✅ strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one; a vector-tested one leaves a row `?` at best (rejected: accepting vector-tested standard specs; holding only VG-derived specs to external equivalence).

- Ground a spec the way `Rind.Vale` and `Rind.Sha2` ground AES and SHA-512: transliterate the pinned upstream definitions (HACL*'s F*, Vale's, aws-lc-verification's Cryptol, HOL Light's) into Lean as the composition rule asks, then prove the Rind spec equal to the transliteration in Lean. Keep the Rind spec as the statement, delete its entry, and refresh `benchmarks/lean-proofs.json` and any row it unblocks.
- A Lean port of an unaudited spec, such as Galois's `cryptol-specs` outside what aws-lc-verification proves, grounds nothing. Where no audited spec exists the quest waits on one.
- Thin glue over grounded specs, such as RFC 9001's five-byte masks, stays listed: the rule sets no size below which a Rind-authored spec counts.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows
