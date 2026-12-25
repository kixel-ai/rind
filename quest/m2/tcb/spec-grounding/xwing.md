# [XS] Maintainer signs X-Wing's spec

## Goal

`@kixelated` has read `Rind.XWing`'s 13 definitions, 45 lines without comments, against [draft-connolly-cfrg-xwing-kem](https://github.com/dconnolly/draft-connolly-cfrg-xwing-kem) and RFC 7748, and signed them in `HUMAN_REVIEWED_FOUNDATIONS` as `tiny-spec`, so `Rind.XWing` leaves `SPECS_AWAITING_GROUNDING`. `admin/foundation-sources.toml` links the lines to read each one against.

Non-goal: a ✓ for X-Wing. Its proofs also wait for the `KemModel` and `XWingModel` [hand models](/quest/m1/foundations/thin-rust-hand-models.md) to go.

## Plan

- Ask separately from the [post-quarantine wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md), so neither holds up the other.

## Waiting

- PR: https://github.com/kixel-ai/rind/pull/2702 lets a signature precede its ✓. Until then `admin/ledger` refuses one no ✓ rests on.
- Maintainer (action): read the definitions and approve their hashes on a bot-opened PR. Check: `admin/ledger check` passes with `Rind.XWing` gone from `SPECS_AWAITING_GROUNDING`.
