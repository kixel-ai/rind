# [XS] Maintainer signs X-Wing's spec

## Goal

`@kixelated` has read `Rind.XWing`'s 13 definitions, 45 lines without comments, against [draft-connolly-cfrg-xwing-kem](https://github.com/dconnolly/draft-connolly-cfrg-xwing-kem) and RFC 7748, and signed them in `HUMAN_REVIEWED_FOUNDATIONS` as `tiny-spec`, so `Rind.XWing` leaves `SPECS_AWAITING_GROUNDING`. `admin/foundation-sources.toml` links the lines to read each one against.

Non-goal: a ✓ for X-Wing.

## Plan

- Ask separately from the [remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md), so neither holds up the other.

## Waiting

- Maintainer (action): read the definitions and sign their hashes with `just sign-foundations`. Check: `admin/ledger check` passes with `Rind.XWing` gone from `SPECS_AWAITING_GROUNDING`.
