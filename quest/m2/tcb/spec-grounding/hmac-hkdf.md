# [M] HMAC and HKDF specs are proven equal to HACL*'s

## Goal

`Rind.HashSpec`'s `rind.spec.hmac`, `rind.spec.hkdfExtract` and `rind.spec.hkdfExpand` are proven equal, over any hash, to transliterations of HACL*'s `specs/Spec.Agile.HMAC.fst` and `Spec.Agile.HKDF.fst` at a pinned commit, whose shape they already follow, and leave `SPECS_AWAITING_GROUNDING`.

## Plan

- aws-lc-verification's HMAC-SHA384 Cryptol spec is an alternative for HMAC alone.
- No audited spec covers RFC 8018's PBKDF2, so `rind.spec.pbkdf2` stays listed.
