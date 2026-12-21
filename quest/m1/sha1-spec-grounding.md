# [M] SHA-1, SHA-256 and MD5 specs are proven equal to HACL*'s

## Goal

`Rind.HashSpec`'s `rind.spec.sha1`, `rind.spec.sha256.hash`, `rind.spec.pad` and `rind.spec.md5` are proven equal to transliterations of HACL*'s `specs/Spec.SHA1.fst`, `Spec.SHA2.fst`, `Spec.MD5.fst` and `Spec.Hash.MD.fst`'s padding at a pinned commit, and leave `SPECS_AWAITING_GROUNDING`. `Rind.HolSha1`, which `block_words` proves equal to `HashSpec`'s SHA-1, leaves with them.

## Plan

- `sha256.compress` already equals s2n-bignum's block function (`Rind.S2nSha256`), so only the padding, blocking and output need the new equality.
