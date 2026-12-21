# [L] P-256 ECDSA's spec is proven equal to HACL*'s

## Goal

`rind.spec.nist.ecdsaSign` and `rind.spec.nist.ecdsaVerifies` on P-256 are proven equal to a transliteration of HACL*'s `specs/Spec.P256.fst` ECDSA signing and verification at a pinned commit, over `Rind.NistGroup`'s group, which Mathlib already grounds.

## Plan

- Split the two definitions per curve so P-256's leaves `SPECS_AWAITING_GROUNDING` while P-384's and P-521's stay: no maintained audited spec covers them, since aws-lc-verification's ECDSA P-384 proof and its Cryptol spec are disabled upstream.
- HACL*'s spec hashes the message itself; prove the equality over the hash's integer, as `ecdsaSign` takes it.
