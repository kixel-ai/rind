# [M] HPKE's key schedule spec is proven equal to HACL*'s

## Goal

`Rind.HpkeSpec`'s `rind.spec.hpke` key schedule, nonces and export are proven equal to a transliteration of HACL*'s `specs/Spec.Agile.HPKE.fst` at a pinned commit for base mode and the suites rind ships, and leave `SPECS_AWAITING_GROUNDING`.

## Plan

- draft-ietf-hpke-pq's labeled SHAKE256 seed derivation has no audited spec; keep it as its own listed entry.

## Required

- [HMAC and HKDF](/quest/m2/tcb/spec-grounding/hmac-hkdf.md) - HPKE's labeled extract and expand are HKDF's
