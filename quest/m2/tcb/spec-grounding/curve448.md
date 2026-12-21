# [L] X448 and Ed448 specs are proven equal to audited ones

## Goal

`Rind.Curve448`'s RFC 7748 X448 and RFC 8032 Ed448 are proven equal to an audited spec and leave `SPECS_AWAITING_GROUNDING`.

## Waiting

- Upstream: no audited X448 or Ed448 spec exists: fiat-crypto covers only p448's field arithmetic, and HACL*, HOL Light, s2n-bignum, SymCrypt and aws-lc-verification have none (checked 2026-12-20); recheck those before starting.
