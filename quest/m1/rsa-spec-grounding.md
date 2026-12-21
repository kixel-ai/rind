# [L] RSASSA-PSS's spec is proven equal to HACL*'s

## Goal

`Rind.Rsa`'s RSASSA-PSS signing and verification, with `mgf1`, `i2osp` and `os2ip`, are proven equal to a transliteration of HACL*'s `specs/Spec.RSAPSS.fst` at a pinned commit, and leave `SPECS_AWAITING_GROUNDING`.

## Plan

- Split `rind.spec.rsa` so PSS leaves the list while RSASSA-PKCS1-v1_5, RSAES-OAEP and the CRT private operation stay: no audited spec covers them.
