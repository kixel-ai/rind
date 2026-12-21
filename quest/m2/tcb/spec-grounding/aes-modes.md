# [M] AES modes, key wrap and header protection specs are proven equal to audited ones

## Goal

`Rind.AesKw`'s KW and KWP are proven equal to a transliteration of aws-lc-verification's Cryptol AES-KW(P) spec at a pinned commit, and `Rind.AesModes`' `aesCtr` and `ctrBlock` to HACL*'s `specs/Spec.Agile.CTR.fst` where its counter covers rind's, so both leave `SPECS_AWAITING_GROUNDING`.

## Plan

- Check each candidate's coverage at its pin first: aws-lc-verification proves only 256-bit KW(P) keys, and HACL*'s CTR counts in 32 bits, while rind's `AesCtr` counts in all 128.
- No audited spec covers SP 800-38A's CBC, RFC 5652's PKCS#7 padding, SP 800-38D's truncated tags (`rind.vale.gcmDecryptTrunc`, which Vale's 16-byte `gcm_decrypt_LE` matches only at full length), or RFC 9001's AES header-protection mask; those stay listed.
