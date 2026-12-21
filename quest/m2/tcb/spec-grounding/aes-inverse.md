# [S] AES decryption is proven the inverse of Vale's AES

## Goal

`Rind.AesInverse`'s `aesDecrypt` is proven to invert Vale's `aesEncrypt` (`Rind.Vale`) for every key and block of each key length. AES being a permutation, that determines decryption uniquely from an audited spec, so `Rind.AesInverse` leaves `SPECS_AWAITING_GROUNDING`.

## Plan

- Prove each inverse round function inverts its forward one, then the equivalent inverse cipher's key schedule (`eqInvRoundKeys`) against Vale's `expandKey`.
