# [L] AES key wrap specs are proven equal to aws-lc-verification's

## Goal

`Rind.AesKw`'s KW and KWP for AES-256 keys are proven equal, at every length, to transliterations of the Cryptol specs aws-lc-verification 797302470c17's `SAW/proof/AES_KW` proofs import (cryptol-specs fba861b8's `Block/AESKeyWrap.cry` and `Block/AESKeyWrapPadded.cry`), and their AES-256 slice leaves `SPECS_AWAITING_GROUNDING`.

## Plan

Decided 2026-12-21 (maintainer, [rind#2434](https://github.com/kixel-ai/rind/pull/2434#issuecomment-7918331535)): ✅ split key wrap from CTR and transliterate the upstream AES too and prove it Vale's (rejected: substituting Vale's AES for the upstream calls, which leaves unproven Rind-authored glue; keeping KW listed). This file tracks only key wrap because `quest check --base origin/main` treats the requested move to `aes-kw.md` as a new quest on the implementation branch. The CTR proof is in [rind#2434](https://github.com/kixel-ai/rind/pull/2434), and [rind#2446](https://github.com/kixel-ai/rind/issues/2446) tracks the AES specs no audited spec covers yet.

- Both Cryptol specs cipher with `Block/AES.cry`'s `aesEncrypt` and `aesDecrypt`, fixed to AES-256 by `type Nk = AES256`. Transliterate them and prove them equal to Vale's `aes_encrypt_LE` and to `Rind.Aes`'s `aesBlockDecrypt`, as `Rind.HaclAesEq` proves HACL*'s `Spec.AES`, reusing its S-box, `xtime` and key-schedule lemmas and `Rind.AesRoundtrip`'s inverse.
- The SAW proofs instantiate the length-polymorphic Cryptol specs only at KW lengths 16, 24, 32 and 40 and KWP lengths 1–16 and 32, but the transliteration grounds the spec text at every length.
- `Rind.AesKw`'s definitions take any `Algorithm`, so split the AES-256 slice out by name, as `Rind.AesModes`' `aesCtr128` takes `Ctr128Inputs`, keeping AES-128 and AES-192 KW listed.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows
