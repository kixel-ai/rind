# [L] AES key wrap and remaining AES mode specs are proven equal to audited ones

## Goal

`Rind.AesKw`'s KW and KWP for AES-256 keys are proven equal, at every length, to transliterations of the Cryptol specs aws-lc-verification 797302470c17's `SAW/proof/AES_KW` proofs import (cryptol-specs fba861b8's `Block/AESKeyWrap.cry` and `Block/AESKeyWrapPadded.cry`), and their AES-256 slice leaves `SPECS_AWAITING_GROUNDING`. Once that lands, narrow this quest (with an `Upstream:` wait, keeping `## Closes` for [rind#2446](https://github.com/kixel-ai/rind/issues/2446)) to the deferred inventory of uncovered AES mode specs below, proving only each exact audited domain when an upstream spec appears without generalizing [rind#2434](https://github.com/kixel-ai/rind/pull/2434)'s bounded 128-bit-counter AES-128/256 CTR result.

## Plan

Decided 2026-12-21 (maintainer, [rind#2434](https://github.com/kixel-ai/rind/pull/2434#issuecomment-7918331535) and `/quest-import` on [rind#2446](https://github.com/kixel-ai/rind/issues/2446)): ✅ split key wrap from CTR and transliterate the upstream AES too and prove it Vale's (rejected: substituting Vale's AES for the upstream calls, which leaves unproven Rind-authored glue; keeping KW listed); ✅ fold [rind#2446](https://github.com/kixel-ai/rind/issues/2446) here with an explicit deferred inventory and prove only each exact audited domain when an upstream spec appears, keeping uncovered modes at `?` (rejected: generalizing `#2434`'s bounded 128-bit-counter AES-128/256 CTR proof beyond HACL*'s domain; treating test vectors as grounding).

### Ready now: AES-256 KW and KWP (`Rind.AesKw`)

- Both Cryptol specs cipher with `Block/AES.cry`'s `aesEncrypt` and `aesDecrypt`, fixed to AES-256 by `type Nk = AES256`. Transliterate them and prove them equal to Vale's `aes_encrypt_LE` and to `Rind.Aes`'s `aesBlockDecrypt`, as `Rind.HaclAesEq` proves HACL*'s `Spec.AES`, reusing its S-box, `xtime` and key-schedule lemmas and `Rind.AesRoundtrip`'s inverse.
- The SAW proofs instantiate the length-polymorphic Cryptol specs only at KW lengths 16, 24, 32 and 40 and KWP lengths 1–16 and 32, but the transliteration grounds the spec text at every length.
- `Rind.AesKw`'s definitions take any `Algorithm`, so split the AES-256 slice out by name, as `Rind.AesModes`' `aesCtr128` takes `Ctr128Inputs`, keeping AES-128 and AES-192 KW/KWP listed.
- When this PR lands, rewrite this quest to the remaining deferred inventory below with an `Upstream:` `## Waiting` item instead of deleting it, so `## Closes` for [rind#2446](https://github.com/kixel-ai/rind/issues/2446) stays owned until those specs are grounded.

### Deferred inventory (awaiting audited upstream specs or maintainer hash-pinned review)

No audited upstream spec covers these `SPECS_AWAITING_GROUNDING` entries (`admin/lean_foundations.py:126-136`) in HACL* `f557259007db`, aws-lc-verification `797302470c17`, fiat-crypto, SymCrypt, or s2n-bignum (checked 2026-12-21):

- **Eligible for earlier promotion via transitive hash-pinned maintainer review** (per 2026-12-21 amendment in [codeowners-and-human-reviewed-foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) and [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)):
  - `Rind.Aes`'s `rind.vale.aesHeaderMask` (RFC 9001 AES header protection).
  - `Rind.AesModes`' generic `rind.vale.ctrBlock` / `rind.vale.aesCtr` and `rind.vale.cbcEncrypt` / `rind.vale.cbcDecrypt` (SP 800-38A CTR/CBC). (`rind#2434` already grounded `aesCtr128` below `2^32` bytes in HACL*'s `Spec.Agile.CTR`.)
- **Remaining externally grounded only:**
  - `Rind.AesModes`' `rind.vale.pkcs7Pad` and `rind.vale.pkcs7Unpad` (RFC 5652 PKCS#7 padding).
  - `Rind.GcmSpec`'s `rind.vale.gcmDecryptTrunc` (SP 800-38D truncated GCM tags; Vale and aws-lc-verification prove full 16-byte tags only).
  - `Rind.AesKw`'s AES-128 and AES-192 KW/KWP once the AES-256 slice above lands.

When an audited upstream spec appears for any item above, transliterate it as `Rind.HaclAes` is transliterated, split out only its exact audited domain by name (as `aesCtr128` takes `Ctr128Inputs`), and prove that slice equal. Until externally grounded or (for the eligible tiny specs above) signed off in `HUMAN_REVIEWED_FOUNDATIONS`, every path stated through these specs stays `?`.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows

## Closes

- [#2446](https://github.com/kixel-ai/rind/issues/2446)

## Related

- [armv7 AES modes](/quest/m3/verified-armv7/aes-modes-cells.md) - paths stated through the remaining ungrounded CTR/CBC/PKCS#7 specs stay `?`
