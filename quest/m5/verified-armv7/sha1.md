# [XL] armv7's SHA-1 is proven

## Goal

SHA-1's block function and the digest API that calls it are proven against FIPS 180-4 on every ARMv7 tier.

## Plan

- [#1458](https://github.com/kixel-ai/rind/pull/1458) proves all three routines in `proofs/hol-light/armv7/sha1_armv4.ml`, with `_TRACE` theorems that the public inputs determine each trace, restates them in `Rind/Armv7/Sha1Entry.lean`, and composes them through the dispatch, padding, `Hash` impl, and `digest` API.
- Decided 2026-12-06 (maintainer, /quest-run): memory bounds follow the armv7 SHA-256 precedent, so the integer and crypto-extension `_TRACE` theorems state no `memaccess_inbounds`, and read bounds for SHA-1 and SHA-256 can come together later, if wanted. NEON's conditional `ldrne r9,[sp]`, which reads the next block's first scheduled word from its frame, still gets its `memaccess_inbounds` readable range, as [the parent quest](/quest/m5/verified-armv7/README.md) requires for every conditional load and `sha512_armv4.ml` states for the integer SHA-512's `ldreq` (rejected: new `memaccess_inbounds` theorems for all three routines now).
- Decided 2026-12-06 (maintainer, /quest-run): armv7 HMAC-SHA1 moves to a new armv7 HMAC effort covering SHA-1 and SHA-256, [#1623](https://github.com/kixel-ai/rind/issues/1623); this quest keeps the block function, padding, `Hash` impl and digest API (rejected: proving armv7 HMAC-SHA1 here).
- Required: the NEON `ldrne`'s readable range.

## Related

- [SHA-1 on x86_64, aarch64, and the portable backend](/quest/m5/verified/sha1.md) shares the spec and the hash and MAC contracts.
