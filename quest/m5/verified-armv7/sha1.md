# [XL] armv7's SHA-1 is proven

## Goal

SHA-1's block function and the hash APIs that call it are proven against FIPS 180-4 on every ARMv7 tier.

## Plan

- [#1458](https://github.com/kixel-ai/rind/pull/1458) proves all three routines in `proofs/hol-light/armv7/sha1_armv4.ml`, with `_TRACE` theorems that the public inputs determine each trace, restates them in `Rind/Armv7/Sha1Entry.lean`, and composes them through the dispatch, padding, `Hash` impl, and `digest` API.
- Open: whether the routines also need `memaccess_inbounds` read bounds beyond what their contracts' `MAYCHANGE` and `nonoverlapping` hypotheses give, and whether ARMv7 HMAC-SHA1 belongs here or in an ARMv7 HMAC quest covering SHA-256 too. The PR's `## Waiting` asks both.

## Related

- [SHA-1 on x86_64, aarch64, and the portable backend](/quest/m5/verified/sha1.md) shares the spec and the hash and MAC contracts.
