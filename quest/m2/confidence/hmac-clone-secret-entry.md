# [XS] Cloning an HMAC key or context runs with the CPU's secret-data protections

## Goal

Every public `Clone` that copies keyed HMAC state, `hmac::Key`, `hmac::Context`, and `hkdf::Prk` through its `hmac::Key`, holds `Entry::new_secret()` while it copies, as `aead::Key`'s does: DIT on, and Apple's DMP prefetcher off. Any other public type in `rind` that copies a secret key or keyed state in a derived `Clone` gets the same. Non-goals: types holding no secret, such as `hmac::Tag` and public keys.

## Plan

- Found in the review of [kixel-ai/rind#1227](https://github.com/kixel-ai/rind/pull/1227), which gave `aead::Key` a hand-written `Clone` for this reason (`rind/src/aead.rs`, `impl Clone for Key`). `rind/src/high/hmac.rs` still derives `Clone` on `Key` (`pub struct Key(Keyed)`) and `Context` (`pub struct Context(Streaming)`), and `rind/src/high/hkdf.rs` derives it on `Prk(hmac::Key)`, so their copies load the keyed hash states without the entry every other use of them takes.
- Write `Clone` out on `hmac::Key` and `hmac::Context`, each holding `Entry::new_secret()` around the inner clone, with the one-line why `aead.rs` gives; `Prk`'s derive then goes through `Key`'s. Check the other public types in `rind/src/high/` and `rind/src/` that derive `Clone` over secret state (signing keys, KEM decapsulation keys, `Prk`-like wrappers) and fix those too, listing each checked type in the PR.
- Verify a second way: a test that clones each fixed type while asserting the secret entry is held, if `Entry` exposes that to tests; otherwise a ctgrind row that clones under memcheck, and say which in the PR.

## Related

- [ct-marks-by-value](/quest/m2/confidence/ct-marks-by-value.md) - another check on how secret state is marked
