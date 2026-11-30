# [XS] The ML-KEM encapsulation vectors replay through the public Message

## Goal

Every spec and ACVP known-answer test of ML-KEM encapsulation that can replay through `rind::kem::Message` does, so the public API, not only the crate-internal `mid::mlkem` call under it, is checked against FIPS 203's vectors, and TESTING.md's ML-KEM row names each.

## Plan

[kixel-ai/rind#1219](https://github.com/kixel-ai/rind/pull/1219) adds `kem::Message` and routes Wycheproof's encapsulation vectors and one ACVP test, `high::kem::acvp_encapsulation_through_the_public_message`, through it; the maintainer asked for this follow-up there on 2026-11-29 (kixelated).

- Find what still calls `mid::mlkem::EncapKey::encaps_internal` on a vector: `mid::mlkem::acvp_encap_decap`'s encapsulation branch, and any FIPS 203 spec test in `high::kem`. `ml_kem_encap` in `rind/src/fips/acvp.rs`, the `rind-acvp` wrapper's service, takes `m` from the ACVP harness on `mid` types and is the one place to decide on reading: leave it on the internal call if routing it through `Message` would add a dependency of the FIPS module on the public API, and say so in a comment.
- For each other test, build the key with `kem::EncapsulationKey::new`, take the vector's `m` through `Message::from_random_bytes`, and compare the ciphertext and secret as today. Delete the `mid` copy where the `high` test covers the same vectors with the same files, so no vector runs twice (AGENTS.md: keep only tests that earn their cost); keep it where `mid` tests a path `high` cannot reach, such as a parameter set's internal sizes.
- Update TESTING.md's ML-KEM row to name what remains and where.
- Verified a second way by mutation: `admin/mutants --in-diff` over `Message::encapsulate` finds no surviving mutant.

## Related

- [rind-kem implements RustCrypto's KEM traits](/quest/m2/rustcrypto/traits.md) - the other consumer of `Message`
