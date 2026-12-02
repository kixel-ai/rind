# [L] armv7's ChaCha20-Poly1305 seal and open are proven

## Goal

Lean composes armv7's routine proofs with the Rust wrappers, CPU dispatch, and AEAD glue up to the public API. The proof holds without NEON, and with NEON from the NEON routines' contracts. `cipher::ChaCha20`, ChaCha20-Poly1305, and XChaCha20-Poly1305 earn the armv7 ✓ once those contracts are discharged too.

## Plan

- ChaCha20: restate `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` as a Lean axiom about the opaque wrapper in `Rind/Armv7/`, over `Rind/S2nChaCha20Poly1305.lean`'s transliteration of `chacha20_encrypt`, recorded in `Axioms.lean`, as `Rind/Armv7/GhashNeon.lean` restates GHASH's. Extract HACL*'s state setup in `low/arm/chacha20.rs` and `chacha_armv4::chacha20_ctr32` through Aeneas, and prove the dispatch. An empty buffer skips both routines, NEON runs from 192 bytes, and the integer routine runs below that and without NEON. `mid::chacha20::check_counter` keeps the block counter from wrapping.
- Poly1305 without NEON: `low/portable/poly1305.rs` runs libcrux's HACL* streaming `Hacl_MAC_Poly1305`. Check that the pinned libcrux source matches HACL*'s proven implementation, restate its streaming contracts against `Rind/Spec.lean`'s Poly1305, and prove rind's wrapper meets them.
- Glue: the separate-pass glue in `low/generic/chacha20poly1305.rs` covers block-zero key derivation, AAD and ciphertext padding, length encoding, and tag verification. [The portable proof](/quest/m5/verified/chacha20-poly1305-portable.md) plans the same glue's proof; whichever lands first proves it for both. The AEAD API and `mid` glue reuse `Rind/X86_64/ChaCha20Poly1305Api.lean`, which `admin/prove` copies to aarch64, if armv7 reaches the same code.
- With NEON: where [the NEON ChaCha20](/quest/m5/verified-armv7/chacha20-poly1305/chacha20-neon.md) or [the NEON Poly1305](/quest/m5/verified-armv7/chacha20-poly1305/poly1305-neon.md) has not landed, take its contract as a hypothesis, as `AwsLc` in `Rind/Aarch64/ChaCha20Poly1305.lean` and `OnePass` on x86_64 do, for its quest to discharge.
- Check the bytes and axioms, and record the coverage in `proofs/README.md`. Add armv7's `chacha20poly1305/*` and `xchacha20poly1305/*` entries to `benchmarks/verified.toml` only once neither NEON hypothesis remains, whichever of this quest and the two NEON quests lands last. An armv7 entry names no `cpu`, since rind-cpuid reads no armv7 features and `admin/bench-report` refuses one, so it covers both tiers, as [the epic's README](/quest/m5/verified-armv7/README.md) requires. `cipher::ChaCha20` has no row of its own.

## Related

- [Portable ChaCha20-Poly1305 proofs](/quest/m5/verified/chacha20-poly1305-portable.md) share the RFC 8439 spec and the separate-pass glue.
