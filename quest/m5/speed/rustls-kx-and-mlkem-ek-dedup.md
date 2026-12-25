# [M] Hold an ML-KEM key pair's encapsulation key once

## Goal

Deduplicate `ek` inside `rind/src/mid/mlkem.rs` (`DecapKey<P>`) and `rind/src/high/kem.rs` (`DecapsulationKey<A>`), with zero public `rind` API breakage, so an ML-KEM-768 key pair holds the 1,184-byte encapsulation key once instead of twice. `rind-rustls` holds one of these inline in each hybrid exchange's box, so the box shrinks by as much.

Non-goals: changing `rind`'s public symmetric AEAD/HKDF/digest APIs (owned by [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md)), adding new assembly, or modifying `rind-rustls`'s exported provider surface.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ ship the non-breaking ML-KEM `ek` dedup and `rind-rustls` KX allocation wins independently of the breaking monomorphic symmetric API quests so `rind-rustls` handshakes (and downstream `moq` / `moq.pro` / `web-transport`) benefit immediately without serialization (rejected: blocking KX dedup on the `[XL]` symmetric API breaks).

The `rind-rustls` half is done: `ActiveHybrid` holds both keys inline in one box, `KxGroup` overrides `start_and_complete`, and the ticketer's length hint is `Relaxed`. The ML-KEM half remains, because it changes the struct layout the Lean proofs state. It touches the same proof files as [kixel-ai/rind#2699](https://github.com/kixel-ai/rind/pull/2699), which deletes `KemModel.lean` and `XWingModel.lean`, so start it after that lands.

Implementation steps:

1. **Deduplicate `ek` in `mid::mlkem` / `high::kem`:**
   - Currently `high::kem::DecapsulationKey<A>` stores both `DecapKey<P>` (which embeds a full `ek_pke: EncapKey<P>` holding 1,184 B `bytes` for ML-KEM-768) and `EncapsulationKey<A>` (a second `EncapKey<P>` with a cloned 1,184 B `bytes`, even after `split_encapsulation_key` moves `decoded`).
   - Factor `DecapKey<P>` so `KeyPair` / `DecapsulationKey` owns `ek_pke` once (for example, `DecapKey` stores only `dk_pke` + `z`, taking `&EncapKey<P>` when encoding for VG or decapsulating via `decaps_with`, while `DecapKey::encode(&self, ek: &EncapKey<P>)` builds `dkPKE || ek || H(ek) || z` from the shared `EncapKey`). Verify `rind-tests/tests/zeroing.rs` still wipes every byte of `DecapsulationKey` on drop (public `ek` bytes included, per `AGENTS.md`).
   - Update ML-KEM Lean proofs (`MlKemKem.lean`, `KemModel.lean`, and AArch64/Portable copies via `admin/prove`) to match the deduplicated struct layout cleanly.
2. **Verification:**
   - Verify `rind-rustls` parity/pair tests, `rind-tests/tests/zeroing.rs`, `admin/ctgrind`, `admin/prove lean --changed`, paired `swole` benchmarks (`mlkem`, `rustls`), and `just ci`.

## Hosts

- linux - Lean proof checking for ML-KEM runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - finishes `Tls13Cipher` ChaCha20 footprint reduction and single-alloc `XChaCha20Ticketer`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - shrinks `Expander` and `hash::Context` and removes `fork_finish`'s clone
- [rind-rustls supports rustls 0.24](/quest/m4/rind-rustls-0.24.md) - carries these KX improvements into the 0.24 provider port
- [Reduce ML-KEM debug stack usage in encaps_mitigated and mlkem768_vg](/quest/m4/mlkem-debug-stack.md) - adjacent `mid/mlkem.rs` cleanup
