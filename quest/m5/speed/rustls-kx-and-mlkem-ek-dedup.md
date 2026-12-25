# [M] Deduplicate ML-KEM ek storage and shrink rind-rustls hybrid KX allocations

## Goal

Eliminate redundant ML-KEM encapsulation-key copies and nested heap boxes on the TLS 1.3 X25519MLKEM768 / SecP256r1MLKEM768 key-exchange path with zero public `rind` API breakage:

- Deduplicate `ek` inside `rind/src/mid/mlkem.rs` (`DecapKey<P>`) and `rind/src/high/kem.rs` (`DecapsulationKey<A>`) so an ML-KEM-768 key pair holds the 1,184-byte encapsulation key once instead of twice (shrinking `Active<MlKem768>` from 3,728 B to ~2,544 B).
- Replace `ActiveHybrid`'s two `Box<dyn ActiveKeyExchange>` fields in `rind-rustls/src/kx_group/hybrid.rs` with concrete classical + ML-KEM active-exchange values (dropping 2 heap allocations per client hybrid handshake) and avoid the extra copy when constructing the combined client share where layout allows.
- Override `SupportedKxGroup::start_and_complete` on `rind-rustls/src/kx_group.rs`'s `KxGroup` (eliminating the server-side 248-byte `Box<Active>` allocation and drop on every classical and hybrid handshake).
- Relax `XChaCha20Ticketer::maximum_ciphertext_len` in `rind-rustls/src/ticketer.rs` from `Ordering::SeqCst` to `Ordering::Relaxed` (single-allocation ticket sealing rides with `RandomizedNonceKey::seal_in_place_separate_tag` in [monomorphic-aead](/quest/m4/api-cleanup/monomorphic-aead.md)).

Non-goals: changing `rind`'s public symmetric AEAD/HKDF/digest APIs (owned by [monomorphic-aead](/quest/m4/api-cleanup/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m4/api-cleanup/monomorphic-digest-hmac-hkdf.md)), adding new assembly, or modifying `rind-rustls`'s exported provider surface.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ ship the non-breaking ML-KEM `ek` dedup and `rind-rustls` KX allocation wins independently of the breaking monomorphic symmetric API quests so `rind-rustls` handshakes (and downstream `moq` / `moq.pro` / `web-transport`) benefit immediately without serialization (rejected: blocking KX dedup on the `[XL]` symmetric API breaks).

Implementation steps:

1. **Deduplicate `ek` in `mid::mlkem` / `high::kem`:**
   - Currently `high::kem::DecapsulationKey<A>` stores both `DecapKey<P>` (which embeds a full `ek_pke: EncapKey<P>` holding 1,184 B `bytes` for ML-KEM-768) and `EncapsulationKey<A>` (a second `EncapKey<P>` with a cloned 1,184 B `bytes`, even after `split_encapsulation_key` moves `decoded`).
   - Factor `DecapKey<P>` so `KeyPair` / `DecapsulationKey` owns `ek_pke` once (for example, `DecapKey` stores only `dk_pke` + `z`, taking `&EncapKey<P>` when encoding for VG or decapsulating via `decaps_with`, while `DecapKey::encode(&self, ek: &EncapKey<P>)` builds `dkPKE || ek || H(ek) || z` from the shared `EncapKey`). Verify `rind-tests/tests/zeroing.rs` still wipes every byte of `DecapsulationKey` on drop (public `ek` bytes included, per `AGENTS.md`).
   - Update ML-KEM Lean proofs (`MlKemKem.lean`, `KemModel.lean`, and AArch64/Portable copies via `admin/prove`) to match the deduplicated struct layout cleanly.
2. **Concrete `ActiveHybrid` and `KxGroup::start_and_complete` in `rind-rustls`:**
   - In `rind-rustls/src/kx_group.rs`, override `SupportedKxGroup::start_and_complete` on `KxGroup` so server key exchange performs keygen + agreement directly on the stack without allocating `Box<Active>` (248 B) only to unbox and drop it immediately.
   - In `rind-rustls/src/kx_group/hybrid.rs`, hold concrete classical and ML-KEM active state inline inside `ActiveHybrid` (rather than `Box<dyn ActiveKeyExchange>` for both components), cutting 2 heap allocations per client hybrid `start()` and keeping `hybrid_component` / `complete_hybrid_component` working identically for HRR fallback. Ensure `ActiveHybrid::complete` and `complete_hybrid_component` operate on the inline private keys by reference (never moving them out of `Box<ActiveHybrid>` onto the stack before drop), so `Box<ActiveHybrid>`'s own `Drop` wipes both keys in place before freeing the heap allocation, and cover `ActiveHybrid` in zeroing tests alongside `DecapsulationKey`.
   - In `rind-rustls/src/ticketer.rs`, switch `maximum_ciphertext_len` `fetch_max` / `load` from `Ordering::SeqCst` to `Ordering::Relaxed` (it is a monotonic length upper-bound hint with no cross-variable synchronization).
3. **Verification:**
   - Update `rind-rustls/tests/allocations.rs` with the reduced allocation counts and bytes, and verify `rind-rustls` parity/pair tests, `rind-tests/tests/zeroing.rs`, `admin/ctgrind`, `admin/prove lean --changed`, paired `swole` benchmarks (`mlkem`, `rustls`), and `just ci`.

## Hosts

- linux - Lean proof checking for ML-KEM runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m4/api-cleanup/monomorphic-aead.md) - finishes `Tls13Cipher` ChaCha20 footprint reduction and single-alloc `XChaCha20Ticketer`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m4/api-cleanup/monomorphic-digest-hmac-hkdf.md) - shrinks `Expander` and `hash::Context` and removes `fork_finish`'s clone
- [rind-rustls supports rustls 0.24](/quest/m4/rind-rustls-0.24.md) - carries these KX improvements into the 0.24 provider port
- [Reduce ML-KEM debug stack usage in encaps_mitigated and mlkem768_vg](/quest/m4/mlkem-debug-stack.md) - adjacent `mid/mlkem.rs` cleanup
