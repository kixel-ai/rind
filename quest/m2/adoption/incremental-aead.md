# [L] Incremental AEAD sealing and opening

## Goal

An `aead::Key` (AES-GCM and ChaCha20-Poly1305) can seal and open one message in pieces of any length, for messages too large to hold in memory. `aead::Sealer` seals incrementally and returns the tag at the end. `aead::danger::UnverifiedOpener` decrypts incrementally and verifies the tag only at the end, and its module path is the explicit opt-in to handling unauthenticated plaintext.

Non-goals: a segmented streaming format (libsodium secretstream, Tink, age STREAM), and incremental use of `RandomizedNonceKey` or the WebCrypto AES-GCM key.

## Plan

Decided with the maintainer on 2026-12-08 (`/quest-plan`), after a prospective adopter named incremental AEAD as a blocker:

- ✅ An init/update/finish API over one AES-GCM or ChaCha20-Poly1305 message (rejected: asking the requester first, building libsodium's secretstream, dropping it).
- ✅ The opener lives in an `aead::danger` module, as rustls's `danger` modules do, so the import path is the opt-in (rejected: an `Unverified<'a>` newtype the caller's buffer outlives anyway, a newtype that wipes each chunk on drop, which breaks `AGENTS.md`'s rule against wiping plaintexts, and `unsafe fn`, which means memory unsafety in Rust, not cryptographic danger).

Shape:

- `Sealer::new(&key, nonce, aad)`, `update(&mut self, in_out: &mut [u8]) -> Result<(), Error>`, `finish(self) -> Tag`. The nonce moves in, as one-shot sealing takes it, with the same uniqueness rule.
- `danger::UnverifiedOpener::new(&key, nonce, aad)`, `update(&mut self, in_out: &mut [u8]) -> Result<(), Error>`, `finish(self, tag: Tag) -> Result<(), Error>`, failing with `Error::DecryptFailed`. Its docs say the plaintext from `update` is unauthenticated, and that a caller must discard everything it produced if `finish` fails.
- `update` takes any length and buffers partial blocks and keystream internally, failing with `Error::WrongLength` once the running total passes the one-shot limits. Both states hold keyed state (GHASH's key and accumulator, Poly1305's one-time key), so they wipe on drop through `low::zeroise`.
- Each backend reuses its one-shot kernels on whole blocks. The one-shot path must not get slower; benchmark both.

Tests: differential against aws-lc-rs's one-shot seal and open, with the same output at random split points; Wycheproof's AES-GCM and ChaCha20-Poly1305 vectors fed in random splits, including a failing tag through `finish`; a fuzz target with fuzzer-chosen split points, as the streamed ML-DSA one does; and ctgrind for both states. `MIGRATING.md` notes that aws-lc-rs has no equivalent.
