# [XS] Use volatile low::zeroise on decrypt and key-unwrap failure

## Goal

Replace plain `.fill(0)` buffer clears on authentication and key-unwrap failure in `rind/src/mid/{aes_gcm,aes_kw,aes_cbc,chacha20poly1305,xchacha20poly1305}.rs` with `low::zeroise` so LLVM/LTO cannot dead-store-eliminate the wipe when callers drop the buffer on `Err`.

Non-goals: adding per-call stack or SIMD register zeroing on the happy path.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Harden failure-path buffer clears with `low::zeroise` (rejected: Drop).
- ✅ Cover all five symmetric/AEAD/key-wrap modules in `rind/src/mid/` together in one PR (rejected: limit scope to `aes_gcm.rs` only).

Why:
- When in-place decryption or key unwrapping fails authentication or padding checks, `rind/src/mid/` clears the output buffer so callers cannot accidentally read unauthenticated plaintext or partially unwrapped key bytes.
- Today those seven sites call plain slice `.fill(0x00)` / `.fill(0)`:
  - `rind/src/mid/aes_gcm.rs` (`decrypt`, `decrypt_any`)
  - `rind/src/mid/aes_kw.rs` (`unwrap`, `unwrap_padded`; leave `wrap_padded`'s `r_pad.fill(0)` untouched since that is RFC 5649 zero padding, not a failure wipe)
  - `rind/src/mid/aes_cbc.rs` (`decrypt_padded`)
  - `rind/src/mid/chacha20poly1305.rs` (`decrypt`)
  - `rind/src/mid/xchacha20poly1305.rs` (`decrypt`)
- Under LTO/inlining, if a caller discards or drops the buffer immediately on `Err(Error::DecryptFailed)`, LLVM can eliminate a non-volatile `.fill(0)`, leaving unauthenticated plaintext (or partially unwrapped key material in `aes_kw`) in freed memory. Replacing `.fill(0)` with `low::zeroise(...)` closes this on the cold error path with zero happy-path cost.

Implementation:
- Replace the seven failure-path `.fill(0)` / `.fill(0x00)` calls with `low::zeroise(...)` (every target already implements `Zeroable for u8`).
- Check that Lean/Aeneas models for `mid::aes_gcm`, `mid::aes_kw`, `mid::aes_cbc`, `mid::chacha20poly1305`, and `mid::xchacha20poly1305` model `low::zeroise` cleanly (updating any proof lemmas that matched `slice::fill` instead of `low::zeroise`), and run `just ci` plus `admin/prove lean` for the touched modules.

## Related

- [Lift and prove drop-time zeroization for every secret key type](/quest/m4/verified/elf-lifting/drop-zeroing-all.md) - proves drop-time zeroization via `low::zeroise`
