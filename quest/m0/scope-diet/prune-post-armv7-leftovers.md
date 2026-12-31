# [S] Prune post-armv7 dead Lean, Rust, and s2n-bignum leftovers

## Goal

Delete the three dead or single-variant leftovers exposed by retiring the `armv7` backend in [PR #3126](https://github.com/kixel-ai/rind/pull/3126) and close [#3227](https://github.com/kixel-ai/rind/issues/3227):

1. Delete unused `proofs/Rind/S2nGcmAe.lean` and its references in `proofs/docs/trust-base.md`, `proofs/docs/spec-tests.md`, and `LICENSE`.
2. Simplify `rind/src/mid/portable/aes_gcm.rs` from a single-variant `AesGcm` enum with single-implementor `Parts`/`Ghash` traits into a plain struct, updating `proofs/Rind/Portable/AesGcm.lean` (and any affected Aeneas translation/verdicts).
3. Delete the dead `thirdparty/s2n-bignum/common/chacha20poly1305.ml` fork file (and its bullet in `thirdparty/s2n-bignum/RIND.md`), updating the stale HOL Light comments in `proofs/Rind/Exec/S2nChaCha20Poly1305.lean`, `proofs/docs/hol-light.md`, and `proofs/docs/trust-base.md` (keeping `Rind.S2nChaCha20Poly1305` / `Rind.Exec.S2nChaCha20Poly1305` if still imported by `HaclRfc8439.lean`, `VgChaCha20.lean`, `X86_64/ChaCha20Generic.lean`, and `SpecTest/Server.lean`, or retiring them too if trivially redundant with `Rind.Exec.Rfc8439`).

Non-goals: changing any AES-GCM or ChaCha20-Poly1305 behavior, weakening any Lean proof verdict or mark, or un-vendoring the rest of `thirdparty/s2n-bignum/` (owned by [unvendor-s2n-bignum](/quest/m0/scope-diet/unvendor-s2n-bignum.md)).

## Plan

1. **Delete `proofs/Rind/S2nGcmAe.lean`:**
   - Confirm zero remaining imports of `Rind.S2nGcmAe`, delete the file, and remove its mentions from `proofs/docs/trust-base.md`, `proofs/docs/spec-tests.md`, `LICENSE`, `proofs/lakefile.toml` (if listed), and `admin/audit-scope` (if listed).
2. **Simplify `rind/src/mid/portable/aes_gcm.rs`:**
   - Replace the single-variant `AesGcm` enum and single-implementor `Parts` / `Ghash` traits with a plain struct and direct methods.
   - Re-extract Aeneas translations if needed, update `proofs/Rind/Portable/AesGcm.lean` (and `admin/ct-vartime.toml` if symbol names change for `thumbv6m-none-eabi`—note `admin/ct-vartime.toml` currently allowlists `<rind::mid::aes_gcm::Portable as rind::mid::aes_gcm::Parts>::tagged::<false|true>`!), and verify every portable AES-GCM proof verdict holds.
3. **Delete dead `thirdparty/s2n-bignum/common/chacha20poly1305.ml`:**
   - Delete `thirdparty/s2n-bignum/common/chacha20poly1305.ml` and remove its bullet from `thirdparty/s2n-bignum/RIND.md` (reducing the local `s2n-bignum` fork diff by 1 file).
   - Update `proofs/Rind/Exec/S2nChaCha20Poly1305.lean`, `proofs/docs/hol-light.md`, and `proofs/docs/trust-base.md` so no comment or trust-base bullet claims a HOL Light proof or `common/chacha20poly1305.ml` still backs it (or delete `S2nChaCha20Poly1305.lean` cleanly if its four importers can refer directly to `Rind.Exec.Rfc8439`).
4. **Verify:**
   - Run `just prove lean --changed`, `admin/ct-vartime`, `admin/regenerate`, `admin/ledger check`, `admin/audit check`, and `just ci`.

## Hosts

- linux - runs Aeneas extraction, `just prove lean --changed`, `admin/ct-vartime`, and `admin/regenerate`

## Closes

- [#3227](https://github.com/kixel-ai/rind/issues/3227)

## Related

- [Un-vendor thirdparty/s2n-bignum into admin/upstream plus a minimal patch overlay](/quest/m0/scope-diet/unvendor-s2n-bignum.md) - benefits from removing dead `common/chacha20poly1305.ml` from the fork diff
