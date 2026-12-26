# [S] Generate admin/drop-glue.rs and sync missing drop-listings paths from zeroize_on_drop.rs

## Goal

Make `rind/src/zeroize_on_drop.rs`, `rind/src/high/signature/any.rs`, and `rind-tests/tests/zeroing.rs` the single source of truth for `admin/drop-glue.rs`: turn `admin/drop-manifest` into a deterministic generator (`--check` / `--fix`) that emits `admin/drop-glue.rs` (`glue!` and `variant!` entries) and appends any missing `Drop`/`ZeroizeOnDrop` source files to `quest.toml`'s `[tests.drop-listings]` path list, eliminating manual editing of `admin/drop-glue.rs` and missing-path drift in `quest.toml` whenever a secret-holding key type or `rind::KeyPair` variant is added, renamed, or removed.

Non-goals: generating `admin/drop-cosim.rs` (its `entries!` block is paired with per-type key-construction sample runs and remains manual when adding a new key type), changing drop-certificate symbol names (`drop_*`, `SIZE_*`, `variant_key_pair_*` referenced by `admin/drop-cosim.rs` and `proofs/Rind/Drop/*Listing.lean`), altering `rind/src/zeroize_on_drop.rs`'s `ZeroizeOnDrop` semantics, or modifying `proofs/DropCheck.lean`'s verification obligations.

## Plan

Decided 2026-12-26 (structural simplification audit): ✅ commit generated `admin/drop-glue.rs` verified by `admin/drop-manifest --check` (with `--fix` regenerating `admin/drop-glue.rs` from `rind/src/zeroize_on_drop.rs`, `rind/src/high/signature/any.rs`, and the parameter sets `admin/drop-manifest`'s existing `tests()` reads from `rind-tests/tests/zeroing.rs`, and only *adding* missing `drop_files()` paths to `[tests.drop-listings]` in `quest.toml` without removing existing entries) (rejected: adding a second hand-written generic parameter-set table in `admin/drop-manifest`, which duplicates `zeroing.rs` and weakens the guard against a tested parameter set lacking glue; regenerating `[tests.drop-listings]` from `drop_files()` alone, which would drop non-`Drop` wipe files such as `rind/src/low/generic/zeroise.rs`; generating `admin/drop-glue.rs` only into `.tmp/` at proof time; renaming existing drop symbols across `admin/drop-cosim.rs` and `proofs/Rind/Drop/*Listing.lean`).

1. **Generate `admin/drop-glue.rs` directly from existing sources without symbol churn:**
   - Extend `admin/drop-manifest` with `--check` (default, CI mode) and `--fix` (matching `admin/audit` and `admin/hol-axioms`).
   - Keep `admin/drop-manifest`'s existing `claimed()`, `boxed()`, `variants()`, and `tests()` readers over `rind/src/zeroize_on_drop.rs`, `rind/src/high/signature/any.rs`, and `rind-tests/tests/zeroing.rs` (keyed by the exact generic `ZeroizeOnDrop` bounds `crate::kem::Algorithm`, `crate::kem::MlKem`, `crate::ml_dsa::ParameterSet`, and `crate::slh_dsa::ParameterSet`), preserving every existing `admin/drop-glue-test` rejection (duplicate entries, unrecognized `ZeroizeOnDrop` mentions, or a parameter set tested in `zeroing.rs` without glue).
   - Emit the full `glue!(drop_*, SIZE_*, ...)` and `variant!(drop_key_pair, variant_key_pair_*, SIZE_VARIANT_*, ...)` entries deterministically:
     - Use canonical naming `drop_<module>_<type>` for non-generic types and `drop_<module>_<type>_<set>` for generic types (where `<set>` is the snake_case parameter-set name with any leading module/algorithm prefix stripped, e.g., `MlKem512` → `512`, `MlDsa44` → `44`, `SlhDsaSha2_128f` → `sha2_128f`, and `drop_boxed_<module>_<type>[_<set>]` for `Boxed<...>`).
     - Keep a small explicit `LEGACY_SYMBOL_NAMES` map for pre-existing shortened names (`drop_private`, `drop_secret`, `drop_ed25519`, `drop_hmac`, `drop_gcm_key`, `drop_slh_dsa_sha2_*`, etc.) so `admin/drop-cosim.rs` and `proofs/Rind/Drop/{X86_64Listing,Aarch64Listing}.lean` require zero symbol renames.
   - Fail `--check` with a unified diff whenever committed `admin/drop-glue.rs` disagrees with the generated output.
2. **Add missing `drop_files()` paths to `quest.toml`'s `[tests.drop-listings]` safely:**
   - Have `--fix` append any `drop_files()` paths missing from `[tests.drop-listings]`'s `paths = [...]` array in `quest.toml` (in sorted order) and **never delete existing entries**, preserving the non-`Drop` wipe files that `drop-listings` watches on purpose (`rind/src/low/generic/zeroise.rs`, `rind/src/low/mod.rs`, `rind/src/low/aarch64/cpu.rs`, `rind/src/low/x86_64/cpu.rs`, `rind/src/lib.rs`, and harness files).
   - Keep `--check` enforcing only the existing rule that every `drop_files()` path is covered by `[tests.drop-listings]` (no disk-existence deletion check, preserving `admin/drop-glue-test`'s minimal fixture tree and staying consistent with append-only `--fix`).
3. **Verify:**
   - Run `admin/drop-manifest --fix` and verify zero symbol changes against existing `admin/drop-glue.rs` and zero removed wipe paths in `quest.toml`, then run `admin/drop-manifest --check`, `admin/drop-glue-test`, `admin/drop-listings-test`, `admin/drop-listings`, `just ci`, and `sh/test-dispatch.sh`.

## Hosts

- linux - exercises `admin/drop-listings` and ELF drop-glue compilation

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - updates key types covered by `admin/drop-glue.rs`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - updates key types covered by `admin/drop-glue.rs`
