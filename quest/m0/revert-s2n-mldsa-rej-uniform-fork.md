# [S] Revert #3189's s2n-bignum ML-DSA rej_uniform fork diff back to upstream

## Goal

Revert [PR #3189](https://github.com/kixel-ai/rind/pull/3189)'s unmerged upstream draft fork additions (`awslabs/s2n-bignum#500`) from `thirdparty/s2n-bignum/` and regenerate Rind's AArch64 `mldsa_rej_uniform_vartime` assembly and HOL Light proof bindings back to unmodified upstream `s2n-bignum` (`aa59eba4`), while keeping `#3189`'s exhaustive mask unit test (`rind/src/low/generic/mldsa_poly.rs`) and recorded A/B benchmark notes (`benchmarks/mldsa-native-december.md`).

Non-goals: dropping the new exhaustive accept/reject mask unit test in `rind/src/low/generic/mldsa_poly.rs`, erasing the measured benchmark table in `benchmarks/mldsa-native-december.md`, or changing `thirdparty/s2n-bignum`'s base commit (tracked in [s2n-december](/quest/m4/s2n-december.md) and [upstream-updates](/quest/m1/upstream-updates.md)).

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ revert `#3189`'s `thirdparty/s2n-bignum` fork diff back to unmodified upstream `s2n-bignum` and wait for `awslabs/s2n-bignum#500` to merge upstream before taking it (rejected: keeping `#3189` on the fork and waiting for `upstream-updates.md` to drop the diff later). Why: `#3189` gained only 4–6% on AArch64 ML-DSA keygen and uncached load+verify (0% on signing and cached verify) at the cost of expanding `thirdparty/s2n-bignum` with an unmerged draft PR + 499-line modified HOL Light proof, downgrading `mldsa_rej_uniform_VARIABLE_TIME`'s provenance from unmodified audited upstream to Rind's fork (blocking future `✓` unless upstream merges `#500` or the maintainer signs the forked proof), breaking `admin/prove bytes` on `main` (`#3208` → `#3211`), and adding merge-conflict debt against `#3170`.

1. **Revert the `thirdparty/s2n-bignum` fork diff and regenerated files from `#3189` + `#3211`:**
   - Restore `thirdparty/s2n-bignum/arm/mldsa/mldsa_rej_uniform_VARIABLE_TIME.S` and `thirdparty/s2n-bignum/arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml` to unmodified upstream `aa59eba4` and remove both bullets from `thirdparty/s2n-bignum/RIND.md`.
   - Regenerate `rind/src/low/aarch64/mldsa_rej_uniform_vartime.rs`, `proofs/Rind/Aarch64/Generated/MlDsaRoutines.lean` (restoring the unmodified upstream citation without `#3211`'s fork doc comment), `proofs/Rind/Aarch64/MlDsaRoutines.lean`, `benchmarks/lean-proofs/aarch64/mldsa.json`, and `admin/ledger-test` fixtures as needed.
2. **Keep the unit test and update provenance notes:**
   - Keep `rind/src/low/generic/mldsa_poly.rs`'s exhaustive accept/reject mask unit test (verifying it passes against the restored upstream sampler).
   - Keep the measured table in `benchmarks/mldsa-native-december.md` and note that the `#500` port was reverted from `thirdparty/s2n-bignum` to preserve unmodified upstream provenance until `awslabs/s2n-bignum#500` merges.
   - Update `UPSTREAM.md`, `quest/m5/speed/README.md`, and `quest/m1/upstream-updates.md` to record that `awslabs/s2n-bignum#500` was reverted from the fork and is deferred until upstream merges.
3. **Validate:**
   - Run `admin/regenerate`, `just prove-bytes`, `just prove lean --changed`, `admin/ledger check`, `admin/ledger-test`, and `just ci`.

## Hosts

- linux - runs HOL Light `prove-bytes`, `admin/regenerate`, and Lean proofs on Linux (`azure-arm` or `azure-x64`)

## Related

- [Take what rind's upstreams changed since their pins](/quest/m1/upstream-updates.md) - will pick up `awslabs/s2n-bignum#500` cleanly once upstream merges it
- [Refresh s2n-bignum for the December P-384 changes](/quest/m4/s2n-december.md) - removes fork conflict surface when bumping `thirdparty/s2n-bignum`'s base
