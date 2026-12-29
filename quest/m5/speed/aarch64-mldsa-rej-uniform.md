# [M] Port AArch64 ML-DSA rej_uniform and measure end-to-end impact

## Goal

Port [awslabs/s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500) (`65711e59`, AArch64 `mldsa_rej_uniform_VARIABLE_TIME` load and mask-packing optimization together with its HOL Light correctness and memory-safety proofs) into `thirdparty/s2n-bignum`, regenerate `rind/src/low/aarch64/mldsa_rej_uniform_vartime.rs`, and measure its paired end-to-end A/B impact on `azure-arm` across ML-DSA-44, ML-DSA-65, and ML-DSA-87 (`keygen`, `load + verify`, `sign`, and `cached verify`, with `aws-lc-rs` as reference) — evaluating [pq-code-package/mldsa-native `e9e232d6`](https://github.com/pq-code-package/mldsa-native/commit/e9e232d6a6279f2ce167e9a29c8319bc55ab07d6)'s no-rejection fast path in a separate paired A/B on top of `#500`:

- If the `#500` port delivers a repeatable end-to-end improvement across ML-DSA-44/65/87 on `azure-arm` with no regression — weighing the trust-base cost that patching `thirdparty/s2n-bignum` moves `mldsa_rej_uniform_VARIABLE_TIME` outside the unmodified upstream `s2n-bignum` foundation (`proofs/docs/trust-base.md:321`) until upstream merges `#500` or the maintainer signs the theorem — ship it with passing differential tests, `just abi-check mldsa`, `admin/prove-bytes`, `admin/apple-bytes`, HOL Light replay (`arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml`), `admin/ctgrind`, and `just prove lean --changed`. Add `e9e232d6` only if its incremental end-to-end win over `#500` justifies porting its upstream HOL Light correctness and memory-safety proofs into `thirdparty/s2n-bignum` (never ship unproven: the ~8.0%–11.9% combined-sampler ceiling is well below `AGENTS.md`'s 20% exception bar).
- Otherwise retain the current `s2n-bignum` routine and record the measured end-to-end revisions, host, variability, and negative decision in `benchmarks/mldsa-native-december.md`.

Non-goals: porting x86_64 `mldsa_rej_uniform`, changing `mldsa_chknorm` or NTT/INTT kernels, changing rejection order or ML-DSA public APIs, shipping unproven assembly, or advancing `thirdparty/s2n-bignum`'s base commit (owned by [s2n-december](/quest/m4/s2n-december.md)).

## Plan

Decided 2026-12-29 (`/quest-import`, [#3175](https://github.com/kixel-ai/rind/issues/3175), following the [PR #3168 maintainer decision](https://github.com/kixel-ai/rind/pull/3168#issuecomment-8190301435)):

- ✅ Port proven [awslabs/s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500) (`65711e59`) into `thirdparty/s2n-bignum` per [CONTRIBUTING.md#upstream](/CONTRIBUTING.md#upstream), run paired end-to-end A/B benchmarks on `azure-arm`, and evaluate `mldsa-native` `e9e232d6` separately on top of `#500` (shipping `e9e232d6` only if its incremental end-to-end gain justifies porting its upstream HOL Light proofs) (rejected: closing because Rind already beats `aws-lc-rs`; waiting for upstream `#500` to merge; bundling unproven `e9e232d6`; folding into [s2n-december](/quest/m4/s2n-december.md)).

Context and ceiling (`benchmarks/mldsa-native-december.md:24-61,112-123`):

- Bare `rej_uniform` measured 40 ns vs 150 ns (~110 ns/call saved) on Neoverse-V3 (`azure-arm`) for `mldsa-native` at `6019e0d2`, which includes both `#500`'s load/mask-packing changes and `e9e232d6`'s no-rejection fast path; `#500` alone is unmeasured.
- In `rind/src/mid/mldsa.rs:729,823,1160,1219,1375-1474`, `expand_a` and `fill_row` call `low::mldsa_rej_uniform_vartime` (`rind/src/low/aarch64/mldsa.rs:84-93`) `K * L` = 16 / 30 / 56 times for ML-DSA-44 / 65 / 87 during `keygen` and `load + verify`, giving an ~8.0%–11.9% upper bound for `mldsa-native`'s combined sampler (`#500` + `e9e232d6`) on `keygen` and `load + verify` and 0% on `sign` and `cached verify` (which reuse the cached expanded matrix `A`).
- `awslabs/s2n-bignum#500` (`65711e59fba466542d00571cd98dca87da857180`) keeps the exact ABI (`x0=r`, `x1=buf`, `x2=buflen`, `x3=table`), lookup table (`MLDSA_REJ_UNIFORM_TABLE` at `rind/src/low/aarch64/mldsa.rs:125-145`), and HOL Light theorem names (`MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT` and `MLDSA_REJ_UNIFORM_SUBROUTINE_SAFE` in `admin/hol-axioms-aarch64.toml:448-454`, `ALGORITHMS.md:977`). Patching the fork directly needs no `## Waiting` per [CONTRIBUTING.md#upstream](/CONTRIBUTING.md#upstream), but note the trust-base cost: per `proofs/docs/trust-base.md:321`, any theorem whose proof or routine rind's fork changes leaves the unmodified upstream `s2n-bignum` foundation (`admin/hol-axioms:1142-1143` switches its citation from `awslabs` to `thirdparty/s2n-bignum/`). No `✓` is lost today because AArch64 ML-DSA rows are currently `assumed`, but earning a future `✓` will require upstream `s2n-bignum` to merge `#500` (and move the fork base past it) or a maintainer signature on the changed theorem.

Implementation steps:

1. **Port `awslabs/s2n-bignum#500` (`65711e59`) into `thirdparty/s2n-bignum` and regenerate:**
   - Apply `65711e59fba466542d00571cd98dca87da857180`'s changes to `thirdparty/s2n-bignum/arm/mldsa/mldsa_rej_uniform_VARIABLE_TIME.S` and `thirdparty/s2n-bignum/arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml`, list both files under `Changed files` in `thirdparty/s2n-bignum/RIND.md`, and add `#500` to the `s2n-bignum` fork entry in `UPSTREAM.md:18-19` (preserving upstream copyright/SPDX headers per `admin/upstream-licenses.toml:441` and `CONTRIBUTING.md#upstream`).
   - Regenerate `rind/src/low/aarch64/mldsa_rej_uniform_vartime.rs` with `just parse-asm mldsa` (`admin/parse-asm/driver.mldsa.py:457-471`). Verify `admin/parse-asm/parse.py` and `admin/parse-asm/driver.py` parse, emit, and track register clobbers accurately for every newly used instruction form (`ldp q0, q1, [x1]`, 2-register `tbl v17.16b, { v0.16b, v1.16b }, v21.16b`, `trn1`, `ubfx`, `movi v28.4s, #0x80, lsl #16`, `mul v29.4s`, `fmov d31, x7`), updating `parse.py`/`driver.py` if any form is misparsed or misses a clobber.
   - Verify `admin/hol-axioms-aarch64.toml:448-454`, regenerate `proofs/Rind/Aarch64/Generated/MlDsaRoutines.lean:103-111` (which switches the citation to `thirdparty/s2n-bignum/` per `admin/hol-axioms:1142-1143`), update the hand-written `awslabs` comment link at `proofs/Rind/Aarch64/MlDsaRoutines.lean:338`, and confirm `proofs/Rind/Aarch64/MlDsaRoutines.lean:350-355,411-413,642-666` requires zero spec changes.
2. **Run paired end-to-end A/B benchmarks on `azure-arm` (`#500`, and `e9e232d6` separately):**
   - On `azure-arm` (Neoverse-V3, quiet/reserved cores), run paired `swole bench` comparisons on `rind-bench/benches/mldsa.rs` (`mldsa{44,65,87}_{keygen,load_verify,sign,verify}`, instantiated at `:450-485`, with `aws-lc-rs` as reference):
     - First A/B: `#500` vs unchanged `main`.
     - Second A/B (separate experiment on top of `#500`): `#500` + [mldsa-native `e9e232d6`](https://github.com/pq-code-package/mldsa-native/commit/e9e232d6a6279f2ce167e9a29c8319bc55ab07d6)'s no-rejection fast path vs `#500` alone.
   - Record revisions, host, sample variability / 95% confidence intervals, and published-row deltas in `benchmarks/mldsa-native-december.md`.
   - Apply the adoption gate:
     - Keep `#500` if it shows a clean, repeatable end-to-end improvement on `keygen` and `load + verify` across ML-DSA-44/65/87 with no regression on `sign` or `cached verify`, justifying carrying a fork-changed theorem outside the unmodified upstream `s2n-bignum` foundation (`proofs/docs/trust-base.md:321`) until upstream merges `#500` or the maintainer signs it.
     - Keep `e9e232d6` on top of `#500` only if its incremental end-to-end win over `#500` justifies porting its upstream HOL Light correctness and memory-safety proofs (`proofs/hol_light/aarch64/proofs/mldsa_rej_uniform_aarch64_asm.ml` and helper lemma in `aarch64_utils.ml`) into `thirdparty/s2n-bignum/arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml` (never ship unproven).
     - If neither moves the published rows materially (or the gain does not justify leaving the unmodified upstream `s2n-bignum` foundation), revert the assembly changes and land the negative end-to-end measurements and rationale in `benchmarks/mldsa-native-december.md`.
3. **Verify correctness, emitted bytes, proofs, and constant-time coverage (when adopting):**
   - Run `just test mldsa` (differential vectors against `aws-lc-rs` / Wycheproof / ACVP, plus edge cases exercising rejection order, all-accepted 16-candidate blocks, multiple-of-24 buffer lengths, and `offset > 0` fallback parity) and `just abi-check mldsa`.
   - Check emitted bytes and fork hygiene: `admin/prove-bytes` (`just prove-bytes --routine mldsa_rej_uniform_vartime`), `admin/apple-bytes`, and `admin/regenerate --only s2n-bignum`.
   - Replay HOL Light and check Lean proofs: `sh/subshell.sh hol-light -- admin/prove hol-light aarch64` (replaying `arm/proofs/mldsa_rej_uniform_VARIABLE_TIME.ml` for `MLDSA_REJ_UNIFORM_SUBROUTINE_CORRECT` and `MLDSA_REJ_UNIFORM_SUBROUTINE_SAFE`, refreshing `benchmarks/hol-replays.json` if needed), `just prove lean --changed` (covering `benchmarks/verified/mldsa.toml:1-54`), and `admin/bench-report check`.
   - Run `admin/ctgrind` (`just ctgrind unit mldsa` / `mldsa` integration checks) and confirm `benchmarks/constant-time.toml:97-107,332-335` and `ALGORITHMS.md:977` remain accurate (`rej_uniform` runs only on public `rho`-expanded streams; signing and keygen CT coverage stays green).
   - Run `just ci`.

## Hosts

- linux - HOL Light replay, Lean proof checking, `admin/prove-bytes`, and `admin/ctgrind` run on Linux
- aarch64 - paired end-to-end ML-DSA A/B benchmarks on `azure-arm` (Neoverse-V3) and AArch64 ABI/unit tests require `aarch64`

## Closes

- [#3175](https://github.com/kixel-ai/rind/issues/3175)

## Related

- [Refresh s2n-bignum for the December P-384 changes](/quest/m4/s2n-december.md) - touches `thirdparty/s2n-bignum` and `RIND.md` base commits
- [Prove ML-DSA over its translated parameter-set impls](/quest/m1/foundations/mldsa-real-params-proofs.md) - sibling ML-DSA Lean proof work over the same public API theorems
