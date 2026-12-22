# [M] Ship deferred high-win speedups behind non-proof feature gate

## Goal

Ship the remaining 12 x86_64 P-521 `shrd`-free routines (25–27% faster on Skymont E-cores) and the aarch64 AES-GCM `short()` 4-block unroll behind `#[cfg(not(feature = "proof"))]`. Preserve the existing paths for Lean verification, keep `benchmarks/verified.toml` accurate for `!proof` timings, and keep both proof quests open until each faster path can replace the slower one.

Non-goals: reviving <6% historically rejected micro-wins (`bn_powerx5` at 16/32 words, `bn_mul_mont_gather5`, `!adx` `ecp_nistz256`, A72 aws-lc Keccak-f), weakening `feature = "proof"` coverage, or closing either underlying proof quest before its foundation proof lands.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`, superseding the earlier proof-first landing rulings in [X448](https://github.com/kixel-ai/rind/pull/2160) and [aarch64-aes-gcm-short-4x](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) specifically for `!proof` builds): ✅ ship the three previously deferred high-win speedups (X448 comb, remaining 12 x86_64 P-521 `shrd`-free routines, and aarch64 AES-GCM `short()` 4-block unroll) immediately behind `#[cfg(not(feature = "proof"))]` while their proof quests promote each into `proof` and delete the slower path once proven (rejected: gating existing in-tree paths only; reviving historically rejected <6% wins).

[The X448 comb proof](https://github.com/kixel-ai/rind/pull/2160) covered both targets before Curve448 was scheduled for removal in [remove-curve448](/quest/m1/remove-curve448.md) (no split needed).

- **Prerequisite: translate the proof build.** Each split makes the `proof` build diverge from the default build that `admin/prove` translates, so first make `admin/prove` translate and byte-check the `feature = "proof"` build for every split file, and have `benchmarks/verified.toml` distinguish the two series ([maintainer decision](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)).
- **x86_64 P-521 `shrd`-free (remaining 12 routines in `rind/src/low/x86_64/`):**
  - First check whether [p521-shrd-free](/quest/m5/speed/p521-shrd-free/README.md) has already landed with foundation proofs.
  - Otherwise, extend `admin/parse-asm/peephole.py` to emit `shrd`-free rewrites of all 12 remaining s2n-bignum P-521 files (`bignum_inv_p521.rs`, `bignum_sqr_p521.rs`, `p521_jadd.rs`, `p521_jdouble.rs`, `p521_jmixadd.rs`, `p521_jscalarmul.rs`, `bignum_mul_p521_alt.rs`, `bignum_sqr_p521_alt.rs`, `p521_jadd_alt.rs`, `p521_jdouble_alt.rs`, `p521_jmixadd_alt.rs`, and `p521_jscalarmul_alt.rs`) behind `#[cfg(not(feature = "proof"))]`, keeping unmodified s2n-bignum HOL Light bytes under `#[cfg(feature = "proof")]` (including `bignum_mul_p521.rs` until its peephole bisimulation rests on foundations).
  - Verify `admin/regenerate` stays clean and all rewritten routines pass Wycheproof/differential tests, `admin/ctgrind`, `admin/ct-binsec`, `admin/ct-vartime`, and `swole` on Skymont E-cores and P-cores.
- **aarch64 AES-GCM `short()` 4-block unroll (`rind/src/low/aarch64/aes_gcm.rs`):**
  - First check whether [aarch64-aes-gcm-short-4x](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) has already landed.
  - Otherwise, ship the 4-block interleaved AES/PMULL `short()` routine in AArch64 `global_asm!` (no `core::arch` SIMD intrinsics, matching [simd-to-asm/aarch64-aes-gcm](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md)) on `#[cfg(not(feature = "proof"))]` (preserving the `<= 32 B` path and `AesGcm::seal` frame inlining per [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913)). Because AES-GCM is excluded under `feature = "proof"` until [aes-portable](/quest/m3/verified/aes-portable.md) lands, keep the proven per-block `short()` path only where compiled/translated (zero dead-code warnings) until AES-GCM is enabled under `proof`.
  - Verify with `kernels_match_composed`, `counter_wraps`, `admin/ct-qemu`, and paired `swole` runs on Apple silicon and Neoverse.
- **Proof-mark accuracy & validation:**
  - Update `benchmarks/verified.toml` so the affected `!proof` (`rind` default) rows for x86_64 P-521 and aarch64 AES-GCM do not claim full proof coverage (`?` or `✓`) over the new unproven `!proof` code while `rind-proof` carries the proven marks.
  - Pass `just ci`, `admin/prove bytes`, `admin/prove lean`, `admin/ctgrind`, and paired `swole` benchmarks for both default (`!proof`) and `--features proof`. Update `ALGORITHMS.md` and `benchmarks/gaps.toml` for the `!proof` paths.

## Waiting

- Rind proofs: the [proof-feature epic](/quest/m1/proof-feature/README.md) is parked until a TLS 1.3 cipher suite is ✓ on a tier-1 target and `admin/prove` translates the `proof` build ([maintainer decision](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)). Check the epic's `## Waiting` item; this clears with it.

## Required

- [Add proof feature, compile-time gates, and foundation enforcement](/quest/m1/proof-feature/feature-and-gates.md) - introduces the `proof` feature gate so proven paths stay isolated
- [Benchmark proof and non-proof builds side-by-side in rind-bench and site](/quest/m1/proof-feature/dual-benchmarks.md) - separates `rind-proof` from default `!proof` timings so `benchmarks/verified.toml` never marks unproven default paths as proven

## Related

- [x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs](/quest/m5/speed/p521-shrd-free/README.md) - promotes P-521 `shrd`-free into `proof` and removes the split
- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - promotes aarch64 `short()` 4x into `proof` and removes the split
