# [M] Ship deferred high-win speedups behind non-proof feature gate

## Goal

Ship the three high-win speedups previously held back for proofs immediately behind `#[cfg(not(feature = "proof"))]` — X448 Ed448 fixed-base comb (3.3× public-key speedup), the remaining 12 x86_64 P-521 `shrd`-free routines (25–27% faster on Skymont E-cores), and aarch64 AES-GCM `short()` 4-block unroll — while preserving the existing proven paths for `proof` / Lean verification, keeping `benchmarks/verified.toml` accurate for `!proof` timings, and keeping their three proof quests open to promote each into `proof` and delete the slower path once proven.

Non-goals: reviving <6% historically rejected micro-wins (`bn_powerx5` at 16/32 words, `bn_mul_mont_gather5`, `!adx` `ecp_nistz256`, A72 aws-lc Keccak-f), weakening `feature = "proof"` coverage, or closing the three underlying proof quests before their foundation proofs land.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`, superseding the earlier proof-first landing rulings in [x448-comb-proof](/quest/m5/speed/x448-comb-proof.md) and [aarch64-aes-gcm-short-4x](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) specifically for `!proof` builds): ✅ ship the three previously deferred high-win speedups (X448 comb, remaining 12 x86_64 P-521 `shrd`-free routines, and aarch64 AES-GCM `short()` 4-block unroll) immediately behind `#[cfg(not(feature = "proof"))]` while their proof quests promote each into `proof` and delete the slower path once proven (rejected: gating existing in-tree paths only; reviving historically rejected <6% wins).

- **X448 fixed-base Ed448 comb (`rind/src/mid/x448.rs`, `rind/src/low/generic/curve448.rs`):**
  - First check whether [x448-comb-proof](/quest/m5/speed/x448-comb-proof.md) ([kixel-ai/rind#2160](https://github.com/kixel-ai/rind/pull/2160)) has already landed — if so, X448 is already proven on both paths and needs no split.
  - Otherwise, expose `low::generic::curve448`'s verified 27 KiB Ed448 comb behind `#[cfg(not(feature = "proof"))]` in `mid/x448.rs` `PrivateKey::public_key` (mapping `k = 4L -> 0`), keeping the proven RFC 7748 Montgomery ladder under `#[cfg(feature = "proof")]`.
- **x86_64 P-521 `shrd`-free (remaining 12 routines in `rind/src/low/x86_64/`):**
  - First check whether [p521-shrd-free](/quest/m5/speed/p521-shrd-free.md) has already landed with foundation proofs.
  - Otherwise, extend `admin/parse-asm/peephole.py` to emit `shrd`-free rewrites of all 12 remaining s2n-bignum P-521 files (`bignum_inv_p521.rs`, `bignum_sqr_p521.rs`, `p521_jadd.rs`, `p521_jdouble.rs`, `p521_jmixadd.rs`, `p521_jscalarmul.rs`, `bignum_mul_p521_alt.rs`, `bignum_sqr_p521_alt.rs`, `p521_jadd_alt.rs`, `p521_jdouble_alt.rs`, `p521_jmixadd_alt.rs`, and `p521_jscalarmul_alt.rs`) behind `#[cfg(not(feature = "proof"))]`, keeping unmodified s2n-bignum HOL Light bytes under `#[cfg(feature = "proof")]` (including `bignum_mul_p521.rs` until its peephole bisimulation rests on foundations).
  - Verify `admin/regenerate` stays clean and all rewritten routines pass Wycheproof/differential tests, `admin/ctgrind`, `admin/ct-binsec`, `admin/ct-vartime`, and `swole` on Skymont E-cores and P-cores.
- **aarch64 AES-GCM `short()` 4-block unroll (`rind/src/low/aarch64/aes_gcm.rs`):**
  - First check whether [aarch64-aes-gcm-short-4x](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) has already landed.
  - Otherwise, ship the 4-block interleaved AES/PMULL `short()` loop on `#[cfg(not(feature = "proof"))]` (preserving the `<= 32 B` path and `AesGcm::seal` frame inlining per [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913)). Because AES-GCM is excluded under `feature = "proof"` until [aes-portable](/quest/m3/verified/aes-portable.md) lands, keep the proven per-block `short()` loop only where compiled/translated (zero dead-code warnings) until AES-GCM is enabled under `proof`.
  - Verify with `kernels_match_composed`, `counter_wraps`, `admin/ct-qemu`, and paired `swole` runs on Apple silicon and Neoverse.
- **Proof-mark accuracy & validation:**
  - Update `benchmarks/verified.toml` so the affected `!proof` (`rind` default) rows for X448, x86_64 P-521, and aarch64 AES-GCM do not claim full proof coverage (`?` or `✓`) over the new unproven `!proof` code while `rind-proof` carries the proven marks.
  - Pass `just ci`, `admin/prove bytes`, `admin/prove lean`, `admin/ctgrind`, and paired `swole` benchmarks for both default (`!proof`) and `--features proof`. Update `ALGORITHMS.md` and `benchmarks/gaps.toml` for the `!proof` paths.

## Required

- [Add proof feature, compile-time gates, and foundation enforcement](/quest/m1/proof-feature/feature-and-gates.md) - introduces the `proof` feature gate so proven paths stay isolated
- [Benchmark proof and non-proof builds side-by-side in rind-bench and site](/quest/m1/proof-feature/dual-benchmarks.md) - separates `rind-proof` from default `!proof` timings so `benchmarks/verified.toml` never marks unproven default paths as proven

## Related

- [Prove Ed448 comb computes X448 public keys and switch derivation](/quest/m5/speed/x448-comb-proof.md) - promotes X448 comb into `proof` and removes the split
- [x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs](/quest/m5/speed/p521-shrd-free.md) - promotes P-521 `shrd`-free into `proof` and removes the split
- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - promotes aarch64 `short()` 4x into `proof` and removes the split
