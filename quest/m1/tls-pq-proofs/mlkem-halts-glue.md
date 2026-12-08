# [M] No ML-KEM proof of the verified-garbage glue assumes SampleNTT finishes

## Goal

The ML-KEM-768 theorems that [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) adds for verified-garbage's routines hold without `Halts`, in [the form rind's own samplers take](/quest/m1/tls-pq-proofs/mlkem-halts.md). ML-KEM-768's entries on the tiers that run verified-garbage's routines then earn the strict ✓: encapsulation on x86_64 with AVX2 and on aarch64 with the SHA-3 instructions, and key generation and decapsulation with AVX-512. Those include the server side of `X25519MLKEM768`.

Non-goals: changing any Rust; the portable sampler on x86_64 without AVX2, which [its own quest](/quest/m4/verified/mlkem-portable-halts.md) restates.

## Plan

- verified-garbage's routines bound `SampleNTT` themselves and report when they reach the bound, and rind then falls back to its own arithmetic (`mid/mlkem.rs`). Their axioms already state a bounded contract, so only the fallback branch needs restating. Restate it in #1558's `MlKemKem.lean` and `MlKemDecapKey.lean` theorems (`encaps_mitigated_fips`, `parse_mitigated_fips`, `keygen_mitigated_fips`, `decaps_undecoded_fips`) with [mlkem-halts](/quest/m1/tls-pq-proofs/mlkem-halts.md)'s sampler lemmas.
- Re-pin both targets' `Axioms.lean`, and give the affected `benchmarks/verified.toml` entries the full status. Update `proofs/README.md` and `ALGORITHMS.md`, then run `admin/bench-report render`.

## Parked

- until [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) merges - its quest is a claimed m4 quest, which an m1 quest cannot list under `## Required`. Unpark once `quest/m4/verified/mlkem-vg.md` is gone from `main`.

## Required

- [No ML-KEM proof of rind's own samplers assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts.md) - supplies the sampler lemmas and the restated API theorems this extends
