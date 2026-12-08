# [M] No ML-KEM proof of the verified-garbage glue or portable sampler assumes SampleNTT finishes

## Goal

The ML-KEM theorems that [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) (verified-garbage's ML-KEM-768 glue) and [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) (the portable arithmetic) add hold without `Halts`, in [the form rind's own samplers take](/quest/m1/tls-pq-proofs/mlkem-halts.md). After this, no theorem in `proofs/` takes `Halts`. ML-KEM-768's entries on the tiers that run verified-garbage's routines then earn the strict ✓: encapsulation on every x86_64 CPU with AVX2 and on aarch64 with the SHA-3 instructions, and key generation and decapsulation with AVX-512. Those include the server side of `X25519MLKEM768`.

Non-goals: changing any Rust; the cold-tier ✓ for x86_64 without AVX2, which this restatement also gives but which the epic does not require.

## Plan

- verified-garbage's routines bound `SampleNTT` themselves and report when they reach the bound, and rind then falls back to its own arithmetic (`mid/mlkem.rs`). Their axioms already state a bounded contract, so restate only the fallback branch in #1558's `MlKemKem.lean` and `MlKemDecapKey.lean` theorems (`encaps_mitigated_fips`, `parse_mitigated_fips`, `keygen_mitigated_fips`, `decaps_undecoded_fips`) with [mlkem-halts](/quest/m1/tls-pq-proofs/mlkem-halts.md)'s sampler lemmas.
- Restate #1575's portable rejection sampler the same way, with `loop_dspec` from `Rind/Core.lean`.
- Re-pin both targets' `Axioms.lean`, and give the affected `benchmarks/verified.toml` entries the full status. Update `proofs/README.md` and `ALGORITHMS.md`, then run `admin/bench-report render`.

## Parked

- until [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) and [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) merge - both claimed m4 quests, which an m1 quest cannot list under `## Required`. Unpark once `quest/m4/verified/mlkem-vg.md` and `quest/m4/verified/mlkem-portable.md` are gone from `main`.

## Required

- [No ML-KEM proof of rind's own samplers assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts.md) - supplies the sampler lemmas and the restated API theorems this extends
