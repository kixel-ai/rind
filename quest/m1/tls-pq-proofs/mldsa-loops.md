# [M] ML-DSA's proofs hold without loop bounds

## Goal

ML-DSA-44, -65, and -87 key generation, hedged signing, and verification (loaded key and load-and-verify) have theorems with no assumption about FIPS 204's ExpandA, ExpandS, SampleInBall, or signing loops. Each states that rind returns exactly the result FIPS 204 returns, and returns nothing where FIPS 204 does not finish. So, together with [the expansion cache's model](/quest/m1/tls-pq-proofs/reuse-cache-model.md), every `mldsa*` entry in `benchmarks/verified.toml` earns the strict ✓ on x86_64 and aarch64.

Non-goals: changing any Rust; the streaming `Signer` and `Verifier`.

## Plan

Route (maintainer, 2026-12-07, `/quest-plan`): ✅ prove that rind computes the same partial function as FIPS 204 (rejected: adding bounds to the Rust and failing past them), as [the ML-KEM quest](/quest/m1/tls-pq-proofs/mlkem-halts.md) does for `SampleNTT`.

- verified-garbage's FIPS 204 spec (`proofs/verified-garbage/VerifiedGarbage/Spec/MlDsa.lean`) takes `Bounds`, one per loop, and returns `none` when a loop exceeds its bound. FIPS 204's unbounded algorithm returns `x` when the bounded one returns `some x` for some bounds, and larger bounds give the same result. The target statement per operation: rind returns `r` if and only if some bounds make the spec return `some r`.
- Key generation and signing already prove one direction, `rind returns r → ∃ bounds, spec = some r` (`Rind/X86_64/MlDsaKeyPair.lean`, `MlDsaSignFips.lean`, `MlDsaSignApi.lean`). Add the converse: if some bounds make the spec finish, rind's XOF loops finish within the same output bytes and so return. This is a termination measure on bytes consumed, not the fixpoint lemma.
- Verification already proves agreement for any bounds within which ExpandA and SampleInBall finish (`MlDsaVerify.lean`, `MlDsaVerifyFips.lean`, `MlDsaApi.lean`). Add the converse, `rind returns → ∃ such bounds`, with [the ML-KEM quest](/quest/m1/tls-pq-proofs/mlkem-halts.md)'s lemma about Aeneas loops.
- The signing loop is already bounded in the Rust: it stops at `MAX_KAPPA` (`rind/src/mid/mldsa.rs`), mldsa-native's 16-bit nonce limit, which is far more iterations than FIPS 204 Appendix C's Table 3 minimum (`minBounds`). State that bound concretely, as the spec's signing-loop bound, so failing past it is the bounded spec's `none`. Keep the "within κ's 16 bits" wording only if the theorem still needs it.
- Re-pin both targets' `Axioms.lean`, give the keygen and sign entries the full status and the verify entries the full status once [the cache model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) has also landed (until then their note keeps only the cache half), and update the `verified.toml` header comment, `proofs/README.md`, and `ALGORITHMS.md`. Then run `admin/bench-report render`.

## Required

- [No ML-KEM proof assumes SampleNTT finishes](/quest/m1/tls-pq-proofs/mlkem-halts.md) - lands the lemma about Aeneas loops that verification's converse uses
