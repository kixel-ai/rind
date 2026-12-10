# [M] ML-DSA's proofs hold without loop bounds

## Goal

ML-DSA-44, -65, and -87 key generation, hedged signing, and verification (loaded key and load-and-verify) have theorems with no assumption that FIPS 204's ExpandA, ExpandS, SampleInBall, or signing loops finish. Each states rind's result for every input: FIPS 204's result wherever FIPS 204 finishes, never a failure or panic it doesn't specify, and otherwise running forever. The one exception is verification of a signature FIPS 204 refuses without needing its samples, such as one whose `z` is out of range. rind refuses it before sampling, so it refuses even where FIPS 204's sampling would never finish. Every `mldsa*` entry in `benchmarks/verified.toml` on x86_64 with AVX2 and on aarch64 then earns the strict ✓, the keygen and verify entries once [the expansion cache's model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) has also landed.

Non-goals: changing any Rust; the streaming `Signer` and `Verifier`; x86_64 without AVX2, whose portable ML-DSA has no proof.

## Plan

Route (maintainer, 2026-12-07, `/quest-plan`): ✅ prove that rind computes the same partial function as FIPS 204 (rejected: adding bounds to the Rust and failing past them), as [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740) does for `SampleNTT`.

verified-garbage's FIPS 204 spec (`proofs/verified-garbage/VerifiedGarbage/Spec/MlDsa.lean`) takes `Bounds`, one per loop, and returns `none` when a loop exceeds its bound. FIPS 204's unbounded algorithm returns `x` when the bounded one returns `some x` for some bounds, and larger bounds give the same result.

- **Key generation** already has both halves: `from_seed_87` and `generate_87` (`Rind/X86_64/MlDsaKeyPair.lean`) give the spec's keys for any bounds within which it finishes, `from_seed_87_returns` gives bounds for any key rind returns, and `from_seed_diverges` covers the rest, for all three parameter sets. Check that together they exclude a failure and match the form above. No new loop proof is needed. Both theorems still take `hrc` (`ReuseCache.new` returns), which [reuse-cache-model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) proves. So the keygen entries take the full status, with a `proof` naming both theorems, only once that quest has also landed; until then their note names only the cache.
- **Signing**: `sign_87` (`Rind/X86_64/MlDsaSignApi.lean`) and its `_returns` twin already give both directions for bounds whose signing bound keeps κ within 16 bits. The remaining gap is the end of the signing loop. rind stops at `MAX_KAPPA` (`rind/src/mid/mldsa.rs`, mldsa-native's 16-bit nonce limit) and returns `Err(Error::Fault)`. That is far past FIPS 204 Appendix C's minimum (Table 3, `minBounds`), so it is a bounded signing loop the standard allows. State the theorem at rind's concrete attempt limit, and separate its three outcomes:
  - a signature, which is the spec's at that signing bound for some sampler bounds;
  - `Fault` when every attempt rejects, which is the spec's `none` at that signing bound when ExpandA and SampleInBall finish;
  - running forever when a sampler never finishes.
- **Verification** (`MlDsaVerify.lean`, `MlDsaVerifyFips.lean`, `MlDsaApi.lean`) proves agreement for any bounds within which ExpandA and SampleInBall finish. Add the `⦃ ⦄div` half: rind never fails beyond its specified errors, and if it returns after sampling, some bounds make the spec finish with the same verdict. `expand_a_dspec` (`MlDsaExpand.lean`) and `sample_in_ball_dspec` (`MlDsaBall.lean`) already give the loop halves through `loop_dspec`. Prove separately the inputs rind refuses before sampling, such as a `z` out of range: the spec refuses each of them for every bounds within which it finishes, even though it samples first. Where no bounds suffice, the cache may never be built, so this half needs a `⦃ ⦄div` form of `Kept`, which [reuse-cache-model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) proves. Until that lands, take that form as a hypothesis, and keep the cache in the verify entries' note.
- Re-pin both targets' `Axioms.lean`. Update the `verified.toml` header comment that says every ML-DSA entry takes a `?`, plus `proofs/README.md` and `ALGORITHMS.md`. Then run `admin/bench-report render`.

## Hosts

- linux - `admin/prove lean` translates the Rust with Charon and Aeneas from the `prove` nix dev shell, which Windows lacks, so the proofs cannot be built there
- macos - aarch64 macOS translates and builds the Lean proofs (`proofs/README.md`), but its full `admin/prove lean` exits nonzero for the x86_64 intrinsic vectors it cannot run, so build the touched modules there and leave the full run to Linux

## Related

- [ReuseCache has a quote-checked hand model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) - the other half of ML-DSA verification's `?`
- [A native Windows host runs the Lean proof chain](/quest/m0/windows-prove-lean.md) - when it lands, delete this quest's `## Hosts`, a stopgap
