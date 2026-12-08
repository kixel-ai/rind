# [L] No ML-KEM proof assumes SampleNTT finishes

## Goal

Every ML-KEM-512, -768, and -1024 theorem in `proofs/` holds without the `Halts` hypothesis (`proofs/Rind/MlKemSample.lean`). Each states that rind returns FIPS 203's result exactly when FIPS 203's `SampleNTT` loop finishes on each matrix input, and returns nothing otherwise. So every ML-KEM entry in `benchmarks/verified.toml` whose only shortfall is that assumption earns the strict ✓.

Non-goals: changing any Rust, bounding the loop, or proving that `SampleNTT` finishes on every input, which would take all 2^272 inputs or a property of SHAKE128 that no one has proven.

## Plan

Route (maintainer, 2026-12-07, `/quest-plan`): ✅ prove that rind computes the same partial function as FIPS 203. FIPS 203's own while loop has no bound (its Appendix B), so where it never finishes there is no specified result, and rind's loop never finishes either. That makes the theorem hypothesis-free and earns the ✓. Rejected: capping the loop at the bound Appendix B allows and failing past it, which would make infallible calls like `decapsulate` fail, changes behavior and possibly the public API, and differs from aws-lc-rs.

- Today each sampler theorem proves `Halts M → rind returns SampleNTT's result`. Add the converse: if rind's sampler returns, `Halts` holds of each input it read. Each sampler keeps a count of accepted candidates that its existing proof already ties to `acc M (3 * t)` after `t` blocks, so a return after `t` blocks gives `Halts`'s witness. Prove it once, generically, as a lemma about Aeneas's `loop` (a `partial_fixpoint`, as in `proofs/Rind/Core.lean`): a loop that returns `ok` did so after finitely many iterations, so an invariant that holds at every iteration holds at the last. Put the lemma in `Rind/Core.lean` so the [ML-DSA quest](/quest/m1/tls-pq-proofs/mldsa-loops.md) can reuse it.
- Cover every sampler rind runs:
  - the four-way sampler and its tail, `sample_ntt_spec` and `tail_case` (`Rind/X86_64/MlKemSample.lean`, `Rind/X86_64/MlKemTail.lean`, which `admin/prove` also writes for aarch64);
  - the AVX-512 eight-way sampler (`Rind/X86_64/MlKemSample8x.lean`);
  - ML-KEM-768's AVX2 key generation rows (`Rind/X86_64/MlKemKeygenRow.lean`);
  - and, once they are on `main`, the verified-garbage fallback ([kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558), `MlKemKem.lean` and `MlKemDecapKey.lean`) and the portable sampler ([kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575)).
- Restate the API theorems in `Rind/X86_64/MlKemApi.lean` (key generation, parsing, encapsulation, decapsulation) and their callers in `MlKemKem.lean`, `MlKemDecapKey.lean`, `MlKemKeygen.lean`, and `XWing.lean` in this form: for every input, rind returns `ok r` if and only if `Halts` holds of each matrix input, and then `r` is FIPS 203's result. Re-pin each in both targets' `Axioms.lean`.
- Give each affected `benchmarks/verified.toml` entry the full status, drop its note, and say in its `proof` that rind returns exactly where `SampleNTT` finishes. Update the header comment that says every ML-KEM entry takes a `?`, `proofs/README.md`, and `ALGORITHMS.md`. Then run `admin/bench-report render`.
- [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) and [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) edit the same proofs. If either is still open when this starts, prove the rind-arithmetic samplers first. Whichever of them merges after this one restates its own theorems with this quest's lemma, so its entries take the ✓ too.

## Related

- [ML-DSA's proofs hold without loop bounds](/quest/m1/tls-pq-proofs/mldsa-loops.md) - reuses the loop lemma
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - one fewer hypothesis to witness
