# [L] No ML-KEM proof of rind's own samplers assumes SampleNTT finishes

## Goal

Every ML-KEM theorem in `proofs/` over rind's own arithmetic holds without the `Halts` hypothesis (`proofs/Rind/MlKemSample.lean`). Each states rind's result for every input:

- it refuses an input FIPS 203's checks refuse, such as an encapsulation key failing the modulus check or a decapsulation key failing its hash check, before sampling, as FIPS 203 does;
- otherwise it returns FIPS 203's result exactly when FIPS 203's `SampleNTT` loop finishes on each matrix input;
- it never fails or panics, and where `SampleNTT` does not finish, it runs forever.

Every ML-KEM entry in `benchmarks/verified.toml` whose only shortfall is that assumption then earns the strict ✓, including the `!avx2` ML-KEM-512 and ML-KEM-1024 entry and ML-KEM-768's `!avx2` key generation and decapsulation entry. [The glue quest](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md) covers the verified-garbage glue [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) added (including ML-KEM-768's `!avx2` encapsulation entry).

Non-goals: changing any Rust beyond running those two checks before sampling, bounding the loop, or proving that `SampleNTT` finishes on every input, which would take all 2^272 inputs or a property of SHAKE128 that no one has proven.

## Plan

Route (maintainer, 2026-12-07, `/quest-plan`): ✅ prove that rind computes the same partial function as FIPS 203. FIPS 203's own while loop has no bound (its Appendix B), so where it never finishes there is no specified result, and rind's loop never finishes either. That makes the theorem hypothesis-free and earns the ✓. Rejected: capping the loop at the bound Appendix B allows and failing past it, which would make infallible calls like `decapsulate` fail, changes behavior and possibly the public API, and differs from aws-lc-rs.

- Run FIPS 203's input checks before sampling. Today rind samples first: an encapsulation key's `Decoded::new` samples the matrix before the modulus check (`rind/src/mid/mlkem.rs`, `parse_mitigated`), and `from_bytes_mitigated` decodes and samples a decapsulation key before checking its stored `H(ek)`. On a malformed key whose matrix never finishes sampling, rind would run forever where FIPS 203 refuses. Neither check reads the matrix: the modulus check needs only the decoded `t̂`, and the hash check only the key's bytes. So decode `t̂` and check first, then sample. Keep both checks constant time where they touch secret bytes (`admin/ctgrind`), and confirm with `swole bench` that parsing is no slower.
- Today each sampler theorem proves `Halts M → rind returns SampleNTT's result`. Add the partial-correctness half as a `⦃ ⦄div` triple: every iteration of rind's sampler neither fails nor panics, and if it returns, `Halts` holds of each input it read. Each sampler keeps a count of accepted candidates that its existing proof already ties to `acc M (3 * t)` after `t` blocks, so a return after `t` blocks gives `Halts`'s witness. Use `loop_dspec` (`Rind/X86_64/MlDsaBall.lean`; `Rind/X86_64/VrfP256.lean` holds a copy). Move it to `Rind/Core.lean` and delete both copies rather than proving it a third time.
- Cover every sampler on `main` that rind's own arithmetic runs:
  - the four-way sampler and its tail, `sample_ntt_spec` and `tail_case` (`Rind/X86_64/MlKemSample.lean`, `Rind/X86_64/MlKemTail.lean`, which `admin/prove` also writes for aarch64);
  - the AVX-512 eight-way sampler (`Rind/X86_64/MlKemSample8x.lean`);
  - ML-KEM-768's AVX2 key generation rows (`Rind/X86_64/MlKemKeygenRow.lean`).
- Carry the new form up through the theorems under the API (`MlKemKeygen.lean`, `MlKemKem.lean`, `MlKemDecapKey.lean`) to `Rind/X86_64/MlKemApi.lean`'s key generation, parsing, encapsulation, and decapsulation theorems, and to `XWing.lean`, which inherits them. Re-pin each in both targets' `Axioms.lean`.
- Give each affected `benchmarks/verified.toml` entry the full status, drop its note, and say in its `proof` that rind returns exactly where `SampleNTT` finishes. Update the header comment that says every ML-KEM entry takes a `?`, plus `proofs/README.md` and `ALGORITHMS.md`. Then run `admin/bench-report render`.
- Leave the verified-garbage fallback branches to [the glue quest](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md). [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575)'s portable rejection sampler proves only the finite 504-byte step (no `Halts`) and `MlKemLayout.poly_rej_spec` already unifies AVX2 and `!avx2` under `Simd` feeding the shared `tail_case`, so restating `sample_from`/`tail_case` covers `!avx2` automatically; update the `!avx2` ML-KEM-512 and ML-KEM-1024 entry and ML-KEM-768's `!avx2` key generation and decapsulation entry in `benchmarks/verified.toml` alongside the AVX2 and aarch64 entries (decided 2026-12-09, folding deleted `quest/m4/verified/mlkem-portable-halts.md`).

## Related

- [ML-DSA's proofs hold without loop bounds](/quest/m1/tls-pq-proofs/mldsa-loops.md) - the same route for FIPS 204
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - one fewer hypothesis to witness
