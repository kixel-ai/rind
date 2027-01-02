# December mldsa-native ML-DSA kernel comparison

## Result

The December kernels were measured against the ML-DSA routines in rind's
pinned s2n-bignum fork on both x86_64 and AArch64. The bare rejection
samplers are materially faster in this isolated test, while the transforms and
norm checks are close except for AArch64's running maximum in `poly_chknorm`.
These timings do not include Rind's API, cache, zeroisation and dispatch, so
they do not by themselves establish a gain for a published Rind row.

A later [end-to-end A/B](#end-to-end-ab-port-measurements) measured the AArch64
sampler of [awslabs/s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500),
which makes ML-DSA keygen 4–5% and load + verify 5–6% faster. Rind shipped that
port briefly, then reverted it from `thirdparty/s2n-bignum` to keep the sampler
and its proof unmodified upstream's until upstream merges #500. The other
routines need their own end-to-end A/B before a change ships.

## Candidate changes reviewed

The comparison covered the December mldsa-native history through `91d59356`,
including the following kernel changes.

| Commit | Routine | Change |
|---|---|---|
| [`a315a49b`](https://github.com/pq-code-package/mldsa-native/commit/a315a49bcb10ce118b9eeeac2a43cbca1c38a286) | AArch64 `poly_chknorm` | Keep a running maximum |
| [`e9e232d6`](https://github.com/pq-code-package/mldsa-native/commit/e9e232d6a6279f2ce167e9a29c8319bc55ab07d6) | AArch64 `rej_uniform` | Fast path without rejections |
| [`b7ddf08a`](https://github.com/pq-code-package/mldsa-native/commit/b7ddf08aee9dfd61d3a246435386e2044ca5fdb0) | x86_64 `rej_uniform` | Process 16 candidates per iteration |
| [`fa0b153b`](https://github.com/pq-code-package/mldsa-native/commit/fa0b153bbb8a7adfec4ffa8164ed019f9e8a5d70) | x86_64 `rej_uniform` | Fast path without rejections |
| [`06583155`](https://github.com/pq-code-package/mldsa-native/commit/065831556807684a3170d3ab6b5bcab226a913f9) | x86_64 AVX2 NTT | Barrett multiplication |

RustCrypto's NEON and AVX2 NTT designs at `40bcd241` and `2864a363` were
also checked as independent alternatives. Neither is a proven Rind backend.

Rind's fork was pinned at s2n-bignum `aa59eba4` when this comparison ran. The
s2n-bignum fork has since moved to
`8426974d`, and it has no changes to these ML-DSA files relative to the pin.
Open draft [s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500),
head `65711e59`, ports mldsa-native#1549, the AArch64 `rej_uniform` load and
mask-packing optimization, and carries its HOL Light proof. It does not carry
the no-rejection fast path from `e9e232d6`.

## Bare sampler measurements

The candidate's and s2n-bignum's bare `rej_uniform` symbols were called
directly with the same fixed 840-byte input buffer and lookup table. Each call
returned the same count and 256 coefficients before timing. The process medians
below are the median of five alternating candidate/s2n process pairs, with the
range of those five process medians. Values are nanoseconds per call.

| Host | mldsa-native | s2n-bignum | Candidate median range | s2n median range |
|---|---:|---:|---:|---:|
| x86_64 AVX2 | 22 | 55 | 21–35 | 46–70 |
| AArch64 Neoverse-V3 | 40 | 150 | 40–41 | 150–150 |

The x86_64 source was `6019e0d2` and the AArch64 source was the same. The
benchmark clock used `CLOCK_MONOTONIC_RAW` because neither VM exposed a PMU.
These calls isolate the sampler itself, unlike `poly_uniform`, which also runs
SHAKE. They establish a component win for the candidate, but they do not show
how the Rind API's complete key-generation, signing or verification rows move.

## Component measurements

The upstream mldsa-native component benchmark and the s2n-bignum benchmark ran
pinned to CPU 127. Each x86_64 result below is the median of five alternating
candidate/s2n process pairs. The mldsa-native VM has no PMU, so its temporary
benchmark clock used `CLOCK_MONOTONIC_RAW`. The s2n-bignum benchmark uses its
own process-CPU clock. These are component investigations, not an
instruction-identical or end-to-end comparison.

### x86_64 AVX2

The mldsa-native checkout was `6019e0d2`. The values are nanoseconds per call.

| Routine | mldsa-native | s2n-bignum | Interpretation |
|---|---:|---:|---|
| `mldsa_ntt` | 255 | 276.9 | Candidate lower in this harness |
| `mldsa_intt` | 240 | 251.2 | Candidate lower in this harness |
| `mldsa_chknorm` | 11 | 13.4 | Candidate lower in this harness |
| `mldsa_rej_uniform` | — | 56.5 | Candidate's `poly_uniform` also runs SHAKE, so it is not comparable |
| eta rejection | — | 59.7 / 69.7 | Candidate's `poly_uniform_eta_4x` batches four outputs, so it is not comparable |

The candidate component benchmark's medians for the non-comparable sampler
calls were 1,344 ns for `poly_uniform` and 948 ns for
`poly_uniform_eta_4x`. They include different work and are retained only to
make the boundary explicit.

### AArch64 Neoverse-V3

A five-pair alternating run on `azure-arm` used the same CPU pin and the same
component harnesses. The mldsa-native checkout was `6019e0d2` and the
s2n-bignum checkout was `8426974d`. Values are nanoseconds per call.

| Routine | mldsa-native | s2n-bignum | Interpretation |
|---|---:|---:|---|
| `mldsa_ntt` | 307 | 307.4 | No meaningful difference in this run |
| `mldsa_intt` | 342 | 342.9 | No meaningful difference in this run |
| `mldsa_chknorm` | 20 | 41.8 | Candidate lower in this component harness |
| `mldsa_rej_uniform` | — | 165.2 | Candidate's `poly_uniform` includes SHAKE and uses a different input |
| eta rejection | — | 146.8 / 159.0 | Candidate's `poly_uniform_eta_4x` batches four outputs |

The AArch64 result identifies both the bare sampler and `poly_chknorm` as
possible targets. It does not show how much either accounts for in a
key-generation, signing, or verification row. Only the sampler was later ported
for an end-to-end A/B run.

## Published-row context

The repository's published comparison is the apples-to-apples end-to-end
baseline. It was measured on 2026-12-14 at Rind commit
[`45c4a9a9`](https://github.com/kixel-ai/rind/commit/45c4a9a909a6b82645560c792855fdef0188948c).
The following values are microseconds per operation, copied from the
`azure-x64` and `azure-arm` tables in `docs/benchmarks.md`.

| Host | Set | Rind keygen | aws-lc-rs keygen | Rind sign | aws-lc-rs sign | Rind load + verify | aws-lc-rs load + verify | Rind cached verify | aws-lc-rs cached verify |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| azure-x64 | 44 | 17.03 | 28.80 | 48.05 | 88.63 | 16.68 | 27.50 | 7.98 | 27.33 |
| azure-x64 | 65 | 28.61 | 48.34 | 70.74 | 135.08 | 25.33 | 45.57 | 8.46 | 45.32 |
| azure-x64 | 87 | 42.75 | 76.58 | 71.42 | 173.50 | 39.47 | 72.14 | 11.16 | 71.67 |
| azure-arm | 44 | 22.12 | 23.84 | 51.77 | 78.14 | 19.86 | 23.48 | 7.62 | 23.15 |
| azure-arm | 65 | 37.29 | 40.38 | 81.33 | 118.84 | 32.47 | 38.10 | 9.95 | 38.18 |
| azure-arm | 87 | 58.71 | 65.93 | 91.11 | 151.62 | 51.89 | 62.95 | 13.74 | 62.72 |

Those rows include parsing, cache construction, API contracts, zeroisation,
and dispatch. An isolated kernel number cannot be substituted for them. The
candidate's stand-alone API benchmark was therefore retained as exploratory
data only, and its earlier unreserved VM snapshot was not used as a published
comparison because it did not reproduce the report's reserved-host values.

## End-to-end A/B port measurements

The #500 port was compared with unchanged parent `0076ac16` in five
alternating Swole runs on `azure-arm`'s Neoverse-V3. The run used Swole
`f71ab4f5`, CPUs 126 and 127 under the reservation helper, and measured the
Rind and `aws-lc-rs` rows together. The #500 revision is `3a063f28`, and the
second experiment, #500 plus the no-rejection path of mldsa-native `e9e232d6`,
used `3a063f28` as its base. The table reports the median change across the
five trials and the range of those five changes. Negative is faster. Every
trial's 95% interval on every keygen and load + verify row excludes zero, and
every interval on sign and cached verify includes zero, except one ML-DSA-44
cached-verify trial of #500 at +0.07% to +0.46%.

| ML-DSA row | #500 vs parent, median | trial range | #500 + e9e232d6 vs #500, median | trial range |
|---|---:|---:|---:|---:|
| 44 keygen | -4.05% | -4.23% to -3.84% | -2.41% | -2.59% to -2.33% |
| 44 load + verify | -4.51% | -4.62% to -4.21% | -2.70% | -2.76% to -2.60% |
| 44 sign | -0.08% | -1.72% to +0.97% | -1.23% | -1.81% to +0.14% |
| 44 cached verify | +0.12% | +0.03% to +0.22% | -0.04% | -0.13% to +0.14% |
| 65 keygen | -4.49% | -4.71% to -4.39% | -2.68% | -2.80% to -2.61% |
| 65 load + verify | -5.24% | -5.35% to -4.99% | -3.24% | -3.30% to -3.08% |
| 65 sign | -0.53% | -2.19% to +1.19% | -0.74% | -0.94% to +1.55% |
| 65 cached verify | -0.00% | -0.18% to +0.14% | +0.14% | +0.01% to +0.27% |
| 87 keygen | -5.23% | -5.33% to -5.20% | -3.24% | -3.41% to -3.07% |
| 87 load + verify | -6.11% | -6.30% to -6.07% | -3.79% | -3.87% to -3.72% |
| 87 sign | +0.48% | -1.49% to +2.09% | +0.14% | -1.48% to +1.76% |
| 87 cached verify | +0.01% | -0.05% to +0.07% | -0.04% | -0.07% to +0.11% |

The reservation reported 0.016–0.116 busy CPUs on the two reserved CPUs,
below the 0.2-CPU limit. The whole host had 67–111 other busy CPUs, so the
reserved-core load is the relevant noise measure. The paired `aws-lc-rs`
controls stayed flat, with median changes between -1.07% and +0.86% for #500
and between -0.24% and +0.06% for the e9e232d6 experiment.

The #500 result clears the adoption gate. It is a repeatable end-to-end gain
on keygen and load + verify for all three parameter sets, with no cached-verify
regression and signing changes inside noise. The port was still reverted: #500
is an unmerged draft, so carrying it put the sampler's theorem outside the
unmodified upstream foundation for a 4–6% gain on those two rows. Rind takes it
when upstream merges #500 and the fork's base moves past it.

The e9e232d6 fast path was measured only as an experiment. Its 2.41–3.79%
incremental gain on keygen and load + verify did not justify carrying its
additional HOL Light proof and fork surface, so it never shipped.

## Proof and integration boundary

mldsa-native documents HOL Light proofs for its AArch64 and x86_64 assembly
and CBMC checks for its C code. Its [`SOUNDNESS.md`](https://github.com/pq-code-package/mldsa-native/blob/main/SOUNDNESS.md)
also records that some top-level CBMC proofs are discharged only by Z3 and
tracks adding a second solver in issue [#1527](https://github.com/pq-code-package/mldsa-native/issues/1527).

The missing accepted-foundation entry is not itself a ban on importing a
faster routine. An import would need the routine's source and proof bytes,
Rind's constant-time and differential checks, and a Lean composition through
the public API. The component measurements above do not establish the
published-row gain needed to pay that integration cost. The AArch64 sampler's
end-to-end A/B did show a gain, but too small to carry an unmerged draft.
