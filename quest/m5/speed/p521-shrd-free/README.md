# x86_64 P-521 replaces the remaining measured ADX SHRD folds

## Goal

Replace the 80 remaining measured ADX fold sites with one proved lowering on the existing x86_64 ADX path. Close the desktop Skymont gap while preserving caller performance on Lion Cove.

## Plan

Keep the existing multiplier proof and bytes, which use the scratch-register rule. Gate the remaining folds on the lowering decision and caller timings below.

On 2026-12-07 the maintainer rejected runtime dispatch on hybrid cores, waiting on [awslabs/s2n-bignum#527](https://github.com/awslabs/s2n-bignum/issues/527), and dropping the rewrite.

For each changed routine check pinned-source regeneration, both encodings, kernel replay, cosimulation, ctgrind, ct-binsec, ct-vartime, Wycheproof and P-521 differential tests. Keep the P-521 ABI, keygen, signature and public-key proofs green.

## Waiting

- Maintainer: Should the remaining ADX folds use the scratch-free rule? The [full-square spot check](/ALGORITHMS.md#ecc) measured it 9.6% slower than SHRD and 6.0% slower than the scratch form on Lion Cove. Caller impact is still unmeasured. The proposed Lion Cove gate is at most 1.02× the current ADX time for each affected caller benchmark, alongside closing the Skymont gap.
  - Scratch-free XOR/AND/XOR/ROL (Recommended) - Use exact RindIsa `Bisim` with distinct source and destination registers and dead flags, provided the caller benchmarks pass. This leaves both lowering rules in use because the multiplier keeps its scratch-register rule.
  - Scratch-register MOV/SHL/SHR/OR - Use this fallback if the caller benchmarks reject the scratch-free rule or the maintainer declines it. Prove it with an exit-clobber relation allowing the dead scratch register and flags to differ, and run the same caller benchmarks before shipping.
