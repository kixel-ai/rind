# x86_64 P-521 replaces the remaining measured ADX SHRD folds

## Goal

Replace the 80 remaining measured ADX fold sites with one proved lowering on the existing x86_64 ADX path. Close the desktop Skymont gap while preserving caller performance on Lion Cove.

## Plan

Use the scratch-free XOR/AND/XOR/ROL lowering with exact RindIsa `Bisim` and a dead-flags side condition. The eight-way probe and square timings are in [ALGORITHMS.md](/ALGORITHMS.md#ecc). Gate the rollout on caller timings because the isolated square costs more on Lion Cove. Keep the existing multiplier proof and bytes.

For each changed routine check pinned-source regeneration, both encodings, kernel replay, cosimulation, ctgrind, ct-binsec, ct-vartime, Wycheproof and P-521 differential tests. Keep the P-521 ABI, keygen, signature and public-key proofs green.
