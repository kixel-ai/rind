# [L] Prove x86_64 SSSE3 ChaCha20 in Lean

## Goal

Port [the four-way SSSE3 proof](https://github.com/kixel-ai/rind/pull/1048) in `x86_64/chacha20_ctr32_ssse3_4x.ml` to Lean, including the branch and address trace.

## Plan

Keep the `x86_64-unknown-linux-gnu` scope. Check the placement and values of ZERO and ROT16 as well as the function, including the final partial block. Keep the shared ChaCha specification while armv7 still uses it.
