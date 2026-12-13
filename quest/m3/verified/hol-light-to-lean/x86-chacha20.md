# [L] Prove x86_64 SSSE3 ChaCha20 in Lean

## Goal

Port [the four-way SSSE3 proof](https://github.com/kixel-ai/rind/pull/1048) in `x86_64/chacha20_ctr32_ssse3_4x.ml` to Lean, including the branch and address trace.

## Plan

Keep the `x86_64-unknown-linux-gnu` scope. Keep the shared ChaCha specification while armv7 still uses it.

The final partial-block loop (`.Lchacha_oop_tail4x`) is proven in `proofs/Rind/X86_64/ChaCha20Ssse3Tail.lean` (`tail_run`, `tail_constant_time`) from stated entry premises, with its 26 bytes checked by hand. What remains:

- Model the rest of the Linux routine (entry, four-way rounds, transpose, feed-forward, complete-block stores, output dispatch, keystream stack setup, return) and compose it with the tail, discharging the tail's premises (`rdx > 0`, the keystream at `rsp + r10`, `TailBounds`, and the public-index entry agreement) from the preceding code.
- Check the placement and values of ZERO and ROT16 as per-symbol relocations, including their alignment.
- Register the whole routine in `RindIsa/Proven.lean` (which then checks the tail's bytes too) and the axiom tooling, retire the HOL Light proof, and update `benchmarks/verified.toml` for `x86_64-unknown-linux-gnu`.
