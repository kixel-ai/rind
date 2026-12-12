# [L] x86_64 fused single-reduction short-message AES-GCM

## Goal

Replace serial single-block encryption and three separate GHASH reductions on short x86_64 AES-GCM messages (under 256 B) with a fused single-reduction path (parallel SSE AES-NI and PCLMULQDQ), dropping Vale from `VaesAvx2` if the fused path beats it on Zen 3 and Arrow Lake, while keeping proofs and constant-time checks intact.

Non-goals: changing bulk (>= 256 B) kernels or public APIs.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Fused single-reduction short-message AES-GCM under 256 B on x86_64 (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `BENCHMARKS.md` (rejected: land speed first and defer Lean proofs to m4).

Decided 2026-12-12 (maintainer, /quest-run): start with one SSE-encoded
kernel over the existing `Clmul` view, shared by all IV and tag lengths via
`tagged_from`. Encrypt Y0 and counters together. Aggregate AAD, ciphertext and
lengths with the existing `mul!`, `reduce!` and `add_tail`, reducing once per
eight blocks. Bound entry by the total padded block count including lengths.
Prefer sharing the tail of `by8` if measurements support that too.

- First replace only short uses of `by8` on Clmul, Avx seals below 129 B,
  VaesAvx2 seals below 256 B and Avx512 below 256 B, including AES-192
  where Vale has no kernel. Keep bulk and Vale thresholds fixed.
- Before proofs, compare pinned, interleaved base, candidate and aws-lc-rs
  on Zen 5 (fedora), Zen 3 (nixos) and Arrow Lake P- and E-cores (desktop).
  Sweep 1 through 255 B at block boundaries and adjacent lengths, with
  0, 5, 13 and 16+ B AAD, both directions and all three key sizes. Require
  at least 5% at QUIC sizes and no slower length per tier and direction.
  Narrow dispatch or record the refusal in ALGORITHMS.md.
- Time AES-128 and AES-256 key setup. Remove the second 128-byte
  `AvxKernel` and its VaesAvx2 theorems only if the candidate beats Vale
  on short opens on Zen 3 and both Arrow Lake core types.
- Leave Avx Vale thresholds alone until measured on pre-VAES silicon.
  Only a measured VAES gap warrants a follow-up for YMM or for lowering
  the gate on the existing AVX-512 masked `_cipher_avx512` and `_mul_tail`.
- Keep Lean green in this PR. Update the x86_64 GCM models and proofs,
  `paths_match`, `counter_wraps`, ctgrind and SDE coverage and ALGORITHMS.md.

The 1.00-1.02x QUIC open rows on the VAES AVX2 runner measure Vale.
On paths through `by8`, the opportunity is to replace three separate GHASH
reductions for AAD, ciphertext and lengths with one, and to parallelize
the serial AES tail.

## Related

- [Mobile Zen 5 measures its 512-bit kernels and both core types](/quest/m5/speed/zen5-mobile-512.md) - measures Zen 5 short-record 512-bit vs 256-bit dispatch
- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md) - eliminates invariant per-call enum dispatch above the short path
