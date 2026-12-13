# [L] x86_64 fused VAES short-record AES-GCM up to 255 bytes

## Goal

Extend the single-reduction short AES-GCM path on x86_64 beyond the SSE
kernel's 64-byte limit for messages of 65–255 bytes on `VaesAvx2` and
`Avx512`, using VAES and VPCLMULQDQ. Where it wins, drop Vale's 128-byte
`AvxKernel` from `GhashTable::VaesAvx2`. Otherwise, record the measured loss
in `ALGORITHMS.md`. Keep the Lean, ctgrind and SDE coverage the SSE kernel has.

## Plan

[kixel-ai/rind#1865](https://github.com/kixel-ai/rind/pull/1865) landed the
four-counter SSE kernel for messages of at most 64 bytes, with at most eight
GHASH blocks in total. The maintainer deferred wider kernels on 2026-12-12.
An SSE prototype covering 19 blocks lost to Vale at some lengths. Sharing
`by8`'s eight-lane tail cost up to 24% on P-core seals. No VAES variant was
written or measured: messages of 65–255 bytes still run `by8`'s serial tail
with three reductions, or Vale on `VaesAvx2` opens.

Write YMM VAES and VPCLMULQDQ for `[y0, ctr+1, ...]` with aggregated GHASH.
On `Avx512`, also measure a masked ZMM variant. Measure seals and opens at
block boundaries ±1 from 65 to 255 bytes, with 0, 13 and 32 bytes of AAD, for
AES-128/192/256, against the base and Vale. Run the measurements on Zen 5
(`fedora`), Zen 3 (`nixos`) and Arrow Lake P- and E-cores (`desktop`). Keep
Vale unless the new kernel beats it on all three AVX2 core types. Keep only
measured wins.

## Related

- [AVX-512 masked tail threshold](/quest/m5/speed/x86-aes-gcm-masked-tail.md) - the same range on AVX-512 through the existing masked tail; measure the two against each other
- [Mobile Zen 5 measures its 512-bit kernels and both core types](/quest/m5/speed/zen5-mobile-512.md) - 512-bit vs 256-bit short-record dispatch on Zen 5
