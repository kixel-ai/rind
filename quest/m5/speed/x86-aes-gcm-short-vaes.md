# [L] Measure short VAES-AVX2 AES-GCM seals and AES-192 opens on Zen 3

## Goal

Finish the 65–255 byte Zen 3 comparison for seals and AES-192 opens.
Keep only measured wins across Zen 3 and Arrow Lake P- and E-cores,
without growing GHASH tables. Keep Vale for AES-128/256 opens. Both
replacements lost on Arrow Lake.

## Plan

[The short-record sweep](/benchmarks/x86-aes-gcm-short.md) covers Arrow
Lake, desktop Zen 5 and Granite Rapids. Compare earlier whole-block
VAES-AVX2 updates with the existing partial tail and grouped YMM fusion
against base and aws-lc-rs on Zen 3. Measure AES-128/192/256 seals and
AES-192 opens at each 16-byte boundary and its neighbors from 65 through
255 bytes with 0, 13 and 32 bytes of AAD. Recheck any promising subrange
on both Arrow Lake core types before changing shared dispatch.

For any retained change, extend the differential, counter-wrap and
constant-time tests at its crossovers, run ctgrind, ct-sde and ct-vartime,
and prove the dispatch and kernels in Lean. Check new YMM models against
the CPU with the AVX-512 vector suite.

Decided 2026-12-16 (maintainer, `/quest-run`): ✅ use `nixos` (AMD Ryzen 9 5900XT, Zen 3, verified `vaes` and `vpclmulqdq`, no AVX-512) for the Zen 3 CPU benchmark sweep, copying prebuilt benchmark binaries from `desktop` rather than compiling on `nixos`.
