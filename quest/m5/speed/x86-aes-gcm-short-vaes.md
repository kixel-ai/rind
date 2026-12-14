# [L] x86_64 fused VAES short-record AES-GCM up to 255 bytes

## Goal

Speed up 65–255 byte AES-GCM seals and opens on `VaesAvx2` and `Avx512`
without growing the GHASH key tables. Keep only measured wins. Drop Vale's
128-byte `AvxKernel` from `GhashTable::VaesAvx2` only if its replacement
wins across the full range Vale serves on all three AVX2 core types.
Otherwise keep Vale and record the measured losses in `ALGORITHMS.md`.

## Plan

[The SSE kernel](https://github.com/kixel-ai/rind/pull/1865) handles up to
64 message bytes and eight total GHASH blocks. The maintainer deferred wider
kernels on 2026-12-12. A 19-block SSE prototype lost to Vale at some lengths,
and sharing `by8`'s eight-lane tail cost up to 24% on P-core seals.

Decided 2026-12-13 (afk, /quest-afk): keep the full size range and measure
grouped reductions where one reduction would require more powers of H.
Expanding the tables would increase key setup work and change the proven
layout in `VaesKeyModel.lean`. Count separately padded AAD and ciphertext
blocks plus one length block. The sweep needs 6–19 blocks. Use one reduction
up to eight blocks on `VaesAvx2` or sixteen on `Avx512`, then measure groups
of at most eight or sixteen respectively.

Benchmark the proven BoringSSL update kernels first. Try earlier dispatch
to VAES-AVX2 for whole blocks with the existing partial tail, and to VAES-AVX512
through `use_avx512_kernel`. Compare with the masked tail results from
[the AVX-512 threshold work](https://github.com/kixel-ai/rind/pull/1951),
which owns that crossover. Only then prototype fused YMM VAES and VPCLMULQDQ
for the tag mask and message counters where there is room to improve.

Measure both directions for AES-128/192/256 at 16-byte boundaries and their
neighbors from 65 through 255 bytes with 0, 13 and 32 bytes of AAD. Compare
against base, aws-lc-rs and Vale where applicable. Cover desktop Zen 5 and
Granite Rapids for AVX-512, and Zen 3 and Arrow Lake P- and E-cores for AVX2.
[Mobile Zen 5 measurements](https://github.com/kixel-ai/rind/pull/1955)
stay separate.

Before removing Vale, also compare AES-128/256 opens at 0–64 bytes with the
same AAD sizes and at 0–255 bytes with larger AAD (>32 bytes, partial and
whole blocks). Vale runs before the short path for these opens. Keep it if
any of the three AVX2 core types loses or lacks measurements.

Exercise `VaesAvx2` explicitly even on AVX-512 hosts in `paths_match` and
`counter_wraps`, including non-96-bit IVs that wrap the low 32 bits through
`tagged_from`. Cover the new crossovers and reduction boundaries in both
directions. Keep `admin/ctgrind` for paths Valgrind can execute. Add 65–255
byte cases to `ct_sde_aes_gcm_vaes_avx2` and `trace_avx512` for `admin/ct-sde`
and run `admin/ct-vartime`. Prove changed dispatch and kernels in Lean,
including CPU-checked SIMD models for any new YMM intrinsics.

## Related

- [AVX-512 masked tail threshold](/quest/m5/speed/x86-aes-gcm-masked-tail.md) - supplies the masked baseline
- [Mobile Zen 5 measurements](/quest/m5/speed/zen5-mobile-512.md) - compares vector widths on both mobile core types
