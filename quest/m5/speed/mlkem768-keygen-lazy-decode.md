# [M] ML-KEM-768 keygen closes the Apple silicon gap without regressing decaps

## Goal

`mlkem768-keygen` closes the remaining gap against `pyca/verified-garbage` on Apple silicon. The report tracks `mini`'s M5 Pro in `benchmarks/gaps.toml`. Measure the M4 separately on `kixtop`. The December 13 refresh confirmed the gap closed on `desktop` and `nixos`. Preserve `mlkem768-decaps`, `mlkem768-combined`, and TLS 1.3 `X25519MLKEM768` handshake performance.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ optimize rind's `kpke_keygen` and decode/transpose `A^T` lazily on decaps so neither keygen nor combined TLS handshakes regress (rejected: switching keygen to VG on non-AVX-512/M4 and accepting VG's slower decaps; keeping the current `gaps.toml` decision).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ keep `H(ek)` eager and optimize Keccak in keygen sampling. Reuse packed SHAKE128 states across the first three blocks and batch matrix and noise permutations where supported. Rejected deferring `H(ek)` into decapsulation. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7265149647)

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ land the AVX2 speedup on its own and keep this quest for the remaining gap. The AVX2 path samples the matrix row by row and keeps `H(ek)` eager and the decoded transposed matrix available for decapsulation. Keygen still takes 20% longer than verified-garbage on Arrow Lake and 13% longer on Zen 3. The Apple silicon gap remains open. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7267717305)

Decided 2026-12-06 (maintainer, `/quest-run`): ✅ land the verified x86 reduction by itself and keep this quest for the residual keygen work, keeping eager `H(ek)` and cached decapsulation state when profiling the next change (rejected: holding the reduction until the whole gap closes). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7462652034)

- The x86 `mlkem_reduce` loads its constants with VEX `vmovd`, carried with its HOL Light proof in rind's s2n-bignum fork ([#1436](https://github.com/kixel-ai/rind/pull/1436)). Offering it upstream belongs to [upstream reports](/quest/m5/upstream-reports.md). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7396755817)
- x86_64 without AVX-512 no longer trails: sampling `A` in place into the encapsulation key's heap-allocated decoded form, filling that form in place on parse, and a byte-wise CBD(η=2) brought Arrow Lake keygen to 1.02× verified-garbage and Zen 3 to 0.99× ([#1857](https://github.com/kixel-ai/rind/pull/1857)). The generic `kpke_keygen` that aarch64 runs got the same in-place sampling and CBD.
- Measured after #1857 (base `da9e1922`, head `31699549`, swole bench on each host, [results](https://github.com/kixel-ai/rind/pull/1857#issuecomment-7658284982)): `mini` (M5 Pro) keygen is 1.04× verified-garbage (7.193 against 6.927 µs), inside the 10% bound; `kixtop` (M4) keygen is 1.12× (6.136 against 5.470 µs), still over it. Decaps and combined improved 3-4% on both; the X25519MLKEM768 handshake held. Before #1857, scalar and two-way Keccak accounted for 1,251 of 2,303 samples on `kixtop` (M4).
- The off-report profile on `kixtop` (M4, macOS 26.6.2) used [`bd09cd7b`](https://github.com/kixel-ai/rind/commit/bd09cd7b48e31c0218aed603124e16557a2bc277) built on `mini` with a verified arm64 dSYM. `kpke_keygen` was inlined. Of 2,254 samples of `mlkem768_keygen::rind`, 1,234 (54.7%) landed in Keccak (660 two-way, 574 scalar). Other self counts included 202 in `getentropy`, 164 in `memmove`, 158 in rejection sampling, 127 in NTT and 34 in CBD.
- Matrix sampling accounted for 925 samples including 678 in Keccak. CBD accounted for 206 including 122 in Keccak.
- Keep `kpke_keygen`, `decaps_rind`, and `encaps_rind` names and Aeneas-translatable structure intact, keep `H(ek)` eager, and update any affected `Decoded` proofs in the same PR. Re-check `ctgrind` and `rind/tests/zeroing.rs`.
- Remove the `mlkem768-keygen` entry from `benchmarks/gaps.toml` in the report refresh that shows it closed (`admin/bench-report render` refuses an entry that covers no gap).

Decided 2026-12-13 (maintainer, `/quest-run`): ✅ use a single off-report M4 profile. The results support the [November 29 plan](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7265149647) to prioritize batching Keccak permutations and keeping SHAKE128 states packed across the first three blocks.
