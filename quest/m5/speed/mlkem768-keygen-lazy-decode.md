# [M] Confirm ML-KEM-768 keygen in the next benchmark report

## Goal

Retire the `mlkem768-keygen` gap on `mini` in the report refresh that shows rind within 10% of verified-garbage. Remove its entry from `benchmarks/gaps.toml` and this quest together. The published report still needs the entry.

## Plan

[Five paired Swole trials](https://github.com/kixel-ai/rind/pull/1968) against [main](https://github.com/kixel-ai/rind/commit/2882cc849af2d6169f96f9d28a7431e5c5a9999f) put Apple SHA3 keygen within the report threshold. Median times were 5.706 µs against verified-garbage's 5.603 µs on M5 Pro and 5.545 µs against 5.366 µs on M4. Median paired keygen time fell 7.49% and 7.55% respectively. Combined improved about 3% on both. Decapsulation and full and resumed X25519MLKEM768 handshakes showed no repeatable regression.

Keep the eager `H(ek)` and cached transposed matrix. Apple SHA3 runs the same row schedule as other SHA3-capable AArch64 CPUs, with two pairs of Keccak states per batch. The December 13 refresh already closed the gap on `desktop` and `nixos`.

## Waiting

- Benchmark report: Check the next published measurements on `mini` when refreshing the report. `admin/bench-report render` rejects an entry that covers no gap.
