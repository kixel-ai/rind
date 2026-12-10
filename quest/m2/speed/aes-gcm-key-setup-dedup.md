# [M] Deduplicate AES-GCM GhashTable and speed up key setup

## Goal

Close the 1.12-1.28x `aes*-gcm/*/key` setup gap by removing redundant H-power tables from x86_64 `GhashTable::{VaesAvx2,Avx512}` (reading directly from `VaesKernel::htable`) and vectorizing aarch64 `PmullTable::new` in Rust/NEON intrinsics without regressing seal/open throughput.

Non-goals: changing key material zeroing guarantees or public key types.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Close the `aes*-gcm/*/key` setup gap on x86_64 and aarch64 (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `BENCHMARKS.md` (rejected: land speed first and defer Lean proofs to m4).
- ✅ Optimize aarch64 `PmullTable::new` in Rust/NEON intrinsics (rejected: import BoringSSL/aws-lc `gcm_init_v8` assembly, which would add a new assembly proof obligation).

Why:
- In `BENCHMARKS.md`'s CPU tiers table, `aes128-gcm/*/key` and `aes256-gcm/*/key` take 1.12-1.28x the fastest library (`aws-lc-rs`/`ring`) on x86_64 and aarch64.
- On x86_64 (`rind/src/low/x86_64/ghash.rs`), `GhashTable::VaesAvx2` stores three copies of the hash key powers (`ClmulTable` 256 B + `VaesKernel` 256 B + `AvxKernel` 128 B = 640 B), and `GhashTable::Avx512` stores two copies (`ClmulTable` 256 B + `VaesKernel` 256 B). `GhashTable::new` computes `VaesKernel::htable` and then copies, reverses, and recomputes Karatsuba halves into `ClmulTable`, inflating `aead::Key` to nearly 1 KB to initialize, move, and zeroise on drop.
- On aarch64 (`rind/src/low/aarch64/ghash.rs`), `PmullTable::new` already computes `H^2..H^8` in a depth-3 tree, but runs seven separate fully-reduced `_mul()` calls and converts `H` from `uint8x16_t` through `[u8; 16]` and `u128::from_be_bytes` before `gf128_big_endian` performs its multiply-by-`x` reduction.

Implementation:
- x86_64: remove the redundant `ClmulTable` field from `GhashTable::VaesAvx2` and `GhashTable::Avx512` by reading `H^1..H^8` (and AVX2's Karatsuba middle terms) directly from `VaesKernel::htable` in the CLMUL/tail/lengths helpers. Confirm zero regression on short packets (`32B`, `quic-32B`, `quic-64B`, `quic-128B`) and bulk sizes.
- aarch64: pass `H` as a NEON vector directly into `PmullTable::new` (skipping the `[u8; 16]` / `u128` round-trip while keeping `gf128_big_endian`'s multiply-by-`x` reduction) and optimize the seven separately-reduced `_mul` calls in the depth-3 power tree using interleaved/batched PMULL operations in Rust/NEON intrinsics.
- Update the Lean key-setup and GHASH proofs (`proofs/Rind/X86_64/GcmKey.lean`, `AesGcmVaes.lean`, `AesGcmAead.lean`, and `proofs/Rind/Aarch64/GhashPmull.lean`) in the same PR, and verify `rind/tests/zeroing.rs`, `admin/ctgrind`, `admin/ct-sde`, and paired `swole bench` runs for `aes{128,256}-gcm/*/key` plus seal/open rows.

## Related

- [x86_64 fused single-reduction short-message AES-GCM](/quest/m2/speed/x86-aes-gcm-short-fused.md) - may also drop `AvxKernel` from `GhashTable::VaesAvx2`
- [Lift and prove drop-time zeroization for every secret key type](/quest/m4/verified/elf-lifting/drop-zeroing-all.md) - lifts `aead::Key` drop glue over `GhashTable`
