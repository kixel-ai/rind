# [XL] SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend

## Goal

SHA-1, and HMAC, HKDF, and PBKDF2 over it, earn the ✓ on every x86_64 and aarch64 tier and on the portable backend, for the legacy APIs that still take it (RSA verification, OAEP, and HMAC).

## Plan

Runs, block function by tier, under padding and HMAC glue that `proofs/` already proves:

- x86_64 with SHA-NI, and with AVX2 without it: replaced with `aws-lc` assembly (`sha1_block_data_order_shaext`, `sha1_block_data_order_avx2`) in [parallel-hash-and-mlkem](/quest/m1/foundations/simd-to-asm/parallel-hash-and-mlkem.md) (maintainer, 2026-12-18: ✅ move `low/{x86_64,aarch64}` SIMD intrinsics to assembly rather than adding SHA-1 models to `Simd.lean`/`Neon.lean`). Route: Lean assembly proofs on the Kraken-grounded x86_64 ISA model against `Rind/HashSpec.lean`'s FIPS 180-4 SHA-1 spec.
- x86_64 without AVX2: aws-lc's `sha1_block_data_order_avx` on Intel, `_ssse3` elsewhere, and `_nohw` without SSSE3. Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proofs on the Kraken-grounded x86_64 ISA model against `Rind/HashSpec.lean`'s FIPS 180-4 SHA-1 spec.
- aarch64 with the crypto extension: replaced with `aws-lc` assembly (`sha1_block_data_order_hw`) in [parallel-hash-and-mlkem](/quest/m1/foundations/simd-to-asm/parallel-hash-and-mlkem.md). Route: Lean assembly proof on the `ArmPilot`/Sail-grounded aarch64 ISA model against `Rind/HashSpec.lean`.
- aarch64 without it: aws-lc's `sha1_block_data_order_nohw`. Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proof on the `ArmPilot`/Sail-grounded aarch64 ISA model against `Rind/HashSpec.lean`.
- The portable backend: rind's Rust, `low/generic/sha1.rs`, which armv7 stopped running in [kixel-ai/rind#620](https://github.com/kixel-ai/rind/pull/620). Route: Aeneas, in the portable translation `admin/prove` already runs, against `Rind/HashSpec.lean`'s SHA-1, where `Rind/Portable/ShaBlocks.lean`'s `Sha1Blocks` stands for it today.

Each enters as the `ShaBlocks` hypothesis's SHA-1 half does today, which this retires.
- Upstream: offering this work to awslabs/s2n-bignum belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
