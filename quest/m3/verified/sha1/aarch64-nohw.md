# [L] SHA-1 is proven on aarch64 without the crypto extension

## Goal

aws-lc's `sha1_block_data_order_nohw` on aarch64 is proven against FIPS 180-4, retiring the aarch64 `ShaBlocks` SHA-1 case for CPUs without the crypto extension. This quest is its sole owner; [aarch64-no-crypto](/quest/m3/verified/aarch64-no-crypto.md) excludes it.

## Plan

- Route (aligned to the 2026-11-18 Lean ruling): a Lean assembly proof on pyca/verified-garbage's vendored aarch64 model against `Rind/HashSpec.lean`'s FIPS 180-4 SHA-1, with its leakage contract stated.

## Required

- [SHA-1 on x86_64 with AVX2](/quest/m3/verified/sha1/x86-avx2.md) - lands first, per the decided order
