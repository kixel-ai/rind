# [L] Prove x86_64 SHA-2 in Lean

## Goal

Port the SHA extensions' `sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml` and `sha256_finish_shaext.ml`, and both `sha{256,512}_block_data_order_avx2.ml` proofs to Lean.

## Plan

Check the tables, padding paths, relocations and block counts against the build. Reuse the shared round proof in the compression and finish routes, and prove the branch and address traces for each entry point.
