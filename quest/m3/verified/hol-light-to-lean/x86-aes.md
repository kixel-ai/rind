# [L] Prove x86_64 AES-CBC and CTR in Lean

## Goal

Port `aes_hw_cbc_encrypt.ml` and `aes_hw_ctr32_encrypt_blocks.ml` with their shared `aes_hw_lib.ml` and `aes_hw_spec.ml` to Lean.

## Plan

Use one AES round specification for both directions of CBC and CTR. Keep the key schedules, IV and counter conventions, permitted aliasing, frame and leakage contract of each route.
