# [L] Prove x86_64 AES-CBC and CTR in Lean

## Goal

Port `aes_hw_cbc_encrypt.ml` and `aes_hw_ctr32_encrypt_blocks.ml` with their shared `aes_hw_lib.ml` and `aes_hw_spec.ml` to Lean.

## Plan

Use one AES round specification for both directions of CBC and CTR. Keep the key schedules, IV and counter conventions, permitted aliasing, frame and leakage contract of each route. Ground the instructions against `AeneasVerif/kraken`'s audited x86_64 ISA so the port stays on an audited foundation, bind wrappers via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses rather than bespoke `*Binding.lean` files, and keep empirical CT harnesses running while `X86_OBSERVER` remains unaudited.

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - keeps x86_64 proofs on an audited ISA foundation instead of moving onto ungrounded VG models
