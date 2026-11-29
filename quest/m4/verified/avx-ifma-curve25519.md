# [L] X25519 and Ed25519 verification on AVX-IFMA without AVX-512 are proven

## Goal

On x86_64 CPUs that have IFMA only as AVX-IFMA (Arrow Lake and its kin), where X25519 and Ed25519 verification run pyca/verified-garbage's IFMA routines re-encoded for VEX by `admin/avx-ifma/convert.py`, those two operations earn the `benchmarks/verified.toml` ✓ again, so the `x25519-ecdh` ✓ lost on 5 host columns when the tier landed is restored.

## Plan

- Runs: `rind/src/low/x86_64/avx_ifma/`, generated from VG's vendored `vg_x25519_ifma`, `vg_x25519_exchange_ifma`, `vg_ed25519_verify_equation_ifma`, and `vg_ed25519_verify_avx2_ifma` by [the AVX-IFMA tier's](/quest/m2/speed/avx-ifma-curve25519.md) converter: 335 instructions of the ladder and 517 of the verification equation re-encoded from EVEX to VEX, the ladder's three ymm16 accumulators renamed to ymm18 onto registers dead across their range, and one spilled around the range where none is (28 spills into a 96-byte frame, which carries no wipe: AGENTS.md wipes no stack temporary the rewrite adds). Nothing proves the output equal to the input today.
- Route (maintainer, 2026-11-29, /quest-run, which chose to plan this proof when it took the tier unproven): prove in Lean, on VG's instruction models as [the proof epic](/quest/m4/verified/README.md) says, that each generated routine computes what VG's EVEX routine computes, whose Lean theorems rind imports, so the ✓ rests on VG's functional theorem plus a re-encoding equivalence. Prove the leakage contract too. If VG's x86 model lacks a VEX encoding the output uses, add it to rind's extension of the model, cosimulated against the CPU, as the epic's rules describe.
- If VG ships proven VEX variants of these routines, rind takes them in place of the converter's output, but this quest stays open until rind imports their theorems and composes them through the VEX wrapper and dispatch path, since the Ed25519 API theorem assumes `Path::Ifma`.

## Required

- [X25519 and Ed25519 verification run on AVX-IFMA without AVX-512](/quest/m2/speed/avx-ifma-curve25519.md) - the tier and the converter output this proves

## Related

- [Every rind path is proven, with the smallest trust base](/quest/m4/verified/README.md) - the proof routes and rules this follows
