# [L] Prove x86_64 P-256 mixed addition in Lean

## Goal

Port `ecp_nistz256_point_add_affine` and `ecp_nistz256_point_add_affinex` to Lean after the [scalar Montgomery port](/quest/m3/verified/hol-light-to-lean/x86-bignum.md). Prove functional correctness and constant time for both emitted routines.

## Plan

- Extend RindIsa layout, function and `Proven` representations, `rind-asm` and the byte checker to model local subroutines in a naked function, with resolved rel32 calls, alignment padding and a return for each helper. Preserve aws-lc's bytes and the Apple section layout. Prove the four local helpers per variant, then compose them with the routine bodies.
- Derive a curve-generic mixed Jacobian-addition lemma from Mathlib's group law for `nist.add p` on unequal points, including inverse points whose sum has Jacobian `z = 0`. Use it for both routines. Keep the current postcondition covering affine infinity, Jacobian infinity and unequal points.
- Split the Rust dispatch into per-routine `*_call` wrappers, carrying `HaveBmi2Adx` on the accelerated path. Bind the 16-byte stack and `POLY` alignment as entry assumptions and register the 200-byte `POLY` static in `Proven.statics`. Make both pointers, `rsp` and the `POLY` address public in the new constant-time theorems.
