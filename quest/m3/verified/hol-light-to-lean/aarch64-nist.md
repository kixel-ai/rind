# [L] Prove AArch64 P-256 and P-384 mixed addition in Lean

## Goal

Port `aarch64/{p256,p384}_montjmixadd.ml` to Lean, including the same-x conclusions for the alternate routines and leakage contracts.

## Plan

Keep the core and subroutine frames distinct. Preserve the exceptional cases that let verification attempt addition before checking for equal points. Keep upstream s2n-bignum's ordinary addition theorems as imports.
