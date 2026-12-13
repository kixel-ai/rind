# [M] Measure SHRD on the P-521 fallback and inversion paths

## Goal

Find whether the six x86_64 P-521 `_alt` routines and `bignum_inv_p521` benefit from the proved SHRD lowering. Ship the rewrites on paths with a repeatable caller-level gain.

## Required

- [Scratch-free square fold proof](/quest/m5/speed/p521-shrd-free/square.md)

## Plan

- Run P-521 ECDH and ECDSA with ADX denied and compare baseline and rewritten `bignum_mul_p521_alt`, `bignum_sqr_p521_alt`, `p521_jadd_alt`, `p521_jdouble_alt`, `p521_jmixadd_alt`, and `p521_jscalarmul_alt` (88 fold sites). Include the existing fallback CPU tier.
- Profile the 18 shift-by-59 divstep updates in `bignum_inv_p521` in the signing and verification paths before timing a candidate lowering. Its loop and live operands require a separate liveness check.
- Record the caller measurements and keep only rewrites with a reproducible gain. Reuse the exact block equivalence where the shift count and flags permit it, prove the required instruction and control-flow cases, and check bytes, contracts, traces and P-521 differential tests for each retained path.

## Related

- [Measured ADX rewrite and scope split](https://github.com/kixel-ai/rind/pull/1929)
