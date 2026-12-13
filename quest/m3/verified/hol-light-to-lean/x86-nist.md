# [L] Prove x86_64 P-256 and P-384 mixed addition in Lean

## Goal

Port `x86_64/{p256,p384}_montjmixadd{,_alt}.ml` to Lean with the same-x guarantees and leakage contracts for each form.

## Plan

Preserve the distinction between the core and the calling convention, the aliasing conditions and the flags each form uses. Only rind's additional theorems move. Upstream s2n-bignum's contracts stay imported.
