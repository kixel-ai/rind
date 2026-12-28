# [L] Refresh s2n-bignum for the December P-384 changes

## Goal

Bring the vendored fork forward from aa59eba4 through 8426974d with P-384 and AVX2 Keccak assembly, wrappers and proofs in sync.

## Plan

- Reconcile every exception in thirdparty/s2n-bignum/RIND.md against upstream. Review the new P-384 products and point routines in 662afc22 and the Keccak x4 vzeroupper in 2f812f52 against rind's existing return sequences. Preserve local proof changes and avoid duplicate instructions.
- Regenerate through admin/parse-asm, compare affected routines and proof statements, check bytes and HOL Light, and run changed Lean proofs on Azure. Check differential tests and benchmark affected P-384 and SHA-3 rows against aws-lc-rs before taking the new base.
