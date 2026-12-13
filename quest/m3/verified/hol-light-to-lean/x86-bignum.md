# [M] Prove x86_64 scalar Montgomery multiplication in Lean

## Goal

Port `bn_mul_mont_nohw` to Lean and prove its constant-time contract on the emitted bytes.

## Plan

- Use the contract of `bn_mul4x_mont_correct`: for `2 ≤ k < 2^32` and `x < m`, prove `r < m` and `r * 2^(64*k) % m = x*y % m` under the existing Montgomery inverse and ABI hypotheses.
- Reuse `abiBinding` with frame length `8*k + 1088`. Accept the wrapper's `k >= 2` assertion and direct call in `admin/assembly-wrapper-bindings`, and add the wrapper to the `AssemblyExternal` check-quote in `admin/prove`.
- Share page-walk and frame-separation lemmas with the existing multiplication proofs where their arithmetic can be parameterized by the frame layout. Prove the first pass, outer multiplication and reduction passes, final subtraction and selection, and register restoration.
- Prove a new `ConstantTime` theorem with the five pointers, width and `rsp` public. The HOL theorem has no leakage contract and there is no dedicated harness to retire.
- Once the Lean binding checks, replace `nohw_spec` and `nohw_result` in `RsaMont.lean` with one spec lemma. Retire the HOL generator entry, snapshot, object entry, proof source, license entry and generator special cases together. Update benchmark proof attribution and regenerate the report. Preserve emitted bytes.
