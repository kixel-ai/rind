# [L] Prove x86_64 P-256 and P-384 mixed addition in Lean

## Goal

Port `x86_64/{p256,p384}_montjmixadd{,_alt}.ml` to Lean with the same-x guarantees and leakage contracts for each form.

## Plan

AFK (unsure), 2026-12-13. Prove the emitted inline blocks and reason separately about the calling convention. The Rust wrappers supply the return. The alternative is to reproduce HOL Light's synthetic subroutine layers. Keep all of the original aliasing, flags, core and ABI frame guarantees, including output overlap with either input.

1. Register the four blocks, check their bytes, model and cosimulate unsigned memory multiply, and track ADCX and ADOX separately. For P-384, prove that the six temporary slots leave both spilled pointers intact through the last reload.
2. Prove safety and frames for all 18 field operations per block. Connect the four operations feeding Z (square, scale, subtract, multiply) to their Montgomery arithmetic, then prove the zero test and final selection. Compose the core and save/restore frames.
3. Check the inline operands and generate Lean bindings with entry witnesses for the four same-x proofs. Keep upstream s2n-bignum's contracts imported.
4. Only after checking the replacements, retire rind's four HOL Light bindings, objects, statements and proofs. Update attribution and verification reports. BINSEC has no dedicated mixed-addition harness to retire.
