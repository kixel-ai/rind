# [L] Prove x86_64 scalar Montgomery multiplication in Lean

## Goal

Port `bn_mul_mont_nohw` to Lean and prove its constant-time contract on the emitted bytes.

## Plan

- Open trusted-model decision for RindIsa layout. In `bn_mul_mont_nohw.linux.s`, `jmp .Lmont_1st_enter` at line 82 and `jmp .Lmont_inner_enter` at line 146 enter their loop bodies partway through. The current byte-checked do-while layout only supports entry at the first instruction. Either add a structured loop form with a checked interior entry label and a back edge to the loop head, or model labeled basic blocks with checked branch targets and prove the loops over that control flow. Prefer the structured form because it limits the trusted layout extension to the control flow these loops need. Both options must preserve the emitted bytes, including alignment, and byte-check the complete routine. This layout work and the full functional and constant-time proofs make the quest [L].
- Use the contract of `bn_mul4x_mont_correct`: for `2 ≤ k < 2^32` and `x < m`, prove `r < m` and `r * 2^(64*k) % m = x*y % m` under the existing Montgomery inverse and ABI hypotheses.
- Reuse `abiBinding` with frame length `8*k + 1088`. Accept the wrapper's `k >= 2` assertion and direct call in `admin/assembly-wrapper-bindings`, and add the wrapper to the `AssemblyExternal` check-quote in `admin/prove`.
- Share page-walk and frame-separation lemmas with the existing multiplication proofs where their arithmetic can be parameterized by the frame layout. Prove the first pass, outer multiplication and reduction passes, final subtraction and selection, and register restoration.
- Prove a new `ConstantTime` theorem with the five pointers, width and `rsp` public. The HOL theorem has no leakage contract and there is no dedicated harness to retire.
- Once the Lean binding checks, replace `nohw_spec` and `nohw_result` in `RsaMont.lean` with one spec lemma. Retire the HOL generator entry, snapshot, object entry, proof source, license entry and generator special cases together. Update benchmark proof attribution and regenerate the report. Preserve emitted bytes.

### Landed in Slice 1

- `MontFrame.lean` shares operand, frame and return-address separation lemmas parameterized by the reserved frame length. Both existing x86_64 Montgomery multiplication proofs use them.
- `MontNohwHead.lean` proves the scalar stack setup through the page walk, including the scratch bounds for the `8*k + 1088` frame and constant time for this prefix with width and `rsp` public. It reuses the 4x prologue and walk proof with the scalar displacement and loop alignment. Mulx4x still uses its own stack-walk proof because its compare and probe use different registers.

### Remaining

- Implement the chosen mid-loop entry representation and register the complete routine for byte checking.
- Prove the scratch spill, first pass, outer and inner Montgomery steps, final subtraction and selection, scratch overwrite and ABI restoration. Compose the full functional theorem and full constant-time theorem, and supply an entry-state witness for the binding.
- Add the wrapper binding and check-quote, simplify `RsaMont.lean`, then retire the HOL proof and its generation inputs together. The existing HOL axiom and benchmark attribution remain in use.

## Waiting

- Maintainer: Choose the RindIsa layout for mid-loop entry. The Plan recommends the structured loop form with a checked interior entry label.
