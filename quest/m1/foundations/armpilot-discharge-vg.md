# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

**Conditional lifts in [PR 2170](https://github.com/kixel-ai/rind/pull/2170)**

- Refine 284 of 305 instruction forms, including LD1 single-lane, STR SIMD register-offset and SUBHN.
- Construct matching inputs with arbitrary unused tails and exact x30 agreement. Lift copy and the two-call VPAES block paths.
- Compose linked VG execution through nested frames, indirect dispatch, alignment and immutable tables. Apply the correctness and leakage results to all 26 VG registrations under explicit image placement assumptions.

**Remains**

- For each `F` in `ldVecs`, `stVecs` and `ldReps`, define `U u g := { g with unknowns := u }` once and prove `F (U u g) a t k = (F g a t k).map (U u)` by `induction k generalizing g a t`. Split only the first load or store, preserving failure, then apply the induction hypothesis to the updated state. Reuse `Taint.same_ldVecs`, `Taint.same_stVecs` and `Taint.same_ldReps` for preservation on success. Replace the VPAES-only `ordinary` list in `VpaesWords.lean` with shared instruction support and lift the remaining RindIsa contracts.
- Prove placement certificates for each emitted layout, including inverted loop tests and CBC return paths. Settle the veneer policy before generalizing from matching executions to arbitrary linked runs. The current witnesses assume target resolution and omit veneer PCs from the trace.
- Recheck the 21 remaining rows on integration of the [Montgomery refinement](https://github.com/kixel-ai/rind/pull/2137).
- Update the compiled foundation classifier only after discharging the end-to-end obligations. Keep the existing marks until then.

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
- [Classify proof marks from compiled Lean dependency manifests](/quest/m1/foundations/kernel-mark-classifier.md) - recognizes Sail-refined routines as resting on Arm ASL
