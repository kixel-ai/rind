# [M] Prove every *Linked ABI constructor satisfiable

## Goal

Close [kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) permanently across all ABI call axioms: make `#check_spec_boundary` require **both** an entry witness (`∃ s, c.entry s`) and a readback witness (`∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r`) for every constructor of every `*Linked` relation, so no future ABI axiom can be vacuously true and prove `False`, and tighten any sibling bound that turns out to admit an impossible call. #2552 closes once no family is exempt.

Non-goals: migrating remaining VG/assembly families onto closed ABI rules (tracked in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)) or onto `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ fix `#2552` and make entry and output satisfiability witnesses mandatory in `#check_spec_boundary` for every `*Linked` constructor (rejected: fixing `copyrow` ad hoc without a structural guard).

[PR #2562](https://github.com/kixel-ai/rind/pull/2562) fixed `CopyRowLinked`'s bounds. The guard is what remains.

- **Witnesses come from `CallDesc` where they can.** The relations have 114 constructors, so hand-written witnesses would take about 228 proofs, each building a concrete memory. A family described by a `CallDesc` needs one line for all its constructors, `rintro ⟨⟩ <;> exact possible _`, or `sail_possible _` for one on Arm's Sail model, which also gives the loaded machine. The `*_possible` theorems in both `AssemblyBoundary.lean` files already cover 30 constructors. AArch64's `AesGcmLinked` and `VpaesLinked` (7 constructors) have theirs by hand, in the 206 lines of `AesGcm8x192Witness.lean` and the 312 of `VpaesWitness.lean`.
- **Do not write the other 77 by hand.** 53 belong to families that [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) moves, and 24 to the VG families in `Generated/VgLinked.lean` that [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) moves. Land the guard with a list of the exempt families that can only shrink, and delete a family's entry in the PR that moves it. A family that never moves needs its witnesses written out, at roughly 50 to 200 lines for each constructor.
- **Audit sibling bounds first, on paper.** Check every constructor with a slice bound near `2^63` or `2^64` for the overlap in #2552 (the same class caught in [PR #2539](https://github.com/kixel-ai/rind/pull/2539)), and fix any that admits an impossible call without waiting for its family to move.
- **Enforce both in `#check_spec_boundary`** for every relation checked in `proofs/Rind/{X86_64,Aarch64}/AssemblyBoundary.lean`. Add negative fixtures confirming that it rejects a relation missing either witness, one with an unsatisfiable `entry`, and one with an unsatisfiable `output`. On AArch64 also require that a loaded machine represents the entry state, because `SailRun` and `CallsRun` hold vacuously otherwise.
- Run `admin/prove lean --changed` and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2552](https://github.com/kixel-ai/rind/issues/2552)

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - new `*Linked` families inherit the `#check_spec_boundary` satisfiability check
- [Add end-to-end ✓ red-team mutation tests and run axiom-consistency and Sail-Keccak spikes](/quest/m1/foundations/checkmark-red-team-and-spikes.md) - spikes bundling axioms into a single consistency structure
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - proves entry and output satisfiability once for every described call, which supplies most of the witnesses
