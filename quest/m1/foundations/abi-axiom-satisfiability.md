# [S] Prove every *Linked ABI constructor satisfiable and fix copyrow bounds

## Goal

Close [kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) permanently across all ABI call axioms: tighten `CopyRowLinked`'s slice bounds in `proofs/Rind/X86_64/Abi.lean` (and audit sibling x86_64 and AArch64 `*Linked` relations that bound slices near `2^63`) so every admitted call fits in 64-bit memory with its frame, prove **both** an entry satisfiability witness (`∃ s, c.entry s`) and a readback/output satisfiability witness (`∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r`) for every constructor of every `*Linked` relation, and make `#check_spec_boundary` require both witnesses so no future ABI axiom can be vacuously true (via unsatisfiable `entry` or unsatisfiable `output`) and prove `False`.

Non-goals: migrating remaining VG/assembly families onto closed ABI rules (tracked in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ fix `#2552` and make entry (`∃ s, c.entry s`) and output (`∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r`) satisfiability witnesses mandatory in `#check_spec_boundary` for every `*Linked` constructor (rejected: fixing `copyrow` ad hoc without a structural guard).

- **Fix `CopyRowLinked` and audit sibling `*Linked` bounds:**
  - Bound `z` and `table` in `CopyRowLinked` (`proofs/Rind/X86_64/Abi.lean`) so `z`, `table`, and the 16-byte stack frame always fit disjointly in memory (e.g., `8 * z.length < 2^62` and `8 * table.length < 2^63`, carrying the bound to `copy_row_spec`'s callers).
  - Audit every other x86_64 and AArch64 `*Linked` constructor with slice bounds near `2^63` / `2^64` for the same overlap/overflow bug (the same class caught in [PR #2539](https://github.com/kixel-ai/rind/pull/2539)).
- **Enforce entry and output satisfiability in `#check_spec_boundary`:**
  - Require every `*Linked` inductive relation checked by `#check_spec_boundary` in `proofs/Rind/{X86_64,Aarch64}/AssemblyBoundary.lean` to supply kernel-checked witnesses proving that for every constructor instantiation of `c`:
    1. `∃ s, c.entry s` (entry state is satisfiable), and
    2. `∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r` (readback/output relation cannot vacuously satisfy `∀ r, c.output s u r → False` in `abi.Sound`).
  - Add negative fixtures confirming `#check_spec_boundary` rejects a `*Linked` relation missing either witness, one with an unsatisfiable `entry`, and one with an unsatisfiable `output`.
  - Run `admin/prove lean` (scoped + boundary checks) and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2552](https://github.com/kixel-ai/rind/issues/2552)

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - new `*Linked` families inherit the `#check_spec_boundary` satisfiability check
- [Add end-to-end ✓ red-team mutation tests and run axiom-consistency and Sail-Keccak spikes](/quest/m1/foundations/checkmark-red-team-and-spikes.md) - spikes bundling axioms into a single consistency structure
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - proves entry and output satisfiability once generically for every calling-convention descriptor
