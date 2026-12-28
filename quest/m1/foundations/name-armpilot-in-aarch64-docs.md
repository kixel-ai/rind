# [S] Name ArmPilot consistently in AArch64 proof comments and Rust wrapper docs

## Goal

Replace every remaining unqualified `"Arm's Sail model"` (and `"Arm's Sail machine"` / `"Arm's Sail semantics"`) claim describing `ArmPilot`-backed runs across `proofs/Rind/`, `rind/src/low/aarch64/`, and `admin/`—including the two `registered_sail_*%` diagnostics in `proofs/Rind/AssemblyAxiom.lean` and line-wrapped occurrences—with `ArmPilot` terminology matching `proofs/Rind/Aarch64/Machine.lean`, while keeping genuine references to Arm's upstream Sail specification distinct and keeping `just prove lean --changed` and `just ci` passing.

Non-goals: proving `ArmPilot` equivalent to upstream Sail (tracked in [#2689](https://github.com/kixel-ai/rind/issues/2689)), changing trust verdicts or `admin/lean_foundations.py`, or adding a new grep/wording lint script.

## Plan

- Wait for [harden-proof-verdicts-and-drop-codeowners](/quest/m0/harden-proof-verdicts-and-drop-codeowners.md) (PR `#3081`, which updates `proofs/Rind/Aarch64/Machine.lean:9` and establishes the `ArmPilot` wording) and [retire-axioms-guard-msgs-monoliths](/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md) (PR `#3087`, which deletes `proofs/Rind/Aarch64/Axioms.lean` and `proofs/Rind/Aarch64/HashAxioms.lean`, removing 10 hits) to land first.
- Re-run a case-insensitive multiline search across `proofs/Rind/`, `rind/src/`, and `admin/` (e.g. `rg -n -U -i "arm'?s\s+sail|sail\s+model" proofs/Rind rind/src admin/` alongside `git grep -ni "sail model" -- proofs/Rind rind/src admin/`) to catch both single-line hits and line-wrapped phrases (such as `proofs/Rind/Aarch64/PointSelect.lean:22-23`, `VgListing.lean:257-258`, `RsaMont.lean:15-16`, `rind/src/low/aarch64/chacha20poly1305.rs:19-20`, and `admin/assembly-wrapper-bindings:967-968`) as well as `"Arm's Sail machine"` / `"Arm's Sail semantics"` variants (`SailMachineLayout.lean`, `SailCallLayout.lean`, `BnMulMontJoin.lean`, `ShaCall.lean`, `VgCallLayout.lean`).
- Classify each hit and update every `ArmPilot`-backed comment, docstring, and diagnostic to name `ArmPilot` consistently with `proofs/Rind/Aarch64/Machine.lean` (citing `Rind.Aarch64.Machine` where helpful), while keeping genuine references to Arm's upstream Sail specification distinct:
  - `proofs/Rind/` proof comments and docstrings across `proofs/Rind/Aarch64/`, `proofs/Rind/Drop/`, `proofs/Rind/X86_64/` (`P256Agree.lean`, `P384Keygen.lean`), and `proofs/Rind/AssemblyAxiom.lean:186`.
  - The two `throwError` diagnostics in `proofs/Rind/AssemblyAxiom.lean:189,195` (`registered_sail_program%` and `registered_sail_block%`); verify no Lean test or checked quotation asserts the old strings.
  - Rust wrapper module docs in `rind/src/low/aarch64/` (`chacha20.rs`, `chacha20poly1305.rs`, `rsa_vg.rs`, `sha1.rs`, `sha512.rs`).
  - Supporting `admin/` comments and Python docstrings (`admin/test-assembly-axioms.lean:121`, `admin/test-vg-programs.lean:30`, `admin/vg-bridges:852,1065`, `admin/assembly-wrapper-bindings:967-968`), verifying that neither `admin/vg-bridges` nor `admin/assembly-wrapper-bindings` emits unqualified `"Arm's Sail"` strings into generated Lean files.
- Verify with `just prove lean --changed` and `just ci`.
- ✅ Sequence after `#3081` and `#3087` via `## Required` so the wording matches `Machine.lean` and avoids merge conflicts on deleted `Axioms.lean`/`HashAxioms.lean` (rejected: immediate edit racing both open PRs).
- ✅ Do not add a new grep/wording lint script across `proofs/Rind/` and `rind/src/` (rejected: speculative low-ROI ceremony per `VISION.md`, since genuine upstream Sail references legitimately coexist and `#2689` tracks equivalence).

## Required

- [Harden scoped proof verdicts and drop CODEOWNERS](/quest/m0/harden-proof-verdicts-and-drop-codeowners.md) - sets the `ArmPilot` wording in `proofs/Rind/Aarch64/Machine.lean`
- [Retire Axioms guard_msgs monoliths](/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md) - deletes `proofs/Rind/Aarch64/Axioms.lean` and `proofs/Rind/Aarch64/HashAxioms.lean`

## Closes

- [#3088](https://github.com/kixel-ai/rind/issues/3088)

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - tracks the three conditions for `ArmPilot`
- [#2689](https://github.com/kixel-ai/rind/issues/2689) - tracks proving `ArmPilot` equivalent to Arm's upstream Sail specification
