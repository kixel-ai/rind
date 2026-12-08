# Total hostile-input panic-freedom is machine-checked in Lean

## Goal

Every public hostile-input parser, verification, and decapsulation entry point in `rind`, and every translated function carrying `#[expect(clippy::indexing_slicing)]` or `#[expect(clippy::arithmetic_side_effects)]`, has a pinned Lean theorem over Aeneas's translation proving `∀ bytes : List U8, f bytes ≠ Result.fail .panic`, mechanically enforced by CI so unchecked panic-lint reasons cannot drift or creep in.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total panic-freedom over arbitrary byte slices for public hostile-input parsers and verification/decapsulation entry points, and pair it with an automated CI guard mapping every `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` in translated modules to its Lean panic-freedom theorem (rejected: proving parsers/entry points without mechanically tracking the 57 clippy-expect sites; dropping).

- Non-goal: proving panic-freedom for adapter crates outside `rind` or proving OOM freedom on allocator failure.
