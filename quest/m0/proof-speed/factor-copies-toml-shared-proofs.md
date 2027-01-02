# [M] Factor target-independent mid/high proofs out of copies.toml duplication

## Goal

Stop elaborating, compiling, and kernel-replaying the same target-independent `mid`/`high` proof logic two to four times across `X86_64`, `Aarch64`, `Portable`, and `Mcu` via textual file duplication in `proofs/copies.toml`: profile which copied families dominate cold `slean` build time, `kernel-replay` time, and `.olean` memory, factor the heaviest target-independent mathematical and state-machine proofs into shared single-copy Lean modules parameterized over abstract low-level contracts, and leave only thin per-target Aeneas bridge modules in `proofs/copies.toml`.

Exit criteria: the top cold-build and `kernel-replay` copied proof families are factored into shared single-copy Lean modules, `proofs/copies.toml` and generated duplicated `.lean`/`.olean` bytes shrink measurably, cold uncached `slean` + `kernel-replay` wall time and peak RSS drop measurably on `azure-x64` (recorded before/after in the PR body), and every target's top-level theorem, `#check_witness`, and `benchmarks/lean-proofs/` verdict remains intact.

Non-goals: weakening Aeneas translation fidelity (each target's `Funs`/`Types` remains translated from its actual Rust backend), hiding target-specific low-level differences behind unsound abstractions, adding new axioms, or boiling the ocean on tiny <50-line glue files whose copy cost is negligible.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ factor shared proofs out of target-specific copies. Keep each target's Aeneas bridge and check all its verdicts. The rejected alternative was masking repeated proof work with artifact or verdict caches.

Count destinations in the 55 `[[copy]]` rules in [copies.toml](/proofs/copies.toml). These examples each have one original in `proofs/Rind/X86_64/` plus the listed generated copies under `proofs/.generated/Rind/`.

| Source modules | Extra copies per module | Destinations |
| --- | ---: | --- |
| `P256Ecdsa`, `P384Ecdsa`, `P521Ecdsa` | 1 | Aarch64 |
| `MlDsaPortable` | 1 | Portable |
| `Sha3`, `MlDsaVerify`, `MlDsaSign`, `MlDsaSignFips` | 2 | Aarch64, Portable |
| `RsaApi`, `RsaKey` | 3 | Aarch64, Portable, Mcu |

Rules rename namespaces and apply target-specific edits. Rank by measured time spent on shareable work in the copies. Source length alone overstates the possible saving.

Implementation steps:

1. **Profile `copies.toml` build and `kernel-replay` cost:**
   - Measure cold `slean` build time, uncached `kernel-replay` wall time, and `.olean` sizes grouped by `copies.toml` source module on `azure-x64` to rank the top cost drivers (e.g., `MlDsa*`, `MlKem*`, `P256/P384/P521*`, `Sha3`, `Rsa*`, `Hpke*`, `Aes*`, `ChaCha*`).
2. **Factor the top cost-driver families into shared single-copy Lean modules:**
   - For the highest-cost families (targeting ≥50% of total copied-module build + replay time), extract pure spec/algebra/loop-invariant/combinator lemmas that do not depend on target-specific Aeneas `Funs`/`Types` into shared modules under `proofs/Rind/` (compiled and replayed **once**).
   - Keep only thin per-target Aeneas bridge lemmas (connecting each target's generated `Funs` to the shared theorem) in `proofs/Rind/X86_64/` + `proofs/copies.toml`.
   - Run `admin/lean-copies --fix` to update `proofs/lakefile.toml` and verify `admin/lean-copies` passes cleanly.
3. **Verify zero regression in proof coverage or verdicts:**
   - Confirm every `benchmarks/lean-proofs/` verdict, `#check_witness`, `#check_spec_boundary`, and `admin/audit check` stays identical (or strictly improves) with zero new axioms or footnotes.
   - Record before/after generated module count, duplicated `.lean` LOC, `.olean` bytes, cold `slean` build time, and uncached `kernel-replay` time + peak RSS in the PR body.
   - Run `just prove lean --changed` and `just ci`.

## Hosts

- linux - runs `slean`, `kernel-replay`, `admin/lean-copies`, and `just ci`
- x86_64 - profiles and validates full multi-target build and replay savings on `azure-x64`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - parent proof-speed epic
- [Drop public Mathlib.Tactic umbrellas and trim transitive Mathlib imports](/quest/m0/proof-speed/drop-mathlib-tactic-and-trim-imports.md) - companion import-closure reduction
- [Retire temporary proof/CI caches, timeout checkpoints, and thread/memory caps once root causes are fast](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) - downstream deletion trigger
