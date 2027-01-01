# [M] Cut unused declarations from kept VerifiedGarbage modules

## Goal

Remove unreachable declarations (up to ~8,557 declarations / ~86,810 lines across 1,079 kept modules measured after Slice 8 in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)) from `proofs/verified-garbage/VerifiedGarbage/`—choosing cleanly between scaling `admin/vg-unused.toml` vs taking ownership in `VgOwned/`—and record before/after module counts, `.lean` LOC, `.lake/build` `.olean` bytes, crates.io tarball size, and cold/warm `admin/prove lean` wall times.

Non-goals: dropping active VG assembly routines (AArch64 `<20%` completed in [PR #3176](https://github.com/kixel-ai/rind/pull/3176), x86_64 in [PR #3183](https://github.com/kixel-ai/rind/pull/3183), remaining owned by [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md)), trusting VG as an axiom, or weakening `admin/vg-bytes` / `admin/ledger` checks.

## Plan

Amended 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ gate this quest on [direct-armpilot-vg-pilot](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) so we do not invest `[M]` effort scaling `admin/vg-unused.toml` or `VgOwned/` pruning inside `VerifiedGarbage/` if the pilot proves we can retire `VerifiedGarbage/` outright (if the pilot recommends retiring `VerifiedGarbage/`, delete this quest via `quest rm` instead of executing it).

1. **Identify unreachable declarations across kept `VerifiedGarbage/` modules:**
   - Walk compiled term references from every kept proof root (following Slice 8's methodology in [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)) to list declarations no kept proof mentions.
2. **Choose the lower-maintenance pruning representation:**
   - Compare listing them in `admin/vg-unused.toml` against owning pruned copies directly in `VgOwned/` (Slice 8 noted that growing `admin/vg-unused.toml` 5× may cost more to maintain/read than owning the pruned modules in `VgOwned/`). Keep `admin/import-vg-models` failing loudly on stale entries and missing pieces.
3. **Measure and verify:**
   - Report before/after module count, `.lean` LOC, `.lake/build` `.olean` bytes, crates.io tarball size, and cold/warm `admin/prove lean` wall times in the PR body.
   - Verify `admin/ledger check`, `admin/vg-bytes`, `admin/prove vg`, `just prove lean --changed`, and `just ci` pass with zero `sorry` and zero unbridged VG axioms.

## Hosts

- linux - Lean proof checking, VG pruning, and cold/warm `admin/prove lean` timing run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Measure remaining unmeasured VG routines and drop any under 20%](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md) - settle which VG modules stay before pruning declarations inside them
- [Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) - settle whether `VerifiedGarbage/` stays worth pruning or is retired via direct proofs first
