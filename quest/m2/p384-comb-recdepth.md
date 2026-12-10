# [S] P-384's comb is one literal again

## Goal

`admin/p384-precomp` writes `CURVE_GENERATOR_PRECOMP_COMB` as one array literal, with no per-table `TABLE_j` constants, and `admin/prove lean` translates and builds it. The `UPSTREAM.md` entry "Lean cannot compile P-384's comb as one literal" and the comment citing it go.

## Plan

The upstream triage of 2026-12-09 found the literal only exceeds a recursion limit, which Aeneas's `-max-recdepth` raises, so it is not an upstream bug. `admin/prove`'s `aeneas_lean` already passes `-max-recdepth 8192`, which the split predates. First find the smallest `-max-recdepth`, or Lean `maxRecDepth` in `proofs/lakefile.toml`, that builds the one literal, and time the translation and Lean build at it against today's. The proofs name only `CURVE_GENERATOR_PRECOMP_COMB`, so they need no edit. If no limit builds it, or the build gets measurably slower, keep the split as a deliberate choice, as `admin/p256-precomp` keeps P-256's per-row constants without an `UPSTREAM.md` entry: delete the entry, reword the generator's comment, and delete this quest.
