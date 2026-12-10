# [S] P-384's comb is one literal again

## Goal

`admin/p384-precomp` writes `CURVE_GENERATOR_PRECOMP_COMB` as one array literal, with no per-table `TABLE_j` constants, and `admin/prove lean` translates and builds it. The `UPSTREAM.md` entry "Lean cannot compile P-384's comb as one literal" and the comment citing it go.

## Plan

The upstream triage of 2026-12-09 found the literal only exceeds Lean's default `maxRecDepth`, which Aeneas's `-max-recdepth` raises, so it is not an upstream bug. `admin/prove`'s `aeneas_lean` already passes `-max-recdepth 8192` for x86_64's generator rows and Ed25519's tables; raise it, or Lean's `maxRecDepth` in `proofs/lakefile.toml`, only as far as the whole comb needs, and say why beside the flag. Update the Lean files that name the per-table definitions (`proofs/Rind/X86_64/P384Table.lean`, `P384Select.lean`, and aarch64's) to the single constant. If the larger limit makes the build measurably slower, keep the split and rewrite the entry to say so instead.
