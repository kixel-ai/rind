# [M] Throwaway spike: replay HOL Light proofs inside Lean's kernel

## Goal

Determine empirically whether exporting upstream `s2n-bignum` HOL Light theorems and ISA definitions into Lean 4 (via OpenTheory or a minimal HOL-Light-in-Lean proof-term importer covering HOL Light's 10 primitive inference rules) scales in build time and memory for representative routines, and produce a go/no-go decision on retiring `admin/hol-axioms` and all ~200 s2n-bignum Lean axioms.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ run a bounded throwaway spike for Level 2 HOL-Light-to-Lean kernel replay in parallel with Level 1 `x86.ml` refinement (rejected: blocking x86_64 grounding on Level 2; skipping Level 2 entirely).

- Prototype a minimal HOL-in-Lean embedding (HOL Light's 10 primitive rules + `ETA_AX`, `SELECT_AX`, `INFINITY_AX` proven from Lean's `propext`/`Classical.choice`/`Quot.sound`) in a throwaway branch or `.tmp/` spike.
- Test exporting and replaying three representative upstream `s2n-bignum` artifacts:
  1. `x86/proofs/x86.ml` (ISA definitions alone — if full proof replay is too large, importing verified ISA definitions still removes manual transliteration from Level 1),
  2. a small arithmetic theorem (`bignum_eq` or `bignum_add_p256`), and
  3. a large assembly proof (`curve25519_x25519` or `p256_montjadd`).
- Measure export size, Lean elaboration time, `nanoda` replay time, and peak RSS on `azure-x64`.
- Report concrete measurements and recommend either (a) a full quest to replace `admin/hol-axioms` with kernel-replayed HOL Light imports, (b) using HOL export only for `x86.ml` / small lemmas, or (c) keeping `admin/hol-axioms` as a small audited statement bridge. Leave no dead spike code in the repository.

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - Kraken x86_64 ISA grounding that proceeds without waiting for this spike
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - current statement-generation bridge that Level 2 could retire
