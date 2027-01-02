# [S] Drop public Mathlib.Tactic umbrellas and trim transitive Mathlib imports

## Goal

Remove all five `public import Mathlib.Tactic` umbrella imports from `proofs/Rind/` (`Word64.lean`, `RsaLemmas.lean`, `Poly1305Encoding.lean`, `Poly1305Limbs.lean`, `X86_64/ChaCha20Poly1305Lanes.lean`) to shrink both elaboration and `kernel-replay` `.olean` import closures, demote proof-only `public import Mathlib.Tactic.*` imports across `proofs/Rind/` to private `import` to cut downstream elaboration time, and add a mechanical fail-closed gate rejecting `public import Mathlib.Tactic` (and unnecessary `import Mathlib.Tactic`) in `proofs/Rind/`.

Exit criteria: zero `Mathlib.Tactic` umbrella imports remain in `proofs/Rind/`, measurable reduction in `.olean` import closure size plus `kernel-replay` / `slean` wall time and RSS from replacing the five umbrellas (and downstream elaboration savings from private-import demotions) recorded in the PR body, a negative test proving the new lint rejects `public import Mathlib.Tactic`, and passing `just prove lean --changed` and `just ci`.

Non-goals: removing `Mathlib` from `proofs/lakefile.toml` where legitimate algebraic definitions/theorems need it (e.g. `ZMod`, `FieldTheory`, `OrderOfElement`), weakening any theorem statement or proof check, or editing `proofs/verified-garbage/` (covered by [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ fix `.olean` import-closure bloat at the root by eliminating `public import Mathlib.Tactic` umbrellas and demoting proof-only `public import Mathlib.*` tactic imports rather than piling on more caching layers (rejected: leaving umbrella Mathlib imports intact behind `.olean` reload caches).

Verified baseline in `main`:
- Five files currently `public import Mathlib.Tactic`:
  - `proofs/Rind/Word64.lean:2` (74 lines, leaf double-word arithmetic utility)
  - `proofs/Rind/RsaLemmas.lean:4` (617 lines, 18 direct importers across RSA proofs)
  - `proofs/Rind/Poly1305Encoding.lean:3` (131 lines)
  - `proofs/Rind/Poly1305Limbs.lean:5` (544 lines, 6 direct importers across x86_64/AArch64 ChaCha20-Poly1305)
  - `proofs/Rind/X86_64/ChaCha20Poly1305Lanes.lean:5` (220 lines)
- Additional `public import Mathlib.Tactic.*` sites (`IntervalCases`, `LinearCombination`, `Ring`, `NormNum.*`, `Linarith`, `Abel`, `FieldSimp`, `DSimpPercent`, `ComputeDegree`) re-export tactic `.olean`s across module boundaries even when downstream modules only need theorem statements.

Implementation steps:

1. **Replace the 5 `public import Mathlib.Tactic` umbrellas:**
   - Replace `public import Mathlib.Tactic` in `Word64.lean`, `RsaLemmas.lean`, `Poly1305Encoding.lean`, `Poly1305Limbs.lean`, and `X86_64/ChaCha20Poly1305Lanes.lean` with the minimal specific `import Mathlib.Tactic.<X>` (non-`public` whenever only tactic proofs use it, respecting Lean's module system) or core Lean tactics (`omega`, `simp`, `decide`).
2. **Audit and demote proof-only `public import Mathlib.Tactic.*` across `proofs/Rind/`:**
   - Sweep all `public import Mathlib.Tactic.*` lines in `proofs/Rind/` and convert every proof-body-only tactic import to private `import` (keeping `public import` only where exported definitions/macros genuinely require it). Note that `admin/kernel-replay.lean:850, 1093-1101` loads all module imports with `importAll := true`, so `public` → private demotions reduce downstream elaboration time rather than `kernel-replay` imports; `kernel-replay` savings come strictly from Step 1's umbrella replacements (and removing unused imports).
   - Measure before/after: (a) transitive import count, `.olean` closure bytes, cold `slean` build time, and `kernel-replay` wall time + peak RSS from Step 1's umbrella replacements on `azure-x64`; and (b) downstream elaboration / `slean` build time from Step 2's private-import demotions.
3. **Add a fail-closed gate:**
   - Add a check (in `admin/audit` or `admin/lean-modules`, wired into `just ci`) rejecting `import Mathlib.Tactic` (both `public` and private umbrella imports) in `proofs/Rind/`, with a negative test proving a planted `public import Mathlib.Tactic` fails closed.
4. **Verify:**
   - Run `just prove lean --changed`, `admin/audit check`, and `just ci`, recording before/after measurements in the PR body.

## Hosts

- linux - runs `slean`, `kernel-replay`, and `just ci`
- x86_64 - profiles x86_64 RSA and ChaCha20-Poly1305 `.olean` import closure and replay times on `azure-x64`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - parent proof-speed epic
- [Retire temporary proof/CI caches, timeout checkpoints, and thread/memory caps once root causes are fast](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) - downstream deletion trigger
