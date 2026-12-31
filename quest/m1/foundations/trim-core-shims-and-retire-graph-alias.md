# [S] Trim Core/FunsExternal shims and retire Graph.alias() Python AST exemptions

## Goal

Shrink Rind's `core-or-shim` signing surface and remove custom Python Lean-AST matcher exemptions from the proof-audit TCB before signing the next wave of `✓` foundations ([maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)):

1. Eliminate or translate through Aeneas every avoidable `core-or-shim` declaration outside the 17 `*DigestDispatch`/`DigestAlgorithm` entries already retiring in [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) (currently 29 other signed shims across `Rind.*.DerLink`, `Rind.Core.{Basic,Random}`, `Rind.Hide`, and `Rind.*.{FunsExternal,TypesExternal}` for just 5 live `✓` entries in [PR #3194](https://github.com/kixel-ai/rind/pull/3194)).
2. Retire the 325-LOC custom Python Lean-AST isomorphism/matcher exemption engine (`Graph.alias()`, `_is_bridge()`, `_matcher_arm_patterns()`, `_unpack_*` in `admin/lean_dependencies.py:240-785`)—which currently lives inside the audit TCB deciding what declarations skip human signatures—by either collapsing the cross-namespace `rind.der.*` ↔ `rind.<target>.*` type duplication that created `DerLink` or replacing Python AST pattern matching with a minimal, kernel-checked Lean mechanism (and explicit handling for compiler-generated theorem matchers), without weakening any negative test from `admin/test-lean-dependencies`.

Non-goals: editing, adding, or re-hashing `HUMAN_REVIEWED_FOUNDATIONS` unilaterally (`AGENTS.md` / [signed foundations](/CONTRIBUTING.md#signed-foundations)—any resulting removals or re-hashes in `HUMAN_REVIEWED_FOUNDATIONS` wait for a maintainer-signed commit), duplicating [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)'s deletion of `*DigestDispatch`, or duplicating [der](/quest/m2/tcb/spec-grounding/der.md)'s migration of the remaining DER readers off `asn1.rs`'s macro DSL.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ plan this `[S]` quest in `m1/foundations/` to shrink `Core`/`FunsExternal` shims and retire `Graph.alias()`'s Python AST-matcher heuristics before signing the next wave of `✓` entries, alongside expanding [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md) to consolidate `/foundations` and `/rigor/reviews` (rejected: keeping `Graph.alias()`'s 325-LOC Python AST matcher in the TCB permanently; leaving shim sprawl untouched). Why: signing just 5 `✓` rows in `#3194` required 122 signed declarations (46 `core-or-shim`) plus 325 LOC of custom Python Lean-AST verification in `admin/lean_dependencies.py`; scaling that pattern to the remaining 191 `?` rows would bloat both the signing table and the Python TCB.

1. **Audit and trim non-dispatch `core-or-shim` declarations:**
   - Inventory the remaining 29 non-`*DigestDispatch` `core-or-shim` declarations (`Rind.Aarch64.DerLink` (7), `Rind.Core.Basic` (6), `Rind.Core.Random` (1), `Rind.Hide` (1), `Rind.*.{FunsExternal,TypesExternal}` (14)) plus any unsigned shims reached by upcoming `✓` candidates (e.g., X25519 x86_64, AES-GCM, SHA-2, P-256).
   - Replace hand-written `FunsExternal`/`Core` shims with Aeneas-translated Rust or kernel-checked lemmas wherever Aeneas can translate them directly (preserving existing Lean proofs and zero-axiom guarantees), documenting the minimal irreducible set that genuinely requires maintainer sign-off.
2. **Eliminate `DerLink` bridge duplication and retire `Graph.alias()`'s Python AST verifier:**
   - Evaluate and apply the cleanest structural elimination of `DerLink` (`asn1ErrOfDer`, `oidOfDer`, `resultOfDer` in `proofs/Rind/<Target>/DerLink.lean`): either unify the shared `asn1`/`error` types across Aeneas extraction groups so `rind.der.*` and `rind.<target>.*` share one translated inductive (deleting `DerLink.lean` and `_is_bridge()` outright), or state the isomorphism via a Lean-side definition/theorem checked by the Lean kernel rather than 270 lines of custom Python AST decoding in `admin/lean_dependencies.py`.
   - Keep `admin/lean_dependencies.py` tiny and fail-closed: delete `_unpack_lams`, `_unpack_pis`, `_unpack_app`, `_const_of`, `_is_bvar`, `_ctor_arity`, `_translated_inductive`, `_field_proj_index`, `_matcher_arm_patterns`, and `_is_bridge` from `admin/lean_dependencies.py`, while preserving all security properties verified by the 30 adversarial negative tests in `admin/test-lean-dependencies` (updating tests to assert the simplified TCB rejects every spoofing attempt).
3. **Coordinate signed-table updates and validate:**
   - If trimming removes or changes declarations currently pinned in `HUMAN_REVIEWED_FOUNDATIONS`, leave `HUMAN_REVIEWED_FOUNDATIONS` untouched until the maintainer signs the shrinking update with `just sign-foundations` ([signed foundations](/CONTRIBUTING.md#signed-foundations)).
   - Run `admin/test-lean-dependencies`, `admin/ledger check`, `admin/ledger-test`, `just prove lean --changed`, and `just ci`, reporting before/after `core-or-shim` counts and `admin/lean_dependencies.py` LOC in the PR body.

## Hosts

- linux - runs Charon/Aeneas extraction, `admin/test-lean-dependencies`, and `just prove lean --changed` on Linux (`azure-x64` or `azure-arm`)

## Related

- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - benefits from a smaller shim set and simpler TCB before signing the next `✓` wave
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - separately deletes the 17 `*DigestDispatch`/`DigestAlgorithm` shims
- [Move the remaining DER readers to the slice cursor and prove them equal to EverParse](/quest/m2/tcb/spec-grounding/der.md) - separately retires `Rind.Der.FunsExternal`
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - sibling `admin/` and `site/` pruning quest
