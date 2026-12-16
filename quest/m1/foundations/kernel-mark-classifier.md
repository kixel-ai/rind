# [M] Classify proof marks from compiled Lean dependency manifests

## Goal

Replace `admin/bench-report`'s static Lean import walker with a compiled Lean transitive dependency manifest covering axioms, proposition types, definition bodies, ISA models, specifications, and non-trivial Rust hand-models, so every `benchmarks/verified.toml` entry's `✓` vs `?` mark is enforced mechanically from what Lean's kernel actually checked.

## Plan

- Emit a compiled dependency manifest during `admin/prove lean` (after code generation and replay) recording, for every top-level theorem pinned for `benchmarks/verified.toml`, its transitive compiled axioms and referenced declarations across `proofs/Rind/`, `proofs/verified-garbage/`, `proofs/curve25519-dalek/`, and `proofs/Foundations/` (once quarantined).
- Classify each declaration using explicit reviewed provenance from `admin/ledger` and `admin/lean_foundations.py`:
  - **Audited foundations (`✓` eligible):** Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`), `bv_decide` (checked separately by LRAT verification), Aeneas-translated Rust + trivial quote-checked dispatch shims, vector-tested standard specs, `sail-arm` / `ArmPilot`-grounded AArch64 ISA, `AeneasVerif/kraken`- or `s2n-bignum`-grounded x86_64 ISA, `microsoft/SymCrypt` specs/intrinsics, and axioms restating audited human-written upstream proofs (`s2n-bignum`, `mlkem-native`, `HACL*`/Vale, `fiat-crypto`, `aws-lc-verification`) or Rind's HOL Light proofs over unmodified upstream audited models.
  - **Unaudited foundations (`?` at best):** ungrounded `verified-garbage` or `RindIsa` models/specs, Rind-authored HOL Light ISA extensions (such as AArch32) or specs, non-trivial LLM-written Rust/SIMD hand-models, Beneficial AI Foundation's `curve25519-dalek` proofs (`RustAx.subtle`, `RustAx.zeroize`, `ForHumans/`), and any declaration with unknown provenance.
- Compare the compiled classifier against the existing static walker across the entire `benchmarks/verified.toml` inventory before deleting the walker, restoring `✓` on every entry whose compiled dependency closure truly rests only on audited foundations.
- Add regression tests for an axiom-free theorem reaching a VG spec, a Rind-authored HOL Light axiom outside VG, a BAIF theorem, a non-trivial Rust hand-model, and a clean audited-foundation theorem.
- Narrow `[tests.bench]` invalidation in `quest.toml` only once the manifest is guaranteed to rebuild or fail stale whenever any relevant dependency or classification changes.

## Closes

- https://github.com/kixel-ai/rind/issues/2159

## Related

- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - organizes the trusted declarations the manifest classifies
