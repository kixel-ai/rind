# [L] Bridge VG claims directly from checked vendored theorems

## Goal

Every leakage claim in `proofs/Rind/<Arch>/Vg*Ct.lean` is an ordinary Lean theorem proved directly from the vendored, checked VG `Verified` / `VerifiedScrubbed` artifacts in `proofs/verified-garbage/` (zero axioms for VG constant-time contracts), and every functional claim in `proofs/Rind/<Arch>/Vg*.lean` is derived from a mechanically generated FFI-wrapper bridge axiom emitted directly from VG's checked `Verified` artifact terms in the same Lean environment (so Lean checks the contract postcondition and preconditions rather than trusting ~55 hand-restated axioms). `admin/ledger` rejects any hand-written axiom in `Vg*.lean` outside the generated bridge files, backed by negative tests.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ bridge VG claims directly from our checked vendored VG theorems rather than leaving VG's ~65 axioms hand-restated under `admin/vg-binding`'s citation checks alone (rejected: keeping VG's axioms hand-written).

- **Zero axioms for `Vg*Ct.lean`:** Because `Rind/X86_64/VgMlKem768Ct.lean`, `Rind/Aarch64/VgChaCha20Poly1305Ct.lean`, and any future VG leakage modules (from `quest/m2/verified-garbage/leakage-contracts.md`) state `VG.ConstantTime` purely over VG's own `Prog` and `Contract` types with no Aeneas FFI seam, replace each `axiom` with a `theorem` proved directly from the vendored VG artifact's `Verified` proof term. Bind each theorem's `Prog` directly to the artifact's `Prog` that `vg-print` / `admin/vg-bytes` checks against rind's compiled ELF bytes (closing the non-injective printer gap noted in `VgMlKem768Ct.lean:40-43`).
- **Generated FFI bridge for functional `Vg*.lean` contracts:** Follow [axiom-generation/lean-sources.md](/quest/m4/verified/axiom-generation/lean-sources.md)'s pattern for rind's own Lean assembly proofs:
  - A Lean metaprogram reads each checked VG `Verified` artifact theorem in the same environment and emits the raw FFI-bridge axiom into `proofs/Rind/<Arch>/Generated/Vg*.lean` connecting the opaque Aeneas Rust wrapper to that artifact's exact `Contract` (verifying argument registers/pointers from the Rust wrapper's `extern` call and checking `admin/vg-bytes` covers that exact artifact symbol).
  - Each existing `@[step]` lemma in `proofs/Rind/<Arch>/Vg*.lean` becomes a Lean `theorem` proved from the generated bridge axiom, so downstream proofs need no rewrite.
  - Because `Rind/Vg*.lean` already proves VG's crypto specs equal to `Rind/Spec.lean` / SymCrypt / s2n-bignum specs, the end-to-end theorem rests only on the checked VG proof, the audited FFI bridge generator, VG's cosimulated ISA model, and rind's own specs.
- **Ledger and negative tests:** Move `Vg*.lean` in `admin/ledger` from the hand-restated VG group to the generated-bridge group (and delete the `Vg*Ct.lean` axiom entries), update `Rind/<Arch>/Axioms.lean` `#guard_msgs` pins, and add negative tests confirming that hand-editing a generated VG bridge axiom, swapping an artifact's `Prog`, or introducing a new hand-written `Vg*.lean` axiom fails `admin/prove`.
- **Retire superseded parts of `admin/vg-binding`:** Simplify `admin/vg-binding` once Lean itself checks every theorem-to-contract and theorem-to-`Prog` link, keeping only the check that every vendored `rind/src/low/<arch>/vg/vg_*.rs` root is covered by a bridged artifact or listed in `UNCOVERED`.

## Required

- [Vendor and check VG proofs](/quest/m4/verified/vg-proofs/vendor-and-check.md) - provides the checked VG `Verified` artifacts in `proofs/`'s Lake workspace
- [Axioms restating Lean theorems are generated from them](/quest/m4/verified/axiom-generation/lean-sources.md) - establishes the `Rind/<Arch>/Generated/` layout and Lean-to-wrapper bridge metaprogram

## Related

- [rind imports pyca/verified-garbage's leakage contracts](/quest/m2/verified-garbage/leakage-contracts.md) - additional VG leakage contracts that will land as direct theorems instead of axioms once this lands
- [Imported theorems' axioms are generated, not hand-restated](/quest/m4/verified/axiom-generation/README.md) - sibling epic for non-VG sources
