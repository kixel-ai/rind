# [L] BAIF's curve25519-dalek Lean proofs are vendored and checked

## Goal

`rind` no longer trusts Beneficial AI Foundation's (BAIF's) CI for the `curve25519-dalek` serial-backend proofs used on `armv7` (and planned for `portable`): the transitive Lean proof closure for the twelve functions `proofs/Rind/Armv7/Dalek.lean` relies on is copied into `proofs/curve25519-dalek/` as reference code we own and check, built and replayed by `admin/prove` through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`, and audited by `admin/ledger` (zero `sorry` or `native_decide`, with BAIF's own `alloc`/`subtle`/`zeroize` axioms explicitly pinned and listed in the TCB ledger). `Rind/Armv7/Dalek.lean` derives its contracts from those checked vendored theorems rather than trusting BAIF's external build.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ treat BAIF the same way as VG (copy its proofs as open-source reference code and check them ourselves, placed in `quest/m5/verified-armv7/` since BAIF is used only on cold tiers `armv7` and `portable`, not on the hot tiers `m4/verified` covers) (rejected: keeping BAIF as a generated-axiom upstream trusting BAIF's CI).

- **Pattern already in repo:** `proofs/elliptic-curve/` is already a vendored copy of BAIF's `EllipticCurve` library adapted to `proofs/`'s Lean 4.36 / Mathlib toolchain (with local edits recorded in its `RIND.md`), and `proofs/curve25519-dalek/` already holds BAIF's vendored specs (`ForHumans/`, `Proofs/`). Extend `admin/import-dalek` (or copy and maintain under `proofs/curve25519-dalek/` with a `RIND.md`) to vendor the proof closure for the twelve functions in `Rind/Armv7/Dalek.lean`: `MontgomeryPoint::{mul_clamped, mul_base_clamped}`, `CompressedEdwardsY::decompress`, `EdwardsPoint::{compress, neg, mul_base, vartime_double_scalar_mul_basepoint}`, and `Scalar::{from_bytes_mod_order, from_bytes_mod_order_wide, from_canonical_bytes, mul, add}`.
- **Toolchain alignment:** BAIF's fork pins an older Aeneas/Lean release (`AENEAS_VERSION.txt`) than `proofs/lean-toolchain` (`v4.36.0`). Prefer porting the vendored 12-function proof closure onto `proofs/`'s own Lean 4.36 + Aeneas toolchain (matching `proofs/elliptic-curve/`) so it compiles directly in `proofs/`'s Lake workspace, gets replayed by `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`, and lets `Rind/Armv7/Dalek.lean` import or bridge the checked theorems directly while `admin/prove dalek` continues checking that the crates.io `curve25519-dalek` release translates to the same definitions. If Aeneas output divergence makes direct porting disproportionately large, check the vendored BAIF proof closure in a dedicated cached job on BAIF's pinned toolchain (still replayed through external kernels) and document the exact trade-off in `proofs/README.md`.
- **Audit BAIF's own axioms:** BAIF's proofs currently rest on axioms for `alloc`, `subtle`, and `zeroize` helpers that `curve25519-dalek` calls. Pin every one of those axioms via `#guard_msgs` and list them explicitly in `admin/ledger` and `proofs/README.md`'s TCB & Axiom Ledger (replacing any that Aeneas's own stdlib now translates with concrete definitions where straightforward).
- **Docs:** Update `proofs/README.md`, `ALGORITHMS.md`, `AUDIT.md`, and `benchmarks/verified.toml`'s `armv7` X25519 entry to state that rind vendors and checks the dalek proof closure itself.

## Required

- [Independent external Lean kernels re-check every proof](/quest/m2/confidence/external-lean-kernels.md) - replays the vendored dalek proofs through `nanoda_bin` and `con-ron`
- [Axioms restating Lean theorems are generated from them](/quest/m4/verified/axiom-generation/lean-sources.md) - aligns the dalek statement extraction and `Generated/` layout

## Related

- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m4/verified/vg-proofs/README.md) - sibling epic applying the same copy-and-check bar to VG on hot tiers
- [X25519 on the portable backend](/quest/m5/verified/x25519-portable.md) - reuses these dalek proofs on 64-bit portable targets
- [Ed25519 on the portable backend](/quest/m5/verified/ed25519-portable.md) - reuses these dalek proofs on 64-bit portable targets
