# [M] Prove portable NIST curves (P-256, P-384, P-521) and 32-bit X25519

## Goal

Prove `rind`'s `portable` backend NIST elliptic-curve ECDH and ECDSA implementations (P-256, P-384, and P-521 over `fiat-crypto` on 64-bit limbs, closing the three blank NIST rows in `ALGORITHMS.md`'s `portable` column) and close `portable`'s 32-bit limb X25519 gap (`ALGORITHMS.md`: "X25519 on 64-bit limbs only"), registering all newly proven rows as `✓` in `benchmarks/verified/{nist,curve25519}.toml`.

Non-goals: writing bespoke assembly for cold targets, proving 32-bit `limb32` custom Montgomery NIST curves (already covered by `limb32` fuzz replay from `#3246`; evaluate switching 32-bit NIST to `fiat-crypto` only if needed), or duplicating hot-tier x86_64/aarch64 curve proofs.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ prove 64-bit `portable` P-256, P-384, and P-521 ECDH/ECDSA and 32-bit X25519 so 64-bit `portable` targets (and `wasm32` with `wide-arithmetic`, per `docs/platforms.md:133-136`) get proven elliptic-curve cryptography through `portable` (`VISION.md`), while keeping 32-bit-limb (`limb32`) NIST curves on fuzz replay (`#3246`) rather than Lean proofs.

- Wait for [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) (`monomorphic-agreement` `#3238` and `monomorphic-ecdsa`) so `portable` NIST proofs target the frozen monomorphic `agreement` and `ecdsa` APIs once.
- Compose `portable`'s existing quoted `fiat-crypto` field/scalar axioms with the shared curve/group/ECDSA proofs (`P256Group`, `P384Group`, `P521Group`, `P*Agreement`, `P*Signature`, `EcdsaPublicKey`) via `admin/lean-copies` where `mid/` code is shared.
- Reuse `proofs/Rind/Portable/Edwards32/`'s already-proven 32-bit `fiat-crypto` Curve25519 axioms to close 32-bit portable X25519 alongside 64-bit X25519.
- Witness all new theorems in `proofs/Rind/Portable/Checks/*Witnesses.lean`, register `arch = "portable"` entries in `benchmarks/verified/{nist,curve25519}.toml`, refresh `ALGORITHMS.md`, and verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Verify rind's pre-1-0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - freezes monomorphic `agreement` and `ecdsa` APIs before adding `portable` NIST proofs

## Related

- [Prove the single pure-Rust portable backend (64-bit limbs) end to end](/quest/m2/portable/README.md) - parent `portable` verification epic
