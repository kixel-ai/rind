# [M] Drop already-measured <20% AArch64 VG routines and proofs

## Goal

Drop the AArch64 `pyca/verified-garbage` routines already measured below `AGENTS.md`'s 20% threshold in Slice 7 ([prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md))—P-256 ECDH (`5.3–5.9%` V3, `2.8–3.5%` M5), P-256 ECDSA (`9.7–11.8%` V3, `6.6–13.0%` M5), PBKDF2 (`6.4–16.0%` V3, `5.1–18.5%` M5), and RSA-2048 verify (`8.5%` V3, `8.1%` M5; keeping `vg_rsa_public_precompute` only if SPKI load's `52.9–79.1%` earns its own exception)—retiring their `.byte` files, dispatch branches, `VgP256`/`VgPbkdf2` axioms and hand-models, and all newly unreachable `VerifiedGarbage/` modules so those AArch64 paths route directly onto audited `s2n-bignum` / `aws-lc`.

Non-goals: dropping kept `>20%` AArch64 VG routines (SVE2 ChaCha20-Poly1305, Apple M5 Pro ML-KEM-768 encapsulation, P-384 ECDSA), measuring unmeasured `VgSha512` (owned by [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md)), or changing x86_64 VG routines (owned by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`, see [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)): ✅ apply `AGENTS.md`'s 20% bar on published `docs/benchmarks.md` rows and drop every unaudited VG routine whose audited fallback stays within 20%.

1. **Remove `<20%` AArch64 VG dispatch, `.byte` files, and axioms:**
   - Remove AArch64 VG P-256 ECDH, P-256 ECDSA, and PBKDF2 dispatch branches (`rind/src/low/aarch64/{p256_vg,pbkdf2_vg}.rs`), their `.byte` tables, `VgP256`/`VgPbkdf2` bridges, `aapcs64_call.{vgp256,vgpbkdf2}` axioms, and `proofs/allowed-axioms.jsonl` / `admin/import-vg` / `admin/vg-bridges` entries.
   - Check RSA-2048 verify (`8.5%` V3, `8.1%` M5) vs SPKI load (`52.9–79.1%`): keep `vg_rsa_public_precompute` if SPKI load's published row clears 20%, otherwise retire `VgRsa` on AArch64 as well.
2. **Prune newly unreachable `VerifiedGarbage/` modules and refresh docs/evidence:**
   - Re-run `admin/import-vg-models` / pruning to drop all `VerifiedGarbage/` and `VgOwned/` modules made unreachable by removing these roots.
   - Update `proofs/docs/`, `docs/audit/overview.md`, `ALGORITHMS.md`, and `benchmarks/verified/` (`just prove lean --changed` and `admin/bench-report render`).
   - Report before/after module count, `.lean` LOC, `.lake/build` bytes, and crates.io tarball size in the PR body.
3. **Verify:**
   - Run `admin/ledger check`, `admin/vg-bytes`, `admin/prove vg`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - Lean proof checking and VG pruning run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - parallel x86_64 sibling
- [Measure remaining unmeasured VG routines under the 20% bar](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md) - measures AArch64 `VgSha512` against rind's own fallback
- [Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) - pilots direct proofs for the kept AArch64 VG families
