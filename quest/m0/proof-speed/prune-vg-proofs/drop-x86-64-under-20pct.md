# [M] Drop already-measured <20% x86_64 VG routines and proofs

## Goal

Drop the x86_64 `pyca/verified-garbage` routines already measured below `AGENTS.md`'s 20% threshold on Ryzen 9 9950X / [PR #2720](https://github.com/kixel-ai/rind/pull/2720) ([prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md))—x86_64 VG AES-GCM (`1.26–5.16%`, deleting `VgAesGcmModel.lean`, `VgKey.make`, `LazyVgKey`, and the three `vg_aes_gcm_*_ffi` axioms), P-256 stored ECDH (`16.69%`, deleting `vg_p256_ecdh_ffi`), and RSA ADX precompute on verify (`8.17–19.55%`, checking SPKI load's `131.9%` exception separately)—along with their `.byte` files, dispatch branches, FFI axioms, hand models, and all newly unreachable `VerifiedGarbage/` modules.

Non-goals: dropping kept `>20%` x86_64 VG routines (AVX-512 IFMA X25519/Ed25519/RSA/ChaCha20-Poly1305, P-384 ECDSA, P-256 IFMA verify/keygen, x86_64 ML-KEM-768, VAES AES-CTR), measuring unmeasured x86_64 routines (owned by [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md)), or changing AArch64 VG routines (owned by [drop-aarch64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-aarch64-under-20pct.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`, see [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)): ✅ apply `AGENTS.md`'s 20% bar on published `docs/benchmarks.md` rows and drop every unaudited VG routine whose audited fallback stays within 20%.

1. **Remove `<20%` x86_64 VG dispatch, `.byte` files, hand models, and axioms:**
   - Remove x86_64 VG AES-GCM (`rind/src/low/x86_64/aes_gcm_vg.rs`, `LazyVgKey`), deleting `proofs/Rind/X86_64/VgAesGcmModel.lean`, `VgAesGcm.lean`, `COMPUTING_HAND_MODELS["...VgKey.make"]`, and the three `vg_aes_gcm_*_ffi` axioms from `proofs/allowed-axioms.jsonl` and `admin/lean_foundations.py` (which also eliminates `LazyVgKey` from `RunsVaesAesGcm` in [discharge-tls13-assumptions/aead](/quest/m1/foundations/discharge-tls13-assumptions/aead.md)).
   - Remove x86_64 VG P-256 stored ECDH (`vg_ecdh_p256_adx`, `vg_p256_ecdh_ffi`) while keeping `>20%` P-256 IFMA verify/keygen.
   - Evaluate RSA ADX precompute on verify (`8.17–19.55%`) vs SPKI load (`131.9%` published row): keep `rsa_vg_precompute_ffi` if SPKI load earns the `>20%` bar, otherwise retire it too.
2. **Prune newly unreachable `VerifiedGarbage/` modules and refresh docs/evidence:**
   - Re-run `admin/import-vg-models` / pruning to drop all `VerifiedGarbage/` and `VgOwned/` modules made unreachable by removing these roots.
   - Update `proofs/docs/`, `docs/audit/overview.md`, `ALGORITHMS.md`, and `benchmarks/verified/` (`just prove lean --changed` and `admin/bench-report render`).
   - Report before/after module count, `.lean` LOC, `.lake/build` bytes, and crates.io tarball size in the PR body.
3. **Verify:**
   - Run `admin/ledger check`, `admin/vg-bytes`, `admin/prove vg`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - Lean proof checking and VG pruning run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% AArch64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-aarch64-under-20pct.md) - parallel AArch64 sibling
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - removing `LazyVgKey` discharges its `VgCellEmpty` assumption directly
- [Migrate x86_64 AES/VAES FFI axioms and VG satisfiability witnesses](/quest/m1/foundations/unify-ffi-axioms/x86-64-aes-vaes-and-vg-satisfiability.md) - dropping `vg_aes_gcm_*_ffi` deletes 3 of its remaining FFI axioms
- [Replace x86_64 AVX-512 AES-GCM and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) - coordinates `VgAesGcmModel.lean` retirement
