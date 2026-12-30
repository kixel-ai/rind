# [M] Drop already-measured <20% x86_64 VG routines and proofs

## Goal

Drop the x86_64 `pyca/verified-garbage` routines already measured below `AGENTS.md`'s 20% threshold on Ryzen 9 9950X / [PR #2720](https://github.com/kixel-ai/rind/pull/2720) ([prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md))—P-256 stored ECDH (`16.69%`, deleting `vg_p256_ecdh_ffi`), and RSA ADX precompute on verify (`8.17–19.55%`, checking SPKI load's `131.9%` exception separately)—along with their `.byte` files, dispatch branches, FFI axioms, hand models, and all newly unreachable `VerifiedGarbage/` modules.

Non-goals: x86_64 VG AES-GCM (removed in [PR #3080](https://github.com/kixel-ai/rind/pull/3080)), dropping kept `>20%` x86_64 VG routines (AVX-512 IFMA X25519/Ed25519/RSA/ChaCha20-Poly1305, P-384 ECDSA, P-256 IFMA verify/keygen, x86_64 ML-KEM-768, VAES AES-CTR), measuring unmeasured x86_64 routines (owned by [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md)), or changing AArch64 VG routines (completed in [PR #3176](https://github.com/kixel-ai/rind/pull/3176)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`, see [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)): ✅ apply `AGENTS.md`'s 20% bar on published `docs/benchmarks.md` rows and drop every unaudited VG routine whose audited fallback stays within 20%.

1. **Remove `<20%` x86_64 VG dispatch, `.byte` files, hand models, and axioms:**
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
