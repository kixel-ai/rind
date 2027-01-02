# [M] Ground leakage observers and close hot-tier tested-only constant-time gaps

## Goal

Move hot-tier `x86_64` and `aarch64` secret-handling assembly routines in `benchmarks/constant-time.toml` off `tested` and `unaudited` onto audited, Lean-checked constant-time theorems (`status = "proven"`):

1. **Ground the assembly leakage observers:** Audit and ground `proofs/Foundations/Isa/Observer.lean` (`X86_OBSERVER` in `admin/lean_foundations.py:216`) against `AeneasVerif/kraken` (address- and branch-trace leakage + variable-time instruction exclusions such as `div`/`idiv`/FP) and ground AArch64's Sail leakage observer against Arm's Sail output (`#2779`), documenting any residual hardware microarchitectural assumptions (DIT/MCDT) transparently so existing Lean CT proofs (`MlDsaCt`, `ChaCha20Poly1305Asm`, `Sha256HwAsm`, `Vg*Ct`, etc.) graduate out of `unaudited`.
2. **Close `status = "tested"` hot-tier assembly gaps in `benchmarks/constant-time.toml`:** Prove assembly constant-time theorems (no secret-dependent branch, memory address, or variable-time instruction) for the hot-tier routines that currently lack any CT proof:
   - `x86_64`: AES-GCM / AES block / QUIC HP, ChaCha20 QUIC HP (`quic-header-protection/chacha20`), SHA-256/SHA-512 (alongside [x86-sha2-kraken](/quest/m1/foundations/x86-sha2-kraken/README.md)), `bignum_eq` (X25519/NIST), `bignum_mod_n256`/`bignum_mod_n384` (NIST ECDH/ECDSA), Ed25519 non-IFMA signing, RSA signing, ML-DSA key generation (`mldsa*-keygen`), and HPKE.
   - `aarch64`: NIST `bignum_mod_n256`/`bignum_mod_n384`, ChaCha20 QUIC HP, RSA signing, ML-DSA key generation (`mldsa*-keygen`), and `!sha3` scalar SHA-512 where hot tiers reach it.
3. **Keep empirical/symbolic harnesses as defense-in-depth:** Keep `admin/ct-binsec`, `admin/ctgrind`, `admin/ct-vartime`, and `admin/ct-sde`/`ct-qemu` running on the Rust glue and release binaries until `fold-ct-into-top-level-theorems` settles the end-to-end boundary.

Non-goals: dropping `admin/ct-binsec`/`ctgrind`/`ct-vartime` before folding CT end-to-end, or folding CT into `benchmarks/verified/`'s `✓` badge yet (owned by [fold-ct-into-top-level-theorems](/quest/m2/tcb/constant-time/fold-ct-into-top-level-theorems.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ split grounding the leakage observers + closing `tested`-only hot-tier assembly CT gaps from folding CT into top-level `✓` classification so each lands as a focused `[M]` step.

- Start by auditing `proofs/Foundations/Isa/Observer.lean` (`X86_OBSERVER`) and AArch64's Sail observer against Kraken and Sail's instruction semantics (`#2779`), verifying every memory-accessing, branching, and variable-time opcode emits the required observation event (with negative tests proving an omitted memory-address or branch observation is caught).
- Prove CT theorems for the remaining `status = "tested"` hot-tier routines (reusing `s2n-bignum`'s `_SAFE` theorems where upstream adds them and proving Rind-owned/copied assembly directly in Lean on Kraken/Sail).
- Update `benchmarks/constant-time.toml` and verify with `just prove lean --changed`, `admin/bench-report check`, and `just ci`.

## Hosts

- linux - Lean proofs, Kraken/Sail replay, and `admin/bench-report check` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Fold constant-time proofs into the end-to-end Lean guarantee](/quest/m2/tcb/constant-time/README.md) - parent CT epic
- [Fold constant-time proofs into end-to-end ✓ classification and theorems](/quest/m2/tcb/constant-time/fold-ct-into-top-level-theorems.md) - Stage 2 folding CT into `✓`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies audited x86_64 semantics for `X86_OBSERVER`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies Sail semantics for AArch64 leakage proofs
