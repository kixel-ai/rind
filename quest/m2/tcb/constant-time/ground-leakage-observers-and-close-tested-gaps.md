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

[The first PR](https://github.com/kixel-ai/rind/pull/3357) checks Kraken effects and control flow, checks ArmPilot's execution hooks, LD1/ST1/LD2 element traces and PC paths, and tests lost address and branch observations. [OrderReductionCt](/proofs/Rind/Aarch64/OrderReductionCt.lean) proves constant time of the 21- and 30-word AArch64 `bignum_mod_n256` and `bignum_mod_n384` inline blocks with only x0 and x1 public. These checks leave all statuses unchanged.

- Finish the Arm observer against Arm's own Sail output after [#2779](https://github.com/kixel-ai/rind/pull/2779) lands. Carry over the hook, grouped element and missing-event proofs, check execution paths for the other memory instructions, and discharge the public exit condition at each calling boundary. Neither ArmPilot's structural guard nor its cosimulation establishes equivalence to Arm's output.
- On x86_64, finish grounding each routine's actual instructions and linkage against Kraken. The [effect check](/proofs/Rind/X86_64/Kraken/ObserverCheck.lean) covers allowed forms only. Keep unbound VG and RindIsa paths unaudited, including masked operations absent from Kraken.
- Reuse upstream `_SAFE` theorems where available and otherwise prove on the pinned ISA. On x86_64 cover AES-GCM, AES block and AES QUIC header protection, SHA-256 and SHA-512 (coordinate with [SHA-2](/quest/m1/foundations/x86-sha2-kraken/README.md)), `bignum_eq` for X25519 and NIST, both NIST order reductions, non-IFMA Ed25519 signing and HPKE. On AArch64 cover scalar SHA-512 without SHA3 and check the remaining NIST ECDH and ECDSA paths before citing the reduction proofs.
- Both architectures still need RSA signing, ML-DSA key generation including secret rejection sampling, and QUIC ChaCha20 header protection. The latter calls [generic Rust](/rind/src/low/generic/chacha20.rs) on both targets. Check its compiled block independently of the VG stream cipher.
- Verify the full per-target call lists. Keep each operation at its weakest routine. Obtain the [observer audit](/proofs/docs/aarch64-sail.md#waiting) before promotion. Teach `admin/constant_time.py` to validate audited Lean evidence with negative tests for missing routines, incomplete linkage and unaudited observers. Update `benchmarks/constant-time.toml` once the checks pass. Run `just prove lean --changed`, `admin/bench-report check` and `just ci origin/main`.

## Hosts

- linux - Lean proofs, Kraken/Sail replay, and `admin/bench-report check` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Fold constant-time proofs into the end-to-end Lean guarantee](/quest/m2/tcb/constant-time/README.md) - parent CT epic
- [Fold constant-time proofs into end-to-end ✓ classification and theorems](/quest/m2/tcb/constant-time/fold-ct-into-top-level-theorems.md) - Stage 2 folding CT into `✓`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies audited x86_64 semantics for `X86_OBSERVER`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies Sail semantics for AArch64 leakage proofs
