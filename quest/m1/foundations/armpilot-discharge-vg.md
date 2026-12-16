# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

- Audit `proofs/verified-garbage/Cosim/aarch64-inventory.txt` against `ArmPilot/Scope.lean` to list every remaining unmarked AArch64 instruction form used by Rind's hot-tier routines (AES-GCM, ChaCha20-Poly1305, ML-KEM, ML-DSA, P-256, P-384, SHA-256, SHA-512, PBKDF2, RSA Montgomery).
- Where helpful for AArch64 AES and SHA-512 crypto instructions, cross-check decoding and instruction semantics against [`leanprover/LNSym`](https://github.com/leanprover/LNSym) (`Arm/Decode.lean`, `Crypto_aes.lean`, `Crypto_two_reg_sha512.lean`, `Crypto_three_reg_sha512.lean`) alongside `sail-arm`.
- Prove single-instruction EL0 Sail refinement in `ArmPilot` for each remaining form (extending the Sail slice via `admin/import-sail` where needed, such as SVE2 `xar` or missing NEON/crypto forms).
- Compose the instruction-level refinement into a routine-level lifting theorem (`SailExec` ← `VG.AArch64.exec` / `RindIsa.AArch64.exec`) under explicit, minimal EL0 memory/ABI assumptions, and wire the routine contracts through it so VG's AArch64 ISA is purely an untrusted intermediate proof layer.
- Update `proofs/README.md` and the compiled foundation classifier so Sail-refined AArch64 routines no longer depend on VG's ISA as an unaudited foundation.

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
- [Classify proof marks from compiled Lean dependency manifests](/quest/m1/foundations/kernel-mark-classifier.md) - recognizes Sail-refined routines as resting on Arm ASL
