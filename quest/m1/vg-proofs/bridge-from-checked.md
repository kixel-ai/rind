# [L] Generate VG's functional FFI bridges from checked theorems

## Goal

Derive every functional claim in `proofs/Rind/<Arch>/Vg*.lean` and `X86_64/AvxIfmaCurve25519.lean` from a mechanically generated FFI bridge to the checked VG contract. Preserve the downstream `@[step]` lemmas and cover any VG restatements added before this lands. Reject every hand-written VG axiom outside `proofs/Rind/<Arch>/Generated/`.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`) to bridge directly from checked vendored theorems. [The first slice](https://github.com/kixel-ai/rind/pull/2011) proved the leakage claims directly and bound each checked program to the list printed for `admin/vg-bytes`. Keep `Vg*Ct.lean` free of axioms and the standalone printer free of Mathlib.

- Follow the [Lean assembly generator](/proofs/README.md#trust-base). In the parent Lean environment read the `rind.vg.Source` terms from `Rind/VgAudit/` and `Rind/VgAvxIfma.lean`. These supply the exact program, contract and proof for each registration, internal SHA-512 and RSA variant, and VEX routine. Generate only the opaque leaf FFI axioms under `Generated/Vg*.lean`, checking register and pointer bindings against the Rust calls.
- Cover direct `vg::*` calls, `asm_call!`, the `init: Init` function pointer in `hmac_vg.rs` and naked jumps in `rsa_ifma.rs`. Check every dispatch choice for `Encaps::{encaps,check_ek}`, `P256::{ecdh,verify}`, `p384_vg::MulBase::public_key`, `Pbkdf2::derive` and `IfmaCrt::crt`.
- Separate quote-checked Rust state and glue from those leaf calls for `LazyVgKey::get` on both architectures, `IfmaCrt::crt`, `hmac_vg::{sha384,sha512}` and `aes_ctr::vg_ctr128`. Prove the existing statements from the generated axioms and spec bridges, including `avx_ifma_x25519_spec` and `avx_ifma_ed25519_verify_spec`.
- Move the functional axioms to the generated group in `admin/ledger` and update the architecture axiom and witness pins. Check generated files by header in `admin/prove lean`, include all generator and test inputs in its result key and in `.github/workflows/prove.yml` push paths, and test rejection of hand-edited output and hand-written VG axioms. Keep the missing and swapped program tests.
- Retain root coverage and `UNCOVERED` in `admin/vg-binding`. Retire superseded citation checks, first making `admin/import-vg-models`'s `proof_roots()` independent of `admin/vg-citations.toml`.

## Related

- [Remaining pyca/verified-garbage wrappers gain BINSEC regions](/quest/m2/tcb/leakage-contracts-remaining.md) - the Rust around the routines whose leakage theorems are direct
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - sibling epic for non-VG sources
