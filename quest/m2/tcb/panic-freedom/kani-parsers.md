# [M] Add supplemental Kani MIR harnesses for hostile-input parsers

## Goal

Add Kani bounded model checking (`cargo kani`) harnesses as supplemental defense-in-depth over `rind/src/high/` hostile-input parsers (ASN.1/DER, PKCS#1, PKCS#8, SEC1, SPKI, HPKE, and public-key/signature loaders), verifying panic-freedom, out-of-bounds absence, and overflow absence directly against compiled Rust MIR (exercising real iterators, slices, `&dyn`, and `Drop` without hand-modeled Aeneas shims) in CI alongside the mandatory unbounded Lean `PanicFree` proofs in [panic-freedom](/quest/m2/tcb/panic-freedom/README.md).

Non-goals: replacing or weakening [panic-freedom](/quest/m2/tcb/panic-freedom/README.md)'s mandatory unbounded Lean `PanicFree` requirement or modifying [expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md) (which remains Lean-only), replacing Aeneas/Lean for algebraic cryptographic correctness proofs, or claiming unbounded-length proofs from bounded Kani unwinding.

## Hosts

- linux - Kani's release bundle, which `nix develop .#kani` pins, ships x86_64 Linux binaries only, and validation runs every harness there and records the wall time

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ adopt Kani (`cargo kani`) as a supplemental MIR-level check on `rind/src/high/` hostile-input parsers alongside mandatory Lean `PanicFree` (leaving [expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md) Lean-only) (rejected: weakening `panic-freedom/README.md` or `expect-guard.md` to substitute bounded Kani harnesses for unbounded Lean theorems; dropping Kani completely).

- **Pin Kani in `flake.nix` and wire a CI job:**
  - Add a pinned `kani` devShell in `flake.nix` and a nightly / path-scoped CI job on `rind/src/high/**` running `cargo kani` over `#[cfg(kani)]` harnesses in `rind`.
- **Write Kani harnesses for `rind/src/high/` parsers:**
  - Cover `rind/src/high/asn1/` (DER reader, OID/integer/bitstring/sequence decoding), `pkcs1`, `pkcs8`, `sec1`, `spki`, and public-key/signature/ciphertext loaders (`rsa`, `ecdsa`, `ed25519`, `ed448`, `agreement`, `hpke`).
  - For each parser, feed symbolic byte slices `kani::any()` up to documented/practical unwinding bounds, checking zero panics, zero arithmetic overflows, and zero out-of-bounds indexing directly on real Rust MIR (covering code paths Aeneas currently hand-models).
- **Negative self-test:**
  - Include a test harness or verification script confirming Kani catches an injected out-of-bounds slice or integer overflow panic in a parser.
- **Validation:** run every Kani harness cleanly in `nix develop .#kani`, record total verification wall time, and update `proofs/README.md` and `docs/audit/overview.md` to document Kani as supplemental MIR defense-in-depth alongside Lean `PanicFree`.

## Related

- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - parent panic-freedom epic (mandatory unbounded Lean goal unchanged)
- [Prove panic freedom for parsers and entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - mandatory Lean parser panic-freedom proofs
