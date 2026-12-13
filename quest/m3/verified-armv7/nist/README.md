# armv7's NIST curves are proven

## Goal

P-256, P-384, and P-521 key agreement and ECDSA earn the ✓ on every armv7 CPU tier. Check the final coverage against `benchmarks/verified.toml`, including key loading and DER signatures.

## Plan

Decided 2026-12-12 (maintainer, /quest-run): adopt quest advise's revisions (one PR per curve in increasing size, a separate Aeneas family, checked fiat-crypto imports, and proofs of the actual 32-bit low and mid paths). Rejected one combined proof, growing the shared armv7 translation, relying on unquoted axioms, and replacing rind's faster Montgomery products with fiat-crypto's.

- Extend `Armv7.Nist` in `admin/prove`. Use the contract shapes in `Aarch64/S2nNist.lean` to reuse the shared group, table, key, agreement, and signature proofs. Prove those contracts for the translated Rust, including the input bounds each call needs. No assembly axiom from another target applies.
- Follow [the fiat-crypto import rule](/quest/m2/verified/axiom-generation/README.md). Prove rind's arithmetic and order dispatch directly. Include equality, borrow propagation, coordinate packing, inversion, table selection, and the exceptional cases of point addition.
- Replace unsupported iterator adapters and capturing closures with indexed Rust where extraction needs it. Check the affected targets with differential tests, `admin/ctgrind` and `admin/ct-vartime`. Compare armv7 release code generation and benchmarks against the base and aws-lc-rs, retaining the `umaal` carry chains.
- Pin the API theorems and audit their axioms. Award only the completed curve's rows, with `since` set to the first main commit running the proven code where it changed.

## Related

- [Split the armv7 translation](/quest/m0/proof-speed/split-armv7-translation.md) - isolate the other families too
