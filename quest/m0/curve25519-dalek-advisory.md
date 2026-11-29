# [XS] cargo deny passes RUSTSEC-2026-0620

## Goal

`just ci`'s deny module passes again on `main`: RUSTSEC-2026-0620, published 2026-11-29 against `curve25519-dalek` 1.1.0 to 5.0.0's AVX-512 backend, no longer fails it.

## Plan

- `Cargo.lock` holds `curve25519-dalek` 5.0.0, which rind itself uses, and 4.1.3, which comes only through `akd_core`, a dependency of the fuzzer and of rind's dev-dependencies.
- Take 5.1.0, the fixed release, for the 5.x copy (`cargo update -p curve25519-dalek@5.0.0`), with whatever `cargo vet` asks for the new version.
- 4.x has no fixed release. Ignore the advisory for 4.1.3 in `deny.toml` with a reason, as its other ignores give one: the affected backend needs nightly and an AVX-512 IFMA CPU at runtime, and only the fuzzer's and the tests' `akd_core` builds it.
