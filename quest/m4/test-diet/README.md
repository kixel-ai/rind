# Cut redundant, vendored, and brittle test LoC without losing crypto or API parity signal

## Goal

Remove ~42,000–46,000 lines of redundant, vendored, brittle, and cosmetic test code across `rind-aws-lc-rs`, `rind-ring`, `rind`, `rind-tests`, and `admin/*-test` while preserving or strengthening differential API parity, browser-wasm tests, Wycheproof/ACVP/SHA-1 CAVP/crosscheck coverage, secret redaction, constant-time markers, and foundation-audit invariants.

Non-goals: weakening Lean proofs, Wycheproof/ACVP/SHA-1 CAVP/differential oracles, zeroing/heap-scratch/secret-marking tests, browser-wasm tests, or `admin/ct-vartime-test`; changing public Rust or adapter APIs.

## Plan

All children except `prune-admin-self-tests` require [drop-testing-mirror](/quest/m0/ci-diet/drop-testing-mirror.md); once that lands, all three run in parallel.
