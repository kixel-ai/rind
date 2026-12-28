# [M] Release rind-dimpl for dimpl 0.10

## Goal

Match the provider API in dimpl 0.10.0, including provider-generated certificates and secure randomness, and release rind-dimpl 0.10.0. Keep DTLS 1.3 certificate curve checking.

## Plan

- Move both dependencies together after the seven-day cooldown from December 23. Compare the shipped providers, cover X25519MLKEM768 and the changed SRTP configuration in handshake tests, and document any unsupported operations. Run the adapter API diff, feature matrix, zeroing and provider tests.
- The published 0.10.0 `SignatureVerifier` still only requires `verify_signature`. Keep the `_crypto-common` workaround in UPSTREAM.md and the mismatched-scheme rejection test until [dimpl#209](https://github.com/algesten/dimpl/pull/209) ships.

- Update rind-str0m's path requirement on rind-dimpl, its direct dimpl and str0m dependencies, the str0m provider oracle and fuzz/Cargo.toml in the same PR. Match rind-str0m's version to the compatible str0m release. Test both providers and the dimpl fuzz target together. A 0.10 provider cannot be passed to the 0.9 configuration in str0m 0.26.

## Waiting

- algesten/str0m: Wait for a published str0m release whose DTLS stack accepts dimpl 0.10. Check the [crate index](https://index.crates.io/st/r0/str0m) and confirm str0m and str0m-proto resolve to the same dimpl 0.10 as rind-dimpl with cargo tree.

## Scheduled

- 2026-12-30 - seven days after dimpl 0.10.0
