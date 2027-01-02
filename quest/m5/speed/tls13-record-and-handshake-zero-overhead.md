# [M] Drive rind-rustls TLS 1.3 handshake allocations and record glue overhead toward zero

## Goal

Eliminate avoidable `rind-rustls` and `rind` allocations, copies and dispatch on TLS 1.3 handshakes and record protection. Show what remains required by rustls 0.23, its provider traits and the harness. Preserve the exact upstream API per the [adapter rule](/AGENTS.md), key wiping and verification requirements. Leave 0.24 `seal_copy` to [its own quest](/quest/m4/rind-rustls-0.24.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ measure provider overhead against the aws-lc-rs control. Primitive benchmark leads alone cannot settle this question. Keep rustls and harness costs separate.

- [The allocation test](/rind-rustls/tests/allocations.rs) pins the minimum of 32 warmed full handshakes across both peers, including tickets, less `mlkem768()`. For ECDSA P-256 that difference is 198 on x86_64 with `tls12` enabled. ML-KEM allocations vary by CPU. RSA is outside the pin.
- [The record harness](/rind-bench/benches/rustls.rs) times single 64 B, 256 B and 1 KB records and 64 × 16,384 B per bulk transfer. Each record is sealed and opened. [Reported](/docs/benchmarks.md) 1 MB AES-128-GCM times on `fedora` are 112.55 µs for rind and 124.14 µs for aws-lc-rs. Subtracting 64 times the raw seal-plus-open rows yields roughly 51 and 50 µs respectively. Different framing, AAD, buffering and measurement noise make this an estimate. The provider's avoidable share is unknown.

1. Profile full and resumed handshakes, single records and bulk transfers on `fedora` and `azure-x64`. Use an external allocation profiler or allocation-free tracing to avoid allocator recursion. Attribute allocations, copied bytes and cycles to `rind`, `rind-rustls`, rustls and the harness. Use `perf` and same-size, same-clock provider controls. Match TLS framing and AAD in primitive controls, and isolate one full record when measuring 16 KB overhead.
2. Inspect measured costs in signing, verification, key exchange, HMAC, ticket handling and [record encryption and decryption](/rind-rustls/src/aead.rs). Check emitted code before attributing overhead to `&[&aad]`. Remove redundant allocations and copies within the existing API. Preserve required buffering and secret wipes. Change bulk handling only for a demonstrated provider cost.
3. Lower affected `EXPECTED` entries for savings counted by the test. For ML-KEM savings add a separate regression check keyed to the measured backend/CPU path, covering each variant independently. Keep subtracting `mlkem768()` from the handshake pin. Run `cargo test -p rind-rustls` including allocation and parity tests, `just prove lean --changed` for core changes, and `just ci`.
4. Report the attribution, required lower bounds and before/after counts. Use at least five alternating paired `swole` runs for repeatability on both x86 hosts and `azure-arm` or `mini`. Record handshake, record and bulk times, retaining only measured gains. If no avoidable overhead remains, document the evidence.

## Hosts

- linux - profile allocations and cycles on both x86 hosts
- x86_64 - check pinned handshake counts
- aarch64 - validate cross-platform performance

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - parent hardware-roofline epic
- [rind-rustls supports rustls 0.24](/quest/m4/rind-rustls-0.24.md) - owns `rustls` 0.24 out-of-place `seal_copy` record sealing cutover
- [Seal scattered AES-GCM messages in rind-aws-lc-rs without a heap copy](/quest/m5/speed/seal-scattered-aes-gcm.md) - companion zero-copy scatter sealing in `rind-aws-lc-rs`
