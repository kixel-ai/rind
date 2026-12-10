# [S] Ed25519 verification's AVX2 backend earns its ✓

## Goal

`ed25519-verify` and `vrf-edwards25519-verify` earn the ✓ where `HaveAvx2::check_ed25519_verify` selects the port of curve25519-dalek's AVX2 backend: x86_64 CPUs with AVX2 without ADX, AMD family 19h without AVX-512, and Intel Coffee Lake U0. The ristretto255 OPRF rows earn it on Coffee Lake U0, where only its sums run on the port.

## Plan

- Landed: [kixel-ai/rind#1583](https://github.com/kixel-ai/rind/pull/1583) proves the port's multi-scalar multiplication (`proofs/Rind/X86_64/Ed25519Avx2*.lean`, `Ed25519MsmDispatch.lean`) and removes `MsmS2n` from every theorem. It also rewrote `rind/src/low/x86_64/edwards25519_msm_avx2.rs`, so every result measured before it ran unproven code, and `benchmarks/verified.toml` keeps main's CPU sets for these rows (maintainer, 2026-12-08: defer as [kixel-ai/rind#1557](https://github.com/kixel-ai/rind/pull/1557) did, rejected: keeping the ✓ on those results).
- Remains: add `[[verified]]` entries for those CPUs, with the proof strings the ADX entries already carry and `since` naming the commit kixel-ai/rind#1583 landed as on main, which a branch cannot name before it lands. Then turn `admin/bench-report-test`'s `test_avx2_port_has_no_tick_until_measured_since_its_proof` into a test that the ✓ appears for a result measured since that commit and not before it, and re-render with `admin/bench-report render`.
