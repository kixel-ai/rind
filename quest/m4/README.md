# m4: long-term

## Goal

The long-term work of a complete, fully verified library: every hot tier of
x86_64 and aarch64 proven with vendored VG proofs
([m4/verified](/quest/m4/verified/README.md)), deeper TCB hardening and
binary-level proofs ([m4/tcb](/quest/m4/tcb/README.md)), and the correctness
announcement once hot-tier proofs complete.

## Plan

- `rind-openssl` (OpenSSL 3 provider, originally motivating m4's C ecosystem
  goal on 2026-11-04) and the protocol/PQ primitives (ML-KEM, ML-DSA, SLH-DSA,
  HPKE, Blind RSA, OPRF, FROST, ECVRF, SPAKE2+, OPAQUE) have landed; FIPS 140-3
  moved to [m5](/quest/m5/fips/README.md) on 2026-12-03.
- Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ moved
  NIST-blocked PQ quests (`fn-dsa`, `hqc`) and `hpke-pq` to [m3](/quest/m3/README.md),
  moved `argon2-lockstep-prefetch` to [m2/speed](/quest/m2/speed/README.md), and
  split deeper TCB epics (`sail-lean-aarch64`, `elf-lifting`, `panic-freedom`)
  into [m4/tcb](/quest/m4/tcb/README.md) so
  [correctness-announcement](/quest/m4/correctness-announcement.md) gates on
  hot-tier proof completeness.
