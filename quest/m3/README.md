# m3: cold-tier proofs and retiring HOL Light

## Goal

Prove every cold tier (portable, legacy hashes, x86_64/aarch64 without hardware
extensions, and cold-tier post-quantum backends; plus armv7 at `?` until an
audited AArch32 ISA exists) in [verified](/quest/m3/verified/README.md) and port rind's own
HOL Light proofs to Lean on audited ISAs (while keeping local HOL Light replays
for upstream `s2n-bignum` axioms under `✓`).

## Plan

Ranked directly after hot-tier verification (`m1`, `m2`) and ahead of adoption,
CI/release waits, repository layout (`m4`), and performance work (`m5`).
Curve25519 on armv7 and the portable backend runs fiat-crypto's arithmetic,
proven in Lean, and stays `?` until the maintainer signs what the proofs trust.
