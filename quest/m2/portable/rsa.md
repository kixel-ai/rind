# [M] Prove portable RSA verification, signing, and OAEP end to end

## Goal

Compose `proofs/Rind/Portable/`'s already-proven 64-bit-limb portable Montgomery multiplication and SHA-256 verification proofs into full end-to-end `portable` RSA-2048/4096 PKCS#1 v1.5 and PSS verification/signing and RSA-OAEP proofs (`RsaLoad`, `RsaApi`, `RsaPrivate`, `RsaSign`, `OaepApi`, `OaepLoad`), registering `arch = "portable"` `✓` rows in `benchmarks/verified/rsa.toml` and closing the blank `RSA` `portable` cell in `ALGORITHMS.md`.

Non-goals: proving `RsaGenerate` (blocked by upstream Aeneas limitations tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)), proving 32-bit `limb32` portable RSA separately before 64-bit `portable` RSA is complete, or duplicating hot-tier x86_64/aarch64 RSA proofs.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ finish `portable` RSA proofs by building directly on `Rind/Portable`'s existing Montgomery multiplication and signature-verification proofs (`ALGORITHMS.md`) so the single `portable` backend covers RSA alongside TLS/PQ.

- Wait for [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) (`#3171`, `rsa-public-key-floor-and-pss-any-salt`, and `fix-rsa-prime-floor-and-multiprime-der`) so `portable` RSA loaders and proofs match the frozen 2048-bit / symmetric 1024-bit prime floor APIs.
- Reuse the shared `RsaLoad`, `RsaPrivKey`, `RsaExp`, `RsaPrivate`, `RsaSign`, `RsaApi`, `OaepApi`, and `OaepLoad` proof modules via `admin/lean-copies` over `low::portable`'s Montgomery product, `safegcd` modular inversion (or portable Montgomery precomputation), and `portable` SHA-2.
- Witness all new theorems in `proofs/Rind/Portable/Checks/RsaWitnesses.lean`, register `arch = "portable"` entries in `benchmarks/verified/rsa.toml`, refresh `ALGORITHMS.md` via `admin/audit fix`, and verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Verify rind's pre-1-0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - freezes `0.6.0` RSA floor and OID policies before adding `portable` RSA proofs

## Related

- [Prove the single pure-Rust portable backend (64-bit limbs) end to end](/quest/m2/portable/README.md) - parent `portable` verification epic
- [Prove remaining hot-tier HPKE suites and x86_64 RSA-OAEP / RSA-3072/4096](/quest/m2/verified/hot-tier-hpke-and-x86-rsa-oaep.md) - hot-tier RSA sibling
