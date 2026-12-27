# Every cold tier is proven

## Goal

Every operation rind exports is proven on the tiers few machines run: legacy hashes, portable backends, and x86_64 and aarch64 without AES or SHA hardware earn `benchmarks/verified.toml`'s strict ✓ once grounded on audited foundations (armv7 stays `?` on Rind's frozen, unaudited AArch32 HOL Light model with no new AArch32 HOL Light expansion until an audited Lean AArch32 ISA such as `asl_to_sail` exists, and [rind#2579](https://github.com/kixel-ai/rind/issues/2579) lists its rows with no entry yet).

## Plan

Moved from [the verified epic](/quest/m2/verified/README.md) with the maintainer on 2026-11-09, so the hot tiers' proofs rank ahead of these. That epic's rules hold here: prove the code rind runs under [the composition rule](/quest/m2/verified/README.md#composition-rule). New assembly proofs go in Lean using audited `AeneasVerif/kraken` on x86_64 and `ArmPilot` on AArch64. Ungrounded VG models cannot earn `✓`, and proofs over `ArmPilot` earn at most `?` until [the three conditions](/proofs/docs/aarch64-sail.md#the-aarch64-sail-pilot) hold. Rind's own HOL Light proofs [are ported](/quest/m3/verified/hol-light-to-lean/README.md) while keeping local HOL Light replays for upstream `✓` axioms.

Follow the source-selection, TCB-minimization, and proof-preservation rules in [AGENTS.md](/AGENTS.md#required). Where these tiers still run unproven code, prove it here.

Decided 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ unlink `m3/verified/` from requiring armv7 coverage so non-armv7 cold-tier proofs and x86_64/aarch64 HOL Light porting are not blocked behind armv7 work (rejected: keep `m3/verified/` blocked behind armv7). BAIF's vendored `curve25519-dalek` proofs are gone: rind proves armv7's and the portable backend's X25519 and Ed25519 itself, over fiat-crypto, at `?` until the maintainer signs what those proofs trust.
