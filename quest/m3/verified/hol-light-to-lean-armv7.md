# [XL] rind's armv7 HOL Light proofs are ported to Lean on an audited AArch32 ISA

## Goal

Once a publicly maintained, audited Lean AArch32 ISA foundation (such as Arm ASL via `asl_to_sail`) exists, every armv7 proof in `proofs/hol-light/armv7/` (~36,400 lines as of 2026-12-10) is ported to a Lean theorem grounded on that audited AArch32 ISA, functional correctness and leakage contracts alike, about the bytes rind's build emits—retiring `hol-light-armv7`, `admin/prove cosim`'s AArch32 leg, and the fork's unaudited `thirdparty/s2n-bignum/aarch32/` model (keeping `admin/prove hol-light` for local replay of upstream `s2n-bignum` `✓` axioms per [rerun-upstream-hol-proofs](/quest/m1/foundations/rerun-upstream-hol-proofs.md)).

## Plan

Split from [hol-light-to-lean](/quest/m3/verified/hol-light-to-lean/README.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit).

Decided 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ park armv7 Lean porting until an audited AArch32 ISA foundation (`asl_to_sail`) exists rather than porting ~36,400 lines onto VG's unaudited ARMv7 Lean model (which would trade one unaudited ISA for another and still earn only `?`), and keep `admin/prove hol-light` for local replay of upstream `s2n-bignum` HOL Light axioms under `✓` (rejected: porting onto VG's unaudited ARMv7 model; dropping this quest outright).

- Ground armv7 Lean assembly proofs on an audited AArch32 ISA foundation (`asl_to_sail`), binding wrappers via a generic `Aapcs32` `CallDesc` descriptor with `#check_spec_boundary` satisfiability witnesses rather than bespoke `*Binding.lean` files.
- Split this quest into per-family children once an audited AArch32 ISA foundation is available (AES/vpaes/bsaes, GHASH, SHA-1/SHA-2, ChaCha20/Poly1305, X25519/curves, Keccak, RSA Montgomery).
- Retire `hol-light-armv7`, `admin/prove cosim`'s AArch32 checks, `thirdparty/s2n-bignum/aarch32/`, and `common/chacha20poly1305.ml` (loaded by `proofs/hol-light/armv7/chacha_armv4.ml`) once no proof rests on Rind's AArch32 HOL Light files. Keep `admin/prove hol-light`, `admin/prove bytes`, and `admin/hol-axioms` for local proof replay of upstream `s2n-bignum` theorems under `✓`.

## Waiting

- Upstream: a publicly maintained, audited Lean AArch32 ISA foundation (such as Arm ASL via `asl_to_sail`) exists to replace Rind's unaudited AArch32 HOL Light model without introducing another unaudited custom ISA.

## Related

- [armv7 is proven](/quest/m3/verified-armv7/README.md) - armv7 cold-tier proofs (`?` until an audited AArch32 ISA exists)
- [rind's x86_64 and aarch64 HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean/README.md) - ports x86_64 and aarch64 HOL Light proofs onto `ArmPilot`/Sail and `AeneasVerif/kraken`
- [Rerun upstream HOL Light proofs for every HOL axiom under ✓](/quest/m1/foundations/rerun-upstream-hol-proofs.md) - keeps `admin/prove hol-light` active for upstream `✓` axioms
