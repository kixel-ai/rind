# [M] Collapse per-family ABI axioms to one per audited ISA

## Goal

Collapse the 42 per-family ABI axioms (`22 aapcs64_call.*` in `proofs/Rind/Aarch64/Abi/<Family>.lean` + `20 sysv_x86_64_call.*` in `proofs/Rind/X86_64/Abi/<Family>.lean`) into **one** audited Sail axiom on AArch64 (`aapcs64_call`) and **one** audited Kraken axiom on x86_64 (`sysv_x86_64_call`, plus one quarantined ungrounded x86_64 axiom for AVX-512/VAES/IFMA families until grounded), shrinking the maintainer's ABI axiom signing surface from 42 axioms to 2–3.

Non-goals: changing 16-byte `ct_compare_16` assembly, weakening `#check_spec_boundary` satisfiability checks, or merging ungrounded `RindIsa`/VG x86_64 routines into the audited Kraken axiom.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit):
- ✅ Collapse all audited ABI family axioms into one axiom per architecture once their families sit on `CallDesc` and audited ISA semantics (`Sail` on AArch64, `Kraken` on x86_64), keeping only ungrounded x86_64 families separate so they never taint audited `✓` rows (rejected: keeping 42 separate per-family ABI axioms to sign).

`ct_compare_bytes` is already plain Rust on every target but armv7, with no axiom of its own ([PR #2830](https://github.com/kixel-ai/rind/pull/2830)). What remains:

**Slice 1 — Collapse AArch64 `aapcs64_call.*` (22 axioms → 1 audited Sail axiom):**
- Once [PR #2779](https://github.com/kixel-ai/rind/pull/2779) (Sail's own Lean output) and [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)'s AArch64 slice move every AArch64 family onto `Aapcs64` `CallDesc` over audited Sail + release words, merge the 22 per-family `aapcs64_call.*` axioms in `proofs/Rind/Aarch64/Abi/<Family>.lean` into one single `aapcs64_call` axiom (keeping `#check_spec_boundary` satisfiability witnesses from `Aapcs64Possible.lean` and keeping `admin/lean_dependencies.py` checking each call's concrete release words / Sail foundation).
- Delete the retired per-family names from `proofs/allowed-axioms.jsonl` and refresh `admin/ledger` and `admin/foundation-sources.toml`.

**Slice 2 — Collapse x86_64 `sysv_x86_64_call.*` (20 axioms → 1 audited Kraken + 1 quarantined ungrounded):**
- As [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md), and [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) move x86_64 families onto `SysV` `CallDesc` over Kraken, collapse every Kraken-grounded family into one single `sysv_x86_64_call.kraken` axiom, and collapse remaining ungrounded `RindIsa`/VG families (AVX-512/VAES/IFMA) into one single `sysv_x86_64_call.ungrounded` axiom so ungrounded ISA semantics never taint audited Kraken `✓` theorems.
- Retire `sysv_x86_64_call.ungrounded` once its remaining instructions are grounded against Kraken or `s2n-bignum`'s `x86.ml`.

Validate each slice with `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Required

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - moves remaining bespoke `*Binding.lean` files onto `CallDesc` before collapse
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - retires remaining per-routine VG `*_ffi` and `VaesUpdate` axioms onto `CallDesc`

## Related

- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures no collapsed ABI constructor is vacuous
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the 2 collapsed audited ABI axioms instead of 42 per-family axioms
