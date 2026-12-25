# [M] Retire ct_compare_bytes axioms and collapse per-family ABI axioms to one per audited ISA

## Goal

1. Replace x86_64 and aarch64's assembly `ct_compare_bytes` with the zero-axiom plain-Rust `ct::opaque` implementation already proven on `portable` ([PR #2659](https://github.com/kixel-ai/rind/pull/2659)), keeping 16-byte AEAD tags on `ct_compare_16`, and delete `proofs/Rind/{X86_64,Aarch64}/Generated/CompareBytes.lean` (unblocking ~30+ hot-tier rows across HMAC, SHA-2, AES-GCM, ChaCha20-Poly1305, ML-KEM-768, X-Wing, and RSA-PSS).
2. Collapse the 42 per-family ABI axioms (`22 aapcs64_call.*` in `proofs/Rind/Aarch64/Abi.lean` + `20 sysv_x86_64_call.*` in `proofs/Rind/X86_64/Abi.lean`) into **one** audited Sail axiom on AArch64 (`aapcs64_call`) and **one** audited Kraken axiom on x86_64 (`sysv_x86_64_call`, plus one quarantined ungrounded x86_64 axiom for AVX-512/VAES/IFMA families until grounded), shrinking the maintainer's ABI axiom signing surface from 42 axioms to 2–3.

Non-goals: changing 16-byte `ct_compare_16` assembly, weakening `#check_spec_boundary` satisfiability checks, or merging ungrounded `RindIsa`/VG x86_64 routines into the audited Kraken axiom.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit):
- ✅ Replace x86_64 and aarch64 `ct_compare_bytes` with plain Rust `ct::opaque` (checked by `ctgrind`, `BINSEC`, and `admin/ct-vartime`) rather than keeping its 10-instruction assembly loop or leaving it on unaudited generated axioms (rejected: chunking the assembly loop to ≤`2^60` bytes for `CallDesc`).
- ✅ Collapse all audited ABI family axioms into one axiom per architecture once their families sit on `CallDesc` and audited ISA semantics (`Sail` on AArch64, `Kraken` on x86_64), keeping only ungrounded x86_64 families separate so they never taint audited `✓` rows (rejected: keeping 42 separate per-family ABI axioms to sign).

**Slice 1 — Retire `ct_compare_bytes` immediately (no prerequisites):**
- Move `rind/src/low/portable/cpu.rs`'s plain-Rust `ct_compare_bytes` (`for (&x, &y) in a.iter().zip(b) { diff = ct::opaque(diff | (x ^ y)); }`, or index loop if cleaner for Aeneas) into shared `rind/src/low/generic/ct_equal.rs` (or call it from `x86_64::cpu` and `aarch64::cpu`), leaving `ct_compare_16` unchanged for 16-byte AEAD tags.
- Reuse [PR #2659](https://github.com/kixel-ai/rind/pull/2659)'s Lean proof over Aeneas's translation on `x86_64` and `aarch64`, deleting `proofs/Rind/{X86_64,Aarch64}/Generated/CompareBytes.lean`, `CompareAsm.lean`'s `ct_compare_bytes` program/proof, their `proofs/allowed-axioms.jsonl` entries, and `admin/ledger` entries.
- Verify constant time on x86_64 and aarch64 via `admin/ctgrind`, `admin/ct-binsec`, and `admin/ct-vartime`, and confirm paired benchmarks for HMAC-SHA256/512, ML-KEM-768 decaps, and RSA-PSS verify stay within `AGENTS.md`'s budget (`ct_compare_bytes` only runs on 20–64 byte digests/hashes, never 16-byte AEAD tags).

**Slice 2 — Collapse AArch64 `aapcs64_call.*` (22 axioms → 1 audited Sail axiom):**
- Once [PR #2779](https://github.com/kixel-ai/rind/pull/2779) (Sail's own Lean output) and [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)'s AArch64 slice move every AArch64 family onto `Aapcs64` `CallDesc` over audited Sail + release words, merge the 22 per-family `aapcs64_call.*` axioms in `proofs/Rind/Aarch64/Abi.lean` into one single `aapcs64_call` axiom (keeping `#check_spec_boundary` satisfiability witnesses from `Aapcs64Proof.lean` and keeping `admin/lean_dependencies.py` checking each call's concrete release words / Sail foundation).
- Delete the retired per-family names from `proofs/allowed-axioms.jsonl` and refresh `admin/ledger` and `admin/foundation-sources.toml`.

**Slice 3 — Collapse x86_64 `sysv_x86_64_call.*` (20 axioms → 1 audited Kraken + 1 quarantined ungrounded):**
- As [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md), and [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) move x86_64 families onto `SysV` `CallDesc` over Kraken, collapse every Kraken-grounded family into one single `sysv_x86_64_call.kraken` axiom, and collapse remaining ungrounded `RindIsa`/VG families (AVX-512/VAES/IFMA) into one single `sysv_x86_64_call.ungrounded` axiom so ungrounded ISA semantics never taint audited Kraken `✓` theorems.
- Retire `sysv_x86_64_call.ungrounded` once its remaining instructions are grounded against Kraken or `s2n-bignum`'s `x86.ml`.

Validate each slice with `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking, `ctgrind`, `ct-binsec`, and `ct-vartime` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - moves remaining bespoke `*Binding.lean` files onto `CallDesc` before collapse
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - retires remaining per-routine VG `*_ffi` and `VaesUpdate` axioms onto `CallDesc`
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures no collapsed ABI constructor is vacuous
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the 2 collapsed audited ABI axioms instead of 42 per-family axioms
