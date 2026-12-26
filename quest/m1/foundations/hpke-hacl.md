# [S] Wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems

## Goal

Published P-256 and X25519 HPKE benchmark rows in `benchmarks/verified.toml` (`hpke-x25519-setup-sender`, `hpke-x25519-setup-recipient`, and any P-256/X25519 HPKE setup or DHKEM theorems) are wired onto domain-scoped theorems grounded in HACL*'s `Spec.Agile.HPKE` (transliterated in `proofs/Rind/HaclHpke.lean` and registered in `admin/foundation-sources.toml` for `transliterated-spec` sign-off), removing only P-256/X25519-specific definitions (such as `deriveX25519`) from `SPECS_AWAITING_GROUNDING` while leaving general multi-KEM definitions listed until [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) signs them, and refreshing `benchmarks/lean-proofs.json`.

Non-goals: signing the remaining non-HACL* short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only), which run independently in [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md), or promoting HPKE rows to `✓` before their other foundations are signed.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems, while allowing `@kixelated` to read and sign the remaining short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only) as `tiny-spec` in [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) (rejected: wiring P-256/X25519 only while waiting on audited upstream sources for P-384/P-521/PQ; leaving [#2609](https://github.com/kixel-ai/rind/issues/2609) unimported).

- `proofs/Rind/HaclHpke.lean` transliterates HACL* `f557259007db9933442dde10aa995c1b00bd3446`'s `specs/Spec.Agile.HPKE.fst` for its exact valid KEM domain (`validKem`: P-256 and X25519 with SHA-256): the key schedule, export, `encap`, `decap` and `derive_key_pair`. `Dhkem256` in `proofs/Rind/Exec/HpkeSpec.lean` is the domain-scoped slice, proven equal to it, and `proofs/Rind/X86_64/HpkeHacl.lean` (copied to aarch64) states encapsulation, decapsulation, key derivation and export-only setup against HACL*'s functions.
- The published rows still pin the general `encap_dh`, `decap_dh`, `sender_result` and `recipient_result`. Pin the per-curve theorems in `benchmarks/verified.toml` instead, adding the setup theorems and witnesses they need (following [aes-modes](/quest/m2/tcb/spec-grounding/aes-modes.md)'s `aesCtr128` pattern).
- **Keep general definitions listed**: `kemSuiteId`, `hpkeSuiteId`, `extractAndExpand`, `transcript`, and `ExportOnly` accept KEMs outside HACL*'s `validKem` (P-384, P-521, post-quantum KEMs). Remove only P-256/X25519-only entries (such as `deriveX25519`) from `SPECS_AWAITING_GROUNDING` here; leave the general definitions listed until [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) signs them, add `admin/foundation-sources.toml` links for the HACL* transliteration, and refresh `benchmarks/lean-proofs.json` with `just prove lean --changed`.

## Related

- [Maintainer signs remaining short HPKE spec definitions](/quest/m1/foundations/hpke-tiny-spec.md) - signs the non-HACL* HPKE definitions (P-384, P-521, PQ KEMs, non-HACL* export-only) in parallel
