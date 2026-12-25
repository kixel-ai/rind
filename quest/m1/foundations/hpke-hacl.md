# [S] Wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems

## Goal

Published P-256 and X25519 HPKE benchmark rows in `benchmarks/verified.toml` (`hpke-x25519-setup-sender`, `hpke-x25519-setup-recipient`, and any P-256/X25519 HPKE setup or DHKEM theorems) are wired onto domain-scoped theorems grounded in HACL*'s `Spec.Agile.HPKE` (extending `proofs/Rind/HaclHpke.lean` with DHKEM/`DeriveKeyPair` as needed, with the transliteration registered in `admin/foundation-sources.toml` for `transliterated-spec` sign-off), removing only P-256/X25519-specific definitions (such as `deriveX25519`) from `SPECS_AWAITING_GROUNDING` while leaving general multi-KEM definitions listed until [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) signs them, and refreshing `benchmarks/lean-proofs.json`.

Non-goals: signing the remaining non-HACL* short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only), which run independently in [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md), or promoting HPKE rows to `✓` before their other foundations are signed.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems after [rind#2749](https://github.com/kixel-ai/rind/pull/2749) settles, while allowing `@kixelated` to read and sign the remaining short HPKE definitions (P-384, P-521, post-quantum KEMs, non-HACL* export-only) as `tiny-spec` in [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) (rejected: wiring P-256/X25519 only while waiting on audited upstream sources for P-384/P-521/PQ; leaving [#2609](https://github.com/kixel-ai/rind/issues/2609) unimported).

- `proofs/Rind/HaclHpke.lean` on `main` already transliterates the key-schedule part of HACL* `f557259007db9933442dde10aa995c1b00bd3446`'s `specs/Spec.Agile.HPKE.fst` (including `extractAndExpand`, both suite IDs, the key schedule, export, and `Aead.exportOnly` via `keyScheduleEnd_eq`) for HACL*'s exact valid KEM domain (`validKem`: P-256 and X25519 with SHA-256). Only DHKEM/`DeriveKeyPair` and wiring the published rows remain outside that module.
- [rind#2749](https://github.com/kixel-ai/rind/pull/2749) (`proof/ground-hpke-dhkem`, outside contributor draft PR by `steelhead99x`, `read` permission, no security pass yet) proves P-256 and X25519 DHKEM equal to HACL*'s `Spec.Agile.HPKE` and removes only `scalarValue`, leaving published HPKE rows on the general definitions.
- **If [rind#2749](https://github.com/kixel-ai/rind/pull/2749) lands** (after maintainer takeover and security pass): build on `proofs/Rind/HaclHpke.lean` and its DHKEM/`DeriveKeyPair` equivalence theorems to introduce domain-scoped definitions for HACL*'s valid P-256/X25519 domain (following [aes-modes](/quest/m2/tcb/spec-grounding/aes-modes.md)'s `aesCtr128` pattern) and wire the published P-256 and X25519 HPKE theorems in `benchmarks/verified.toml` (`HpkeSetup`/`HpkeConstructors`) onto them.
- **If [rind#2749](https://github.com/kixel-ai/rind/pull/2749) is dropped or closed**: extend `proofs/Rind/HaclHpke.lean` with DHKEM/`DeriveKeyPair` from HACL*'s pinned commit `f557259007db9933442dde10aa995c1b00bd3446` (do not re-transliterate the key schedule already proven there), prove Rind's P-256 and X25519 DHKEM/`DeriveKeyPair` definitions equal to it in Lean, and wire the published rows onto the domain-scoped definitions in the same PR.
- **Keep general definitions listed**: `kemSuiteId`, `hpkeSuiteId`, `extractAndExpand`, `transcript`, and `ExportOnly` accept KEMs outside HACL*'s `validKem` (P-384, P-521, post-quantum KEMs). Remove only P-256/X25519-only entries (such as `deriveX25519`) from `SPECS_AWAITING_GROUNDING` here; leave the general definitions listed until [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) signs them, add `admin/foundation-sources.toml` links for the HACL* transliteration, and refresh `benchmarks/lean-proofs.json` with `just prove lean --changed`.

## Waiting

- steelhead99x: [rind#2749](https://github.com/kixel-ai/rind/pull/2749) (outside contributor draft PR, `read` permission, no security pass yet) settles—either passes security review and lands via takeover, or is closed/dropped so this quest proceeds directly by extending `proofs/Rind/HaclHpke.lean`. Check: `gh pr view 2749 --repo kixel-ai/rind --json state,isDraft`.

## Closes

- [#2609](https://github.com/kixel-ai/rind/issues/2609)

## Related

- [Maintainer signs remaining short HPKE spec definitions](/quest/m1/foundations/hpke-tiny-spec.md) - signs the non-HACL* HPKE definitions (P-384, P-521, PQ KEMs, non-HACL* export-only) in parallel without waiting on `#2749`
