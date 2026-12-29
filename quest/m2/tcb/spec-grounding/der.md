# [M] Spike macro-free ASN.1/DER core and ground Rind.Der in an audited X.690 spec

## Goal

Replace `rind/src/high/asn1.rs`'s Graviola macro DSL (`asn1_struct!`, `asn1_enum!`, `Type<'a>` trait, mutable `Parser`) for `spki.rs` and `pkcs8.rs` (piloted on X25519 and Ed25519 key loading/encoding) with a tiny, macro-free, pure-slice DER TLV cursor (`read_tlv`, `read_seq`, `read_oid`, `read_int`, `read_bit_string`, `read_octet_string`), confirm Charon/Aeneas translates the decode and encode paths cleanly with **zero** `Rind.Der.FunsExternal` stand-ins, and mechanically ground its X.690 DER rules against a publicly maintained upstream formalization with named human reviewers while keeping `Rind.Der` `UNSIGNABLE` in `admin/lean_foundations.py`. Document the audited upstream foundation chosen, before/after Rust and Lean LOC, and the rollout plan to migrate `sec1.rs`, `pkcs1.rs`, and ECDSA DER signatures so `Rind.Der.{Oid,Keys,EcdsaSig}` leave `SPECS_AWAITING_GROUNDING` and the 2026-12-23 `Rind.Der.FunsExternal` carve-out retires.

Non-goals: relaxing `UNSIGNABLE` on `Rind.Der` or allowing Rind-authored DER rules in `Rind.Der` to be signed as `tiny-spec` in `HUMAN_REVIEWED_FOUNDATIONS`, changing any accepted or rejected DER edge cases relative to `aws-lc-rs`, or porting all of `pkcs1.rs`, `sec1.rs`, and `ecdsa.rs` in the initial pilot before the upstream X.690 foundation is validated.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ keep `Rind.Der` mechanically grounded (`UNSIGNABLE`) and spike replacing `rind/src/high/asn1.rs`'s macro DSL with a tiny macro-free slice-cursor DER core piloted on `spki.rs` + `pkcs8.rs`, grounded against a publicly maintained upstream X.690 formalization (rejected: relaxing `UNSIGNABLE` on `Rind.Der` to allow human-signed `tiny-spec` DER rules; leaving `Rind.Der` ungrounded behind the 44-declaration `Rind.Der.FunsExternal` carve-out).

Implementation steps:

1. **Select and pin an audited upstream X.690 DER specification:**
   - Survey publicly maintained upstream DER formalizations with named human reviewers (starting with Microsoft EverParse/3D's ASN.1/DER specs, HACL*'s `Lib.ASN1` / EverParse X.509/ASN.1 specs, and AFP's ASN.1/X.690 theories) to identify the cleanest upstream foundation covering X.690 canonical TLV tags, definite lengths, `INTEGER`, `BIT STRING`, `OCTET STRING`, `OBJECT IDENTIFIER`, `NULL`, and `SEQUENCE` (plus RFC 5280 SPKI / RFC 5958 PKCS#8 containers where available).
   - Record the chosen upstream pin, license, and named reviewers for `AUDITED_FOUNDATIONS` (`admin/lean_foundations.py`). If the upstream spec is Lean, vendor it verbatim; otherwise transliterate only the minimal X.690 definitions into a dedicated module **outside** the `UNSIGNABLE` `Rind.Der` prefix (e.g. `Rind/EverParseDer.lean` or `Rind/AfpDer.lean`, matching `Rind/HaclAes.lean` and `Rind/AfpSec1.lean`) so it can obtain the required `transliterated-spec` maintainer signature in `HUMAN_REVIEWED_FOUNDATIONS` per [spec-grounding](/quest/m2/tcb/spec-grounding/README.md).
2. **Build the macro-free pure-slice DER cursor and port `spki.rs` + `pkcs8.rs` (X25519/Ed25519):**
   - Implement a minimal, panic-free, zero-macro slice-cursor TLV module (`read_tlv`, `read_seq`, `read_oid`, `read_int`, `read_bit_string`, `read_octet_string`, plus matching length-checked encoders) with no closures, `Debug` impls, or trait objects on the Aeneas-translated path.
   - Port X25519 and Ed25519 `spki`/`pkcs8` decoding onto the cursor, preserving exact Wycheproof/RFC 8410/`aws-lc-rs` differential parity (including minimal-length checks, unused bit checks, and trailing-byte rejection) and constant-time key loading (`admin/ctgrind`).
3. **Translate, ground, and verify:**
   - Re-extract `Der` through Charon/Aeneas and verify zero new `FunsExternal` stand-ins are required for the ported path (measuring how many of the 44 `Rind.Der.FunsExternal` declarations retire immediately).
   - Prove the ported `spki`/`pkcs8` decoding theorems equal to the pinned upstream X.690 specification in Lean with zero new axioms beyond the pinned upstream foundation.
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/ctgrind`, `rind-tests` DER/Wycheproof/differential suites, and `just ci`, and file follow-up quests for migrating `sec1.rs`, `pkcs1.rs`, and ECDSA DER signatures onto the proven core.

## Hosts

- linux - Charon/Aeneas extraction and `admin/prove lean` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Ground Rind-authored specs in publicly maintained upstream specs](/quest/m2/tcb/spec-grounding/README.md) - parent epic tracking `SPECS_AWAITING_GROUNDING` burn-down
- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - documents the 2026-12-23 `Rind.Der.FunsExternal` carve-out this work aims to retire
