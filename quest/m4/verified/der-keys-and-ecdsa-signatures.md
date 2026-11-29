# [M] ECDSA DER signatures and PKCS#8, SEC 1, and SPKI key loading are proven

## Goal

Rind's ASN.1/DER signature encoding and decoding (`high/asn1.rs`, `high/ecdsa.rs`) and PKCS#8, SEC 1, PKCS#1, and SPKI key-loading paths (`high/pkcs8.rs`, `high/sec1.rs`, `high/pkcs1.rs`, `high/spki.rs`) are formally proven in Lean via Aeneas, and `benchmarks/verified.toml`'s definition (lines 10-12) is amended to include DER containers in the `✓` so ECDSA DER signature verification (`p256-ecdsa-verify`, `p384-ecdsa-verify`, and `p521-ecdsa-verify`) and key-loading rows (such as `rsa*-load` and PKCS#8/SEC 1/SPKI key imports for P-256, P-384, P-521, Ed25519, and RSA) depend on and earn these proofs end to end.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ add a quest to prove DER signature and PKCS#8/SEC1/SPKI key-loading paths in Lean (rejected: keeping ASN.1/DER container parsing outside Lean proofs and relying only on fuzzing and Wycheproof).

- Translate `rind/src/high/asn1.rs` (`high/asn1/`), `high/ecdsa.rs` (`high/ecdsa/`), `high/pkcs8.rs`, `high/sec1.rs`, `high/pkcs1.rs`, and `high/spki.rs` through Aeneas to Lean.
- Prove:
  - panic freedom and bounded work on arbitrary untrusted byte slices;
  - strict DER canonicality (minimal lengths, minimal integer encodings, no trailing bytes, exact OID and algorithm parameter matching);
  - round-trip soundness between DER and fixed-width `(r, s)` ECDSA signatures;
  - key-invariant postconditions discharging downstream arithmetic preconditions (e.g., `0 < d < n` for P-256, P-384, and P-521 private keys loaded from PKCS#8 or SEC 1, matching `P256.lean` and `P384Keygen.lean`, and valid modulus/exponent bounds for RSA SPKI/PKCS#8).
- Pin the new theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, amend `benchmarks/verified.toml`'s `✓` definition (lines 10-12) to include DER signature and key container parsing, update the affected `[[verified]]` proof descriptions (including removing the PKCS#8/SEC 1 exclusion in `p256-ecdh` and adding DER signature verification / key-loading coverage), and update `proofs/README.md`.

## Related

- [P-521 is proven](/quest/m4/verified/p521.md) - proves the P-521 arithmetic beneath PKCS#8/SEC1/DER
- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - proves the RSA arithmetic beneath PKCS#1/PKCS#8/SPKI
