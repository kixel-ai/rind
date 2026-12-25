# [M] Decouple cross-tier and cross-algorithm theorem tainting

## Goal

Stop monolithic Lean theorems, shared Aeneas translation units, and bundled `benchmarks/verified.toml` entries from leaking unaudited blockers into otherwise audited paths:
1. **`x86_64` non-IFMA `x25519-ecdh` (`[!avxifma, !avx512ifma]`)**: prove tier-scoped agreement theorems that do not pull in `Rind.X86_64.Generated.VgCurve25519` or `VerifiedGarbage.*`, unblocking non-IFMA x86_64 X25519 onto audited `s2n-bignum`.
2. **`chacha20poly1305/*` and `quic-header-protection/chacha20`**: separate ChaCha20-Poly1305 and ChaCha20 header-protection translations and `benchmarks/verified.toml` entries from `AesGcmModel`, `GhashModel`, `Simd`, `VpaesModel`, and `xchacha` (`Rind.Exec.ChaCha:xchacha`/`hchacha20`), so RFC 8439 ChaCha20-Poly1305 carries zero AES-GCM or XChaCha blockers (while `xchacha20poly1305/*` pins its own theorems).
3. **Raw `p256-ecdh`, `p384-ecdh`, and fixed-format ECDSA**: decouple raw X9.62 uncompressed ECDH and fixed-length ECDSA verify/sign theorems from `Rind.Der.*` (SPKI/PKCS#8/ASN.1 DER) and `x962Hybrid`, so they no longer block on external DER spec grounding ([spec-grounding](/quest/m2/tcb/spec-grounding/README.md)).
4. **`portable` `sha256/*`, `sha512/*`, `hmac-*`, `hkdf-*`**: discharge the remaining open constructor assumptions (`CtxOf`, `KeyOf`, `StreamOf`) on portable SHA-2 (which already has zero unaudited blockers in `benchmarks/lean-proofs.json`) so those rows are immediately `✓`-ready for signing.

Non-goals: loosening `#2494`'s dependency or open-assumption checker, dropping XChaCha20-Poly1305 (which `rind-rustls/src/ticketer.rs` uses via `RandomizedNonceKey`), or granting `✓` to actual DER-loading / `-der` rows before `Rind.Der.*` leaves `SPECS_AWAITING_GROUNDING` ([spec-grounding](/quest/m2/tcb/spec-grounding/README.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ decouple cross-tier and cross-algorithm theorem tainting in `m1` so audited paths become `✓`-eligible immediately without waiting on unrelated unaudited siblings (rejected: keeping monolithic all-tier/all-algorithm theorems).

- **x86_64 non-IFMA X25519**: Add tier-specific theorems (e.g., `x25519_generate_s2n`, `x25519_from_scalar_s2n`, `x25519_agree_s2n` assuming `Curve25519Ifma.check = none` and `Curve25519AvxIfma.check = none`, both reviewed `ENVIRONMENT` checks) whose proofs never mention `VgCurve25519` or `VerifiedGarbage.*`, and pin them on the `cpu = ["!avxifma", "!avx512ifma"]` entry in `benchmarks/verified.toml`.
- **ChaCha20-Poly1305 & QUIC header protection**: Split the ChaCha20 Aeneas extraction / dispatch proofs cleanly from AES-GCM (coordinating with [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) so monomorphic `aead` / `aead::quic` translations no longer drag `AesGcmModel`/`GhashModel`/`Simd`/`VpaesModel` into ChaCha20), and split `chacha20poly1305/*` from `xchacha20poly1305/*` theorem lists in `benchmarks/verified.toml` so RFC 8439 rows never reference `hchacha20`/`xchacha`.
- **Raw ECDH & fixed-format ECDSA**: Ensure raw `PrivateKey::generate`/`from_scalar`/`agree` (uncompressed X9.62) and fixed-format ECDSA theorems do not reach `Rind.Der.EcdsaSig`, `Rind.Der.Keys`, or `x962Hybrid` in their statement/proof axiom closures (splitting `from_pkcs8`/`from_spki`/`*_ASN1` DER theorems onto separate `*-load-*` / `*-der` entries).
- **Portable SHA-2**: Pin constructor discharge theorems (or compose closed theorems in Lean) for `rind.{portable,mcu}.{CtxOf,KeyOf,StreamOf}` on `benchmarks/verified.toml`'s portable SHA-2 entry, following [discharge-tls13-assumptions](/quest/m1/foundations/discharge-tls13-assumptions/README.md)'s strict order of preference.
- **Validation**: Run `just prove lean --changed`, `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`, and verify `benchmarks/lean-proofs.json` shows zero leaked cross-tier/cross-algorithm blockers on each decoupled row. (Open `benchmarks/verified.toml` / `lean-proofs.json` updates via bot PR for `@kixelated`'s CODEOWNERS approval.)

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - retires `AeadDispatch` and `QuicDispatch` via monomorphic generic types without cross-tainting ChaCha20 with AES-GCM
- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - removes shared asymmetric hand-model dispatch files that couple algorithms together
- [Discharge open theorem assumptions on TLS 1.3 primitive rows](/quest/m1/foundations/discharge-tls13-assumptions/README.md) - establishes the strict assumption-discharge pattern reused for portable SHA-2
