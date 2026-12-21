# [M] RSA's CRT private operation is proven equal to m^d mod n

## Goal

`Rind.Rsa`'s Garner CRT private operation (`rind.spec.rsa.rsasp1Crt` in `proofs/Rind/Rsa.lean`) is proven equal to `m ^ d % n` from RFC 8017's key relations, and the x86_64 and aarch64 RSA key-loader and signing/OAEP-decryption caller proofs connect `CrtRelations` from their actual key contracts to that equivalence so `rind.spec.rsa.rsasp1Crt` leaves `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` and RSASSA-PSS signing rests on HACL*'s grounded `Spec.RSAPSS` alone. RSASSA-PKCS1-v1_5 and RSAES-OAEP stay listed separately.

## Plan

Decided 2026-12-21 (maintainer, `/quest-import` on [rind#2444](https://github.com/kixel-ai/rind/issues/2444)): ✅ prove Garner's `rsasp1Crt` equal to `m ^ d % n` from RFC 8017's key relations and discharge those relations from the x86_64 and aarch64 key loaders and callers so `rsasp1Crt` leaves `SPECS_AWAITING_GROUNDING`, keeping PKCS#1 v1.5 and OAEP grounding separate (rejected: hiding CRT assumptions inside a new wrapper; deferring until PKCS#1 v1.5 or OAEP specs exist).

- **CRT equivalence (`proofs/Rind/RsaPssHacl.lean`):** Prove from `p.Prime`, `q.Prime`, and RFC 8017's key relations (`n = p * q`, `dP = d % (p - 1)`, `dP * e % (p - 1) = 1`, `dQ = d % (q - 1)`, `dQ * e % (q - 1) = 1`, `qInv * q % p = 1`) that for every `m < n`:
  - `rsasp1Crt p q dP dQ qInv m = m ^ d % n` (discharging `hCrt` at `proofs/Rind/RsaPssHacl.lean:375`), and
  - `(m ^ d % n) ^ e % n = m` (discharging `hKey` at `proofs/Rind/RsaPssHacl.lean:376`).
  `qInv * q % p = 1` implies `Nat.Coprime p q` (hence distinct primes), and `dP * e % (p - 1) = 1` and `dQ * e % (q - 1) = 1` force `3 ≤ p`, `3 ≤ q`, and positive `dP`, `dQ`, `d`, covering both `p ∣ m` / `q ∣ m` and Fermat's little theorem without extra nonzero premises. Update `hacl_rsapssSign` to take those key relations (with `p.Prime` and `q.Prime`) instead of assuming `hCrt` and `hKey` directly.
- **x86_64 and aarch64 key loaders and callers (`proofs/Rind/X86_64/RsaPrivKey.lean`, `RsaLoad.lean`, `RsaDispatch.lean`, `RsaOaepApi.lean`, their `admin/lean-copies` aarch64 mirrors, `RsaWitnesses.lean`, and `Axioms.lean`):**
  - `RsaPrivateKey::new` (`RsaPrivKey.lean`) already verifies `CrtRelations N P Q D DP DQ QINV E` (matching aws-lc's `RSA_check_key`), and `RsaKeyPairOf` (`RsaDispatch.lean`) already supplies `CrtRelations` from every x86_64 and aarch64 loader (`from_pkcs1`, `from_pkcs8`, `from_components`), without checking primality of `P` and `Q`.
  - Keep the loader specs faithful to the Rust checks (do not claim primality checks the code does not run), and discharge the CRT equivalence and fault-check/inversion assumptions on the x86_64 and aarch64 signing and OAEP-decryption callers directly from `RsaKeyPairOf`'s `CrtRelations` (taking `P.Prime` and `Q.Prime` as the explicit valid-RSA-key premise where `rsasp1Crt` is rewritten to `m ^ D % N` / HACL*'s `rsapssSign`, rather than pushing CRT assumptions into a new wrapper). Update `RsaWitnesses.lean` and `Axioms.lean` on both architectures to match (note `RsaWitnesses.lean`'s current fixture uses non-prime factors).
- **Inventory, ledger, and replay:**
  - Remove `rind.spec.rsa.rsasp1Crt` from `SPECS_AWAITING_GROUNDING` in `admin/lean_foundations.py` (line 102) and update its comment; keep RSASSA-PKCS1-v1_5 (`emsaPkcs1v15Encode`, `rsassaPkcs1v15*`, `digestInfo*`) and RSAES-OAEP (`emeOaep*`, `rsaesOaep*`) listed.
  - Update `proofs/README.md`, regenerate the ledger (`admin/ledger`), replay the affected x86_64 and aarch64 RSA modules, and refresh `benchmarks/lean-proofs.json` (and `benchmarks/verified.toml` notes if any PSS signing row's blocking label changes).

## Closes

- [#2444](https://github.com/kixel-ai/rind/issues/2444)

## Related

- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - aarch64 RSA-PSS signing shares the `RsaDispatch`, `RsaLoad`, and `RsaOaepApi` proofs
