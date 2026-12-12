# [S] Prove ML-DSA public-key loading from SPKI

## Goal

Prove `rind::ml_dsa::PublicKey::from_spki` on x86_64 (AVX2+) and aarch64 for
ML-DSA-44, -65 and -87. The [streaming and PKCS#8 proof](https://github.com/kixel-ai/rind/pull/1799)
covers private keys. The aws-lc-rs adapter and the FIPS module both use
`from_spki` to load verification keys. The proof should show that the key
and RFC 9881 algorithm identifier those callers accept agree.

## Plan

- Link the shared `Rind.Der.Keys` SPKI reader to `MlDsaApi.new_spec` through
  Aeneas. Require the selected set's OID, absent parameters, a whole DER
  container and the exact public key length. Show the key's bytes, hash and
  cache satisfy the existing verification theorems.
- Pin the results in both targets' `Axioms.lean` and document coverage.
