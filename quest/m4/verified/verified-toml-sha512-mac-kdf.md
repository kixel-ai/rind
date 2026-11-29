# [XS] HMAC-SHA384/512 and HKDF-SHA384/512 earn the ✓ in verified.toml

## Goal

HMAC-SHA384, HMAC-SHA512, HKDF-SHA384, and HKDF-SHA512 (and SHA-384 where reported) carry the `✓` in `benchmarks/verified.toml`, `BENCHMARKS.md`, and `proofs/README.md` on every x86_64, aarch64, and portable tier where `RunsSha512` is proven, closing the TLS 1.3 `TLS_AES_256_GCM_SHA384` reporting gap.

## Plan

- `proofs/Rind/X86_64/HmacApi.lean` and `proofs/Rind/X86_64/Hkdf.lean` (and the aarch64 proofs generated from them) already prove `HMAC_SHA384`, `HMAC_SHA512`, `HKDF_SHA384`, and `HKDF_SHA512` over `RunsSha512`, yet `benchmarks/verified.toml` currently lists only `sha512/*` beside `hmac-sha256/*` and `hkdf-sha256/*`.
- Confirm each top-level SHA-384/512 HMAC and HKDF theorem is pinned in `proofs/Rind/{X86_64,Aarch64,Portable}/Axioms.lean` with no unproven hypotheses.
- Check `admin/bench-report`'s `OPERATIONS` and `verified.toml` validation rules: add the missing `[[verified]]` entries for `hmac-sha384/*`, `hmac-sha512/*`, `hkdf-sha384/*`, and `hkdf-sha512/*` (and `sha384/*` if reported), update `proofs/README.md`, and verify `admin/bench-report render --check` passes.

## Related

- [HKDF-to-AEAD key derivation is proven on aarch64](/quest/m4/verified/hkdf-aead-aarch64.md) - covers HKDF-to-AEAD conversion on aarch64
- [One-shot HMAC-SHA384/512 and single-block HKDF-Expand close the AVX-512 gap](/quest/m2/speed/hmac-hkdf-sha512-overhead.md) - optimizes the same SHA-384/512 HMAC and HKDF paths
