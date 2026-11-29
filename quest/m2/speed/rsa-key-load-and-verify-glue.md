# [M] Constant-time RSA private-key loading and one-shot IFMA verify glue

## Goal

`rsa2048-load` and `rsa8192-load` close their 3.45-8.55x gap against `aws-lc-rs` across x86_64, aarch64, and armv7, and one-shot `rsa{2048,3072,4096}-pkcs1-sha256-verify` closes its 1.28-1.33x gap against `pyca/verified-garbage` on AVX-512, while keeping `RsaPrivKey.lean` and `RsaDispatch.lean` proven in Lean.

## Plan

- **Private-key loading (`mid/rsa_priv.rs`, `mid/rsa_priv/generate.rs`, and `low/posint.rs`)**:
  - `PosInt::reduce_even` (`rind/src/low/posint.rs`) reduces bit by bit via `bignum_modadd` doubling (over 8,000 calls for RSA-8192). It is called four times in `exponents_agree` (`mid/rsa_priv.rs:371-381`), at `mid/rsa_priv.rs:452-453`, and in key generation at `mid/rsa_priv/generate.rs:212`.
  - Replace `PosInt::reduce_even` across all of its callers with a constant-time word-step reduction (e.g., constant-time Barrett or Knuth word division), plus a direct constant-time check for `dp * e == 1 (mod p - 1)` when `e <= 2^33`.
  - Removing `reduce_even`'s bit-by-bit `bignum_modadd` loop across every caller retires the inlined-`bignum_modadd` `prove-bytes` exception noted in `ALGORITHMS.md`.
  - Prove the replacement inside `proofs/Rind/X86_64/RsaPrivKey.lean` via Aeneas (keeping any key-generation proofs green too), and verify constant time with `ctgrind` and `admin/ct-binsec`.
- **One-shot public-key verification glue (`mid/rsa_pub.rs`)**:
  - On AVX-512 IFMA, `RsaPublicKey::new` and one-shot verification round-trip `PosInt <-> bytes <-> pre` twice and compute `n0` even when `vg_rsa_public_precomputed_checked_ifma` does not use it.
  - Eliminate the redundant conversions and unused precomputation on the IFMA path, keeping `RsaDispatch.lean` and `RsaPublic.lean` proven in the same PR.
- Benchmark `rsa2048-load`, `rsa8192-load`, and one-shot/parsed `rsa*-verify` on x86_64 (AVX-512 and non-AVX-512) and aarch64.

## Related

- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - builds on `RsaPrivKey.lean`
- [RSA verification and signing are proven end to end on aarch64](/quest/m4/verified/rsa-aarch64-end-to-end.md) - composes the same RSA key-loading and verify glue on aarch64
