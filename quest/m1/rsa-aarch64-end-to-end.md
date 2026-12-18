# [M] RSA verification and signing are proven end to end on aarch64

## Goal

RSA-2048 and RSA-4096 PKCS#1 v1.5 and PSS verification and signing (plus OAEP) earn `benchmarks/verified.toml`'s strict `✓` on aarch64 Linux, and on macOS where `admin/apple-bytes` passes for the routines the rows name.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): land verification and public key loading first. `proofs/Rind/Aarch64/Rsa.lean` proves the signature API's PKCS#1 v1.5 and PSS SHA-256 verification and panic freedom of loading and every verification algorithm over x86_64's files written for aarch64, with `R² mod n` from pyca/verified-garbage's `vg_rsa_public_precompute` (`Rind/Aarch64/VgRsa.lean`) and `-n⁻¹ mod 2⁶⁴` from s2n-bignum's `bignum_negmodinv` (`Rind/Aarch64/S2nRsa.lean`). Their `benchmarks/verified.toml` rows are `assumed`: VG's precompute contract and the aarch64 SHA-256 and comparison proofs rest on unaudited foundations.
- Keep `proofs/Rind/Aarch64/RsaMont.lean` hand-written. It proves the Montgomery products on Linux and macOS from rind's combined HOL Light `BN_MUL_MONT_SUBROUTINE_CORRECT` theorem. The [maintainer accepted](https://github.com/kixel-ai/rind/pull/934#issuecomment-7405171090) the import's trusted Linux address bounds for the 4x path's `x + 32` and `m + 32`. For macOS, `proofs/README.md` cites XNU's user address limit.
- Translate and instantiate `RsaPrivKey`, `RsaExp`, `RsaGather`, `RsaPrivate`, `RsaSign`, and OAEP on aarch64 over `MontProducts`, as `admin/prove` already does for verification, and prove any aarch64-specific table-gather or glue differences via Aeneas to Lean under the composition rule.
- Pin the aarch64 signing and OAEP theorems in `proofs/Rind/Aarch64/Axioms.lean`, document RSA-4096 and OAEP in `proofs/README.md`, and add `benchmarks/verified.toml` rows for signing and private key loading (registering `rsa4096`/`oaep` rows first if badging them).
- A `✓` needs every foundation audited: replace or ground VG's `vg_rsa_public_precompute` contract, the aarch64 SHA-256 and comparison proofs, and `bn_mul_mont`'s Rind-authored HOL Light binding (ground it through the m3 Lean port or have the generator discharge its `x + 32` and `m + 32` no-wrap premise rather than trust the OS address limits), which the compiled dependency check (`admin/lean_dependencies.py`) reports as the rows' unaudited dependencies.
