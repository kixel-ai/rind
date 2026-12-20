# [M] RSA verification and signing are proven end to end on aarch64

## Goal

RSA-2048 and RSA-4096 PKCS#1 v1.5 and PSS verification and signing (plus OAEP) earn `benchmarks/verified.toml`'s strict `✓` on aarch64 Linux, and on macOS where `admin/apple-bytes` passes for the routines the rows name.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): land verification and public key loading first. `proofs/Rind/Aarch64/Rsa.lean` proves the signature API's PKCS#1 v1.5 and PSS SHA-256 verification and panic freedom of loading and every verification algorithm over x86_64's files written for aarch64, with `R² mod n` from pyca/verified-garbage's `vg_rsa_public_precompute` (`Rind/Aarch64/VgRsa.lean`) and `-n⁻¹ mod 2⁶⁴` from s2n-bignum's `bignum_negmodinv` (`Rind/Aarch64/S2nRsa.lean`). Their `benchmarks/verified.toml` rows are `assumed`: VG's precompute contract and the aarch64 SHA-256 and comparison proofs rest on unaudited foundations.
- Keep `proofs/Rind/Aarch64/RsaMont.lean` hand-written. It proves the Montgomery products on Linux and macOS from rind's combined HOL Light `BN_MUL_MONT_SUBROUTINE_CORRECT` theorem. The [maintainer accepted](https://github.com/kixel-ai/rind/pull/934#issuecomment-7405171090) the import's trusted Linux address bounds for the 4x path's `x + 32` and `m + 32`. For macOS, `proofs/README.md` cites XNU's user address limit.
- Decided 2026-12-18 (`quest advise`): land PSS encoding and OAEP encoding and decoding separately. `RsaPadding` and `RsaOaep` now cover the aarch64 translations with SHA-256 witnesses. Padding alone earns no verification badge. Private key loading, signing and the OAEP API remain open.
- First make the non-x86 `PosInt::mont_exp` closure-free for Aeneas. Share the generic fixed-window proof in `RsaExp` over `MontProducts` and a table-gather contract. Benchmark and run ctgrind on aarch64, armv7, portable and MCU before changing the accumulator swap to a copy. Keep the swap in a helper if copying misses the speed budget.
- Bind the four aarch64 `bignum_copy_row_from_table` variants to s2n-bignum's HOL Light theorems in `S2nRsa`. Separate `RsaPrivKey` from `RsaPrivate` so loading can be proved independently. Compose the private operation with signing and OAEP, including the dispatchers and panic-freedom proofs.
- Landed in PR #2237: the generic and 8-limb aarch64 table gathers now have generated s2n-bignum contracts and reusable `S2nRsa` wrappers. The 16- and 32-limb variants remain for a follow-up because their generated code ranges need a separate treatment. Private-key separation, signing and OAEP composition remain open.
- Pin the aarch64 signing and OAEP theorems in `proofs/Rind/Aarch64/Axioms.lean`, document RSA-4096 and OAEP in `proofs/README.md`, and add `benchmarks/verified.toml` rows for signing and private key loading (registering `rsa4096`/`oaep` rows first if badging them).
- A `✓` needs every foundation audited: replace or ground VG's `vg_rsa_public_precompute` contract, the aarch64 SHA-256 and comparison proofs, and `bn_mul_mont`'s Rind-authored HOL Light binding (ground it through the m3 Lean port or have the generator discharge its `x + 32` and `m + 32` no-wrap premise rather than trust the OS address limits), which the compiled dependency check (`admin/lean_dependencies.py`) reports as the rows' unaudited dependencies.

### Progress

The checked 16- and 32-limb gathers now get their `height > 0` soundness guard from `admin/parse-asm/driver.p256.py`, while the secret row index remains unchecked. The four audited `S2nRsa` gather contracts remain available to a future fixed-window proof. Aeneas still leaves the generic `PosInt::mont_exp` body at the opaque crate boundary when forced as a translation root, so the speculative accumulator copy and unused arithmetic lemmas were removed. Private-key separation, signing and OAEP composition remain open.

The private-key state is now split in Rust. `RsaPrivKey` owns component validation,
Montgomery precomputation, and zeroisation. `RsaPrivate` wraps that validated
state and owns the private-operation surface. This gives Aeneas a constructor
boundary for loading proofs without changing the high-level API.

### Remains

- Prove `RsaPrivKey::new` on aarch64 and expose its invariant to the signing and
  OAEP proofs.
- Prove the aarch64 private exponentiation and compose it with signing and OAEP.
- Pin the resulting theorems and benchmark rows once their foundations are
  audited. The existing VG and Rind-authored Montgomery assumptions still keep
  these rows below `✓`.
