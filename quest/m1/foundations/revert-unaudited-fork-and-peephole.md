# [S] Revert MulP521 peephole and s2n-bignum ML-KEM fork edits, and translate PosInt::mod_inverse

## Goal

Eliminate three immediately removable unaudited axiom/model blemishes holding clean `s2n-bignum` paths at `?`:
1. Revert x86_64 `bignum_mul_p521`'s `RindIsa` peephole rewrite back to unmodified upstream `s2n-bignum`, deleting `proofs/Rind/X86_64/MulP521.lean` (218 LOC + 2 hand-written axioms `bignum_mul_p521_hol`, `bignum_mul_p521_models`) and its `RindIsa.X86_64.MulP521` / `Peephole` code.
2. Remove `thirdparty/s2n-bignum`'s two x86_64 ML-KEM fork edits (`x86{,_att}/mlkem/mlkem_reduce.S`, `x86/proofs/mlkem_reduce.ml`, and `x86/proofs/mlkem_tobytes.ml` — or bump `thirdparty/s2n-bignum` if upstream has merged them) so x86_64 ML-KEM's `s2n-bignum` HOL Light axioms pass `audited_axioms()`.
3. Translate 10-line `PosInt::mod_inverse` (`rind/src/low/posint.rs:703`) with Aeneas over the already-audited `bignum_modinv_unchecked_spec_generated` axiom, deleting `Rind.X86_64.Rsa.AssemblyExternal:rind.x86_64.low.posint.PosInt.mod_inverse` from `COMPUTING_HAND_MODELS` in `admin/lean_foundations.py`.

Non-goals: implementing a Kraken-grounded or upstream `s2n-bignum#527` `shrd`-free P-521 rewrite (stays in [p521-shrd-free](/quest/m5/speed/p521-shrd-free.md)), or porting Rind's x86_64 SHA-2/AES HOL Light proofs (tracked in [x86-sha2-kraken](/quest/m1/foundations/x86-sha2-kraken.md) and [x86-aes](/quest/m3/verified/hol-light-to-lean/x86-aes.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ revert `MulP521.lean` (0% P-core/Zen 5/azure-x64 regression; Skymont E-core gap already recorded in `benchmarks/gaps.toml` against `awslabs/s2n-bignum#527`), drop the two x86_64 ML-KEM `s2n-bignum` fork edits, and translate `PosInt::mod_inverse` immediately in `m1` rather than keeping unaudited axioms/models around (rejected: keeping `MulP521` in `m5`).

1. **Revert `bignum_mul_p521` peephole**:
   - Regenerate `rind/src/low/x86_64/bignum_mul_p521*.rs` directly from unmodified upstream `thirdparty/s2n-bignum` via `admin/parse-asm` and drop the peephole exception from `admin/prove-bytes`.
   - Delete `proofs/Rind/X86_64/MulP521.lean`, `proofs/verified-garbage/RindIsa/X86_64/MulP521.lean` (and `Peephole` if nothing else uses it), remove `bignum_mul_p521_hol` and `bignum_mul_p521_models` from `proofs/allowed-axioms.jsonl` and `admin/ledger`, and bind `bignum_mul_p521` directly to its audited upstream `bignum_mul_p521_spec_generated` axiom (already present in `S2nNist`).
2. **Revert x86_64 ML-KEM `s2n-bignum` fork edits**:
   - Check upstream `awslabs/s2n-bignum` for `mlkem_reduce` / `mlkem_tobytes` fixes first; if unmerged, revert `x86{,_att}/mlkem/mlkem_reduce.S`, `x86/proofs/mlkem_reduce.ml`, and `x86/proofs/mlkem_tobytes.ml` to base `aa59eba476b9` in `thirdparty/s2n-bignum` (updating `RIND.md`), adjusting the Rust wrapper stack/output buffer if `mlkem_tobytes`'s upstream 512-byte disjointness premise requires it, and verify paired ML-KEM benchmarks stay within `AGENTS.md`'s 20% budget.
   - Regenerate `admin/hol-axioms` and verify `admin/s2n_fork.py` reports zero forked x86_64 ML-KEM axioms.
3. **Translate `PosInt::mod_inverse`**:
   - Stop marking `PosInt::mod_inverse` opaque in `admin/prove`'s RSA extraction, let Aeneas translate `rind/src/low/posint.rs:703` calling `low::bignum_modinv`, and prove the zero-tail / inverse postcondition from `bignum_modinv_unchecked_spec_generated` (or `PosInt`'s existing `bignum_modinv` contract).
   - Delete `low.posint.PosInt.inverseWords` and `low.posint.PosInt.mod_inverse` from `proofs/Rind/X86_64/Rsa/AssemblyExternal.lean` and remove its entry from `COMPUTING_HAND_MODELS` in `admin/lean_foundations.py` (noting `.github/CODEOWNERS` applies to `admin/lean_foundations.py`, `thirdparty/s2n-bignum/RIND.md`, and `proofs/allowed-axioms.jsonl`, so open via bot PR for `@kixelated`'s approval or split the `CODEOWNERS` cleanup cleanly).
4. **Validation**:
   - Run `admin/regenerate`, `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking, `admin/prove bytes`, and `admin/regenerate` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [x86_64 P-521 replaces microcoded shrd via Kraken-grounded or upstream HOL Light proofs](/quest/m5/speed/p521-shrd-free.md) - tracks reintroducing `shrd`-free P-521 only once upstream `s2n-bignum#527` or Kraken grounds it
- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - retires the other non-SIMD computing hand-models
