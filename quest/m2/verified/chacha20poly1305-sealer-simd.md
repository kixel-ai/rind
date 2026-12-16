# [L] Prove 4-way AVX2/NEON Poly1305 and ChaCha20Poly1305Sealer in Lean

## Goal

Prove in Lean (via Aeneas and quote-checked `run_avx2`/`run_neon` drivers, benchmarking any Aeneas-driven Rust reshapes against [kixel-ai/rind#2128](https://github.com/kixel-ai/rind/pull/2128)'s baseline under `AGENTS.md`'s 3% budget) that `low::poly1305::Unbounded` refines `Rind.Spec.poly1305` on `x86_64` and `aarch64` across arbitrary chunk splits, compose `ChaCha20Poly1305Sealer` in `AeadDispatch.lean` to earn strict `✓` for `chacha20poly1305-sealer/*` in `benchmarks/verified.toml`, and add `admin/ct-binsec` symbolic constant-time coverage for the `>= 1024 B` SIMD sealer path (deferring ELF-lifted Lean `ConstantTime` to [elf-lifting](/quest/m2/tcb/elf-lifting/README.md)).

Non-goals: altering the existing [kixel-ai/rind#2102](https://github.com/kixel-ai/rind/pull/2102) scalar `Poly1305Scalar.lean` or one-shot `ChaCha20Poly1305Separate.lean` proofs, proving ELF-lifted binary `ConstantTime` in this quest, or changing `Sealer`'s cipher linking ([sealer-links-one-cipher](/quest/m4/adoption/sealer-links-one-cipher.md)).

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ plan a full `[L]` quest under `quest/m2/verified/` proving AVX2 and NEON `Unbounded` functional correctness (benchmarking any Aeneas reshapes against `#2128`), composing `ChaCha20Poly1305Sealer` for `benchmarks/verified.toml` `✓`, and adding `admin/ct-binsec` symbolic CT coverage for the `>= 1024 B` SIMD sealer path while deferring ELF-lifted Lean `ConstantTime` to `quest/m2/tcb/elf-lifting/` (rejected: `Unbounded`-only without `Sealer` composition; including ELF-lifted Lean `ConstantTime` in the same quest; closing / waiting for VG streaming Poly1305 artifacts).

`pyca/verified-garbage` streaming Poly1305 was already evaluated in [kixel-ai/rind#2128](https://github.com/kixel-ai/rind/pull/2128) (no exported cached-power streaming artifacts and no NEON path), so prove rind's own hybrid scalar + 4-way 26-bit SIMD implementation.

Before starting, check external draft [kixel-ai/rind#2141](https://github.com/kixel-ai/rind/pull/2141) (by `steelhead99x`), which drafts `Unbounded` functional proofs via pass-by-value lane reshaping without benchmarking, `aarch64` hardware testing, `Sealer` composition, or `admin/ct-binsec` coverage. Evaluate it strictly under `quest`'s Contributors security-pass rules (inspect read-only via Git object reads; do not check out or run untrusted code without maintainer takeover and live `security-pass clear`), and benchmark any Aeneas-driven Rust reshape against `#2128`'s baseline on `x86_64` and `aarch64` under `AGENTS.md`'s 3% budget before adopting it.

- **Preserve existing proofs**: keep `#2102`'s scalar `proofs/Rind/X86_64/Poly1305Scalar.lean` and one-shot `proofs/Rind/X86_64/ChaCha20Poly1305Separate.lean` theorems intact.
- **Shared lane and key-power arithmetic (`rind/src/low/generic/poly1305_simd.rs`)**: extract via Aeneas (updating `admin/prove` and `admin/lean-translations`) and prove once across both targets:
  - canonical `< 2^26` limb key-power squaring (`compute_powers`, `mul26`) for `r^4` and `r^8` and pre-scaled `5 * r_i < 2^29 < 2^32`,
  - initial lane-0 fold `h + m_0` (`init_4lanes`) and lane unpacking with the `2^128` bit set,
  - scalar 4-lane Horner fold (`lane_to_u128_hi`, `add_and_fold`, `poly1305::mul`), and
  - reduction bounds modulo `2^130 - 5` preserving `p0, p2, p3 < 2^26`, `p1 < 2^26 + 52`, `p4 < 2^26 + 28`, and scalar `h < 5 * 2^128`.
- **Backend SIMD kernels and `Unbounded` dispatch**:
  - `rind/src/low/x86_64/poly1305.rs`: quote-check and model `run_avx2` (4-way AVX2 fused 8-block `P <- P * r^8 + M1 * r^4 + M2` + optional 4-block tail `P <- P * r^4 + M`, `[0, 2, 1, 3]` lane permutation, `Mcdt` guard), and prove `low::x86_64::poly1305::Unbounded` (`Scalar` and `Avx2` variants, `< 1024 B` scalar vs `>= 1024 B` SIMD threshold, lazy power caching) refines `Rind.Spec.poly1305` across arbitrary chunk splits.
  - `rind/src/low/aarch64/poly1305.rs`: quote-check and model `run_neon` (4-way NEON fused 8-block + optional 4-block tail, `[0, 1, 2, 3]` lane order), and prove `low::aarch64::poly1305::Unbounded` refines `Rind.Spec.poly1305` across arbitrary chunk splits.
- **`ChaCha20Poly1305Sealer` composition, ledger, and docs**:
  - Replace the opaque `aead.ChaChaState` placeholders in `proofs/Rind/X86_64/AeadDispatch.lean` (mirrored to `proofs/Rind/Aarch64/AeadDispatch.lean` by `admin/prove`) with a quote-checked `ChaCha20Poly1305Sealer` model following `GcmStreamModel.lean` / `GcmSealer.lean` (quoting `rind/src/mid/chacha20poly1305.rs`), composing ChaCha20 keystream generation (`ChaCha20Cipher`), `Unbounded` Poly1305 across arbitrary chunk splits, `MAX_LEN` refusal leaving input untouched, padding, and length-block finalization against `Rind.Spec.chacha20poly1305.seal`.
  - Pin witnesses and axioms in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, and record any newly quote-checked hand models in [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md).
  - Add strict `✓` entries for `chacha20poly1305-sealer/*` on `x86_64` and `aarch64` in `benchmarks/verified.toml`, and update `ALGORITHMS.md` and `proofs/README.md`.
- **Symbolic constant-time coverage and verification**:
  - Add `admin/ct-binsec` harnesses in `rind/src/test/binsec.rs` exercising `aead::Sealer` (`CHACHA20_POLY1305`) on the `>= 1024 B` SIMD Poly1305 path (lazy `r^4`/`r^8` computation, 8-block and 4-block tail transitions, and Horner fold) on both `x86_64` and `aarch64`.
  - Verify with `admin/prove lean`, `admin/ct-binsec` (both `x86_64` and `aarch64`), `admin/ctgrind`, `admin/ct-vartime`, paired `swole` benchmarks if any Rust code is reshaped, and `just ci`.

## Closes

- [#2140](https://github.com/kixel-ai/rind/issues/2140)

## Related

- [Binary-level ELF lifting proves zeroization and critical Rust code in RindIsa](/quest/m2/tcb/elf-lifting/README.md) - owns deferred post-LLVM ELF-lifted Lean `ConstantTime` proofs
- [Every hand model of untranslated Rust is retired](/quest/m2/verified/aeneas-fn-pointers.md) - tracks quote-checked models of untranslated Rust
- [Link only the key's cipher into aead::Sealer](/quest/m4/adoption/sealer-links-one-cipher.md) - later linker-isolation refactor of `Sealer`
