# [L] Prove remaining x86_64 RSA mont_exp_by loops

## Goal

`proofs/Rind/X86_64/RsaExp.lean` proves `mont_exp_by`, `mont_exp`, and `PosInt::mont_exp` for every width and CPU tier the x86_64 dispatcher supports—including the 24-word (RSA-3072) and non-BMI2/ADX fallback paths through `power5_spec` and all non-multiple-of-eight widths (`2 ≤ k < 2^29`, with `k < 2^27` for `k % 8 = 0`)—and connects those covered cases through `RsaPrivate.lean` and the x86_64 signing and OAEP API proofs with witnesses and pinned axiom checks in `proofs/Rind/X86_64/Axioms.lean`.

## Plan

- Settled decision (maintainer, `/quest-import` for [#2424](https://github.com/kixel-ai/rind/issues/2424)): ✅ extend the x86_64 `mont_exp_by` loop proofs around `power5_spec` (`proofs/Rind/X86_64/RsaExp.lean`) to cover 24-word (RSA-3072) factors, non-BMI2/ADX fallback CPUs, and non-multiple-of-eight widths, and connect all dispatcher-supported widths to private RSA operations (rejected: leaving `mont_exp_by_spec` restricted to 16/32 words with BMI2/ADX, or hand-modeling `power5_table` as an axiom).
- **Translate `power5_table` with Aeneas instead of keeping it opaque:**
  - `admin/prove` currently passes `--opaque crate::low::x86_64::mont_exp::power5_table` and `proofs/Rind/X86_64/Rsa/AssemblyExternal.lean` declares it `opaque` because `rind/src/low/x86_64/mont_exp.rs`'s `power5_table` uses `table.iter_mut().zip(&powers[i * w..])`.
  - Rewrite `power5_table`'s inner loop to division-free indexed iteration (`for j in 0..k { table[j].0[i] = powers[i * w + j]; }`, keeping `#[inline(always)]` and verifying `admin/ct-vartime`, `admin/ctgrind`, and paired `swole` on `rsa_priv` within the 3% budget), drop the `--opaque` flag and `opaque` declaration, regenerate the Aeneas translation, and prove `power5_table_spec` (`table.length = k` and `∀ j < 32, column table.val j = rowOfStride powers.val w k j`).
- **Align the `power5` final reduction with `MontProducts`:**
  - After the `power5` loop, `z` is almost Montgomery (`z.length = k`, `wordsNat z < R`, `wordsNat z ≡ C^e · R [MOD M]`), not guaranteed `< M`, whereas `one` is reduced (`wordsNat one < M`).
  - `mont_mul` (`rind/src/low/x86_64/mont.rs`) calls `HaveBmi2Adx::check()` independently of `mont_exp_by`'s `adx` parameter, so `mont_mul(spare, one, z, m, n0)` reaches `mul4x` in production `mont_exp` (where `adx` matches `HaveBmi2Adx::check()`) and `karatsuba_mul` when `adx = None` is passed on a BMI2/ADX host at `k ∈ {16, 32}` (as in `each_path`).
  - Swap `mont_mul(spare, z, one, m, n0)` in `rind/src/low/x86_64/mont_exp.rs` to `mont_mul(spare, one, z, m, n0)` so the already-reduced `one` is the first operand. Relax `MontArgs` in `RsaMont.lean` to drop `wordsNat y < wordsNat m` (keeping `wordsNat x < wordsNat m`): `nohw_spec`, `mul4x_spec`, and `mulx4x_spec` already need `< M` only on `x`, and generalizing `redc_lt` in `proofs/Rind/RsaLemmas.lean` from `a < n * n` to `a < n * R` lets `redc_8n_spec` (and thus `karatsuba_mul_spec` and `MontProducts`) close for `x < M` and `y < R` without modifying `Mul4xProof.lean` or `Mulx4xProof.lean`. Then the final `mont_mul` plus `bignum_cmp_lt_spec` / `bignum_optsub_spec` closes for any `adx`.
- **Generalize `RsaExp.lean` across widths and CPU tiers:**
  - Replace `next_multiple_of_4_self` with a general `next_multiple_of_4_spec` (`k ≤ w`, `w < k + 4`, `w % 4 = 0`).
  - Parameterize `mont_exp_by_loop0_spec` and `mont_exp_by_loop2_spec` by both modulus width `k` and padded stride `w` (`powers.length = 32 * w`, `term.length = w`, active prefix `(powers.drop (j * w)).take k`), dropping the `w = k` and `k % 4 = 0` hypotheses while keeping any shared `RsaWindow.lean` helpers additive so aarch64's mirror stays unchanged.
  - Prove the `power5` window loop invariant (`mont_exp_by_loop1_spec`) over `power5_spec` using a congruence-only invariant (`z.length = k` and `wordsNat z.val ≡ C ^ (wordsNat e.val / 2 ^ lsb.val) * R [MOD M]`, cancelling `R ^ 32` via `Nat.Coprime (R ^ 32) M`), followed by `low::zeroise(&mut table)`, the final `mont_mul(spare, one, z, m, n0)`, `bignum_cmp_lt_spec`, and `bignum_optsub_spec`.
  - Generalize `mont_exp_by_spec`, `mont_exp_spec`, and `posint_mont_exp_spec` to arbitrary `adx : Option HaveBmi2Adx`, `hbmi1 : ∃ t, HaveBmi1Bmi2Adx.check = ok t`, and every dispatcher-supported width (`2 ≤ m.length`, `m.length < 2 ^ 29`, and `m.length % 8 = 0 → m.length < 2 ^ 27`). Width `k = 1` stays outside `MontArgs` and is unreachable from `RsaPrivateKey` (`16 ≤ key.p.used.val ≤ 64`).
- **Connect covered widths and fallback CPUs to private RSA operations:**
  - In `proofs/Rind/X86_64/RsaPrivate.lean`, generalize `mod_exp_spec`, `ModExpArgs`, `mod_exp_pair_spec`, `crt_spec`, `private_op_of_pair`, and `private_op_spec` to arbitrary `adx : Option HaveBmi2Adx` (routing `adx = none`, `k = 16`, AVX2, `ExponentFits`, and `hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g` through the existing `rsaz_dispatch_spec`, and every other case through `posint_mont_exp_spec`) and drop the `key.p.used.val = 16 ∨ key.p.used.val = 32` restriction in favor of `PrivKeyInv`'s `2 ≤ key.p.used.val ≤ 64`.
  - Propagate the widened x86_64 CRT hypotheses through `RsaSign.lean`, `RsaDispatch.lean`, `RsaOaepApi.lean`, and `RsaOaepLoad.lean` while preserving `-- BEGIN x86_64` / `-- END x86_64` / `-- aarch64:` markers so `admin/prove`'s aarch64 sync keeps building unchanged, and preserve the existing `rsa2048_*`, `rsa4096_*`, and `private_op_rsaz_spec` entry points and their non-Linux macOS/Karatsuba guarantees.
  - Add concrete theorems and witnesses in `RsaPrivate.lean` / `RsaWitnesses.lean` and pin `#check_witness` + `#print axioms` in `proofs/Rind/X86_64/Axioms.lean` covering at minimum: RSA-3072 (24-word primes on BMI2/ADX via `power5_spec`), a non-BMI2/ADX fallback path (`adx = none` via `bn_power5`), and a non-multiple-of-eight/non-multiple-of-four width (e.g. 17 words) exercising `w > k` and `mont_exp_by_loop2_spec`.
  - Update `proofs/README.md` and the module docstrings in `RsaExp.lean` and `RsaPrivate.lean` to reflect the proven coverage and translated `power5_table`. Leave `benchmarks/verified.toml` marks unchanged unless an entry's full key-load + sign closure passes `admin/prove lean` cleanly without adding unaudited dependencies.

## Hosts

- linux - `admin/prove lean` and Charon/Aeneas extraction run on Linux
- x86_64 - tests, ctgrind, benchmarks, and verifies the x86_64 RSA backend

## Closes

- [#2424](https://github.com/kixel-ai/rind/issues/2424)

## Related

- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - shares `RsaWindow.lean`, `RsaPrivate.lean`, `RsaSign.lean`, `RsaDispatch.lean`, `RsaOaepApi.lean`, `RsaOaepLoad.lean`, and `RsaWitnesses.lean` via `admin/prove`
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - umbrella verification epic referencing this loop gap for 2945- to 3008-bit keys
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 ISA semantics behind `bn_power5`/`bn_powerx5` and the Montgomery assembly proofs
