# [M] Zero-alloc RSA CRT scratch, precomputed IFMA BE bytes, and copy-free x86_64 mont_exp

## Goal

Eliminate per-operation heap allocations for common RSA sizes, redundant word copies, and per-call endianness conversions in RSA CRT private operations in pure Rust with zero new assembly and all existing Lean RSA proofs preserved:

- Stack-allocate `mont_exp` window tables up to RSA-4096 primes (`k <= 32` words, ≤8 KiB stack; heap fallback for larger moduli) across `rind/src/low/posint.rs` and `rind/src/low/x86_64/mont_exp.rs`, removing 2 heap allocations per CRT sign/decrypt.
- Eliminate the ~2,460 `z.copy_from_slice(spare)` copies per RSA-2048 CRT sign in `rind/src/low/x86_64/mont_exp.rs`'s Karatsuba/fallback loop by alternating `z` and `spare` (matching `posint.rs`'s 5-square + 1-multiply alternation).
- Stack-allocate `rind/src/low/x86_64/rsa_ifma.rs::crt` scratch up to RSA-2048 (`k <= 256` bytes, ≤33 KiB stack; wiped heap fallback for >2048-bit moduli), and pre-store big-endian `n`/`p`/`q` bytes once in `IfmaCrt::new` (removing per-sign `be_bytes` conversions and duplicate word copies of `p`/`q`/`n`).

Non-goals: reintroducing dual-prime AVX-IFMA, AVX2, or ARM64 exponentiation assembly (dual RSAZ IFMA was retired in PR #2266 and Arrow Lake AVX-IFMA was ruled out in `benchmarks/arrow-lake-rsa2048-ifma.md`), changing VG's `vg_rsa_private_crt` ABI, or adding new proof foundations.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Scope RSA CRT work strictly to pure-Rust zero-alloc / copy-free cleanup (rejected: adding new dual-prime ARM64/x86_64 exponentiation assembly; dropping RSA cleanup).
- ✅ Cap stack-allocated scratch at ≤8 KiB for `mont_exp` tables (up to RSA-4096) and ≤33 KiB for `rsa_ifma::crt` (up to RSA-2048, heap fallback above), pre-store BE bytes in `IfmaCrt`, and eliminate `spare -> z` copies in `low/x86_64/mont_exp.rs` (rejected: stack-allocating IFMA scratch through RSA-4096 at 66 KiB; keeping IFMA scratch on heap for RSA-2048 too).

Implementation steps:

1. **Stack `mont_exp` tables & copy-free alternation (`low/posint.rs`, `low/x86_64/mont_exp.rs`):**
   - Replace unconditional `alloc::vec![0; ...]` in `PosInt::mont_exp` (`rind/src/low/posint.rs`) and `low/x86_64/mont_exp.rs` with a fixed stack buffer for prime width `k <= 32` (≤8 KiB for `posint.rs` and ≤8.5 KiB for `x86_64/mont_exp.rs`, left unwiped per `AGENTS.md`'s rule against wiping stack temporaries) and a `low::zeroise`-wiped heap `Vec` fallback for `k > 32` (RSA-6144 / RSA-8192). Keep helper functions Aeneas-clean (no swapping mutable references across loops).
   - In `low/x86_64/mont_exp.rs`'s `else` branch (used on 16- and 32-word ADX Karatsuba moduli), unroll the 5 squarings + 1 multiply into ping-pong `(z -> spare -> z -> spare -> z -> spare)` followed by `mont_mul(z, spare, term)` so every window lands back in `z` with zero `z.copy_from_slice(spare)` calls (cutting ~2,460 copies on RSA-2048).
2. **RSA-2048 stack scratch & pre-stored BE bytes in `IfmaCrt` (`low/x86_64/rsa_ifma.rs`, `mid/rsa_priv.rs`):**
   - In `IfmaCrt::crt`, use an aligned stack `[Line; 516]` buffer (~33 KiB, left unwiped per `AGENTS.md`) when `k <= 256` (up to RSA-2048) and keep the `low::zeroise`-wiped heap `Vec<Line>` fallback for `k > 256` (RSA-3072/4096/8192), verifying `opt-level = 0` debug builds do not duplicate the 33 KiB buffer on stack.
   - Store the big-endian encodings of `n`, `p`, and `q` directly in `IfmaCrt` (computed once in `IfmaCrt::new`, dropping the redundant `self.p` / `self.q` word arrays that were only used to run `be_bytes` on every `crt()` call), keeping `Drop` zeroing verified by `rind-tests/tests/zeroing.rs`.
3. **Proofs and verification:**
   - Update RSA Lean proofs (`RsaPrivate.lean`, `RsaSign.lean`, `RsaOaepApi.lean`, x86_64/AArch64/Portable) over the Aeneas translations and check with `admin/prove lean --changed`.
   - Verify `admin/ctgrind`, `admin/ct-sde`, `admin/ct-binsec`, `rind-tests/tests/zeroing.rs`, RSA Wycheproof/differential tests (2048, 3072, 4096, 8192 bits), paired `swole` benchmarks (`rsa_priv` on `azure-x64`, `desktop`, `nixos`, `azure-arm`, `mini`), and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)
