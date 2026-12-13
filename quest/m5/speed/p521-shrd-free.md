# [M] x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs

## Goal

All 13 x86_64 P-521 assembly routines in `rind/src/low/x86_64/` (`bignum_inv_p521`, `bignum_mul_p521`, `bignum_sqr_p521`, `p521_jadd`, `p521_jdouble`, `p521_jmixadd`, `p521_jscalarmul`, and their `_alt` forms, covering all 88 `shrd` sites) run one unified `shrd`-free rewrite proven semantically and constant-time equivalent to s2n-bignum's HOL Light bytes by the `RindIsa` peephole prover, closing the `p521-*` `desktop E-cores` gap in `benchmarks/gaps.toml` without regressing P-cores or waiting on `awslabs/s2n-bignum#527`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ ship one unified `shrd`-free P-521 rewrite across all x86_64 CPUs proven via `RindIsa` Lean `Bisim` over s2n-bignum's HOL Light bytes (rejected: runtime-dispatching `shrd`-free only on Skymont/hybrid Intel cores, which duplicates 13 large P-521 assembly files for a 0-2% P-core difference; waiting on `awslabs/s2n-bignum#527`; dropping).

- **Background:** [kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507) measured replacing all 88 `shrd r64, r64, imm8` sites in P-521's fold with `shr`, `shl`, and `or` at 0.73x to 0.75x time on `desktop` Skymont E-cores and 1.00x to 1.02x on P-cores, eliminating the 1.21x to 1.41x gap recorded in `benchmarks/gaps.toml`.
- **Lowering spike (2026-12-13):** alienware-001, Intel Core Ultra 9 275HX. Pinned with `taskset -c 2` (Lion Cove) and `taskset -c 12` (Skymont). Each of nine shuffled runs timed 400,000 iterations of 64 register-only shift-by-9 windows with fenced TSC reads after warmup. The chain reused one destination; the throughput probe rotated across four independent destinations. Values are median [min, max] TSC ticks per window, including loop overhead.

  | Core | Probe | SHRD | MOV/SHL/SHR/OR | XOR/AND/XOR/ROL |
  | --- | --- | ---: | ---: | ---: |
  | 2 | Chain | 2.350 [2.340, 2.425] | 1.173 [1.168, 1.182] | 2.349 [2.340, 2.362] |
  | 2 | Four destinations | 0.664 [0.659, 0.672] | 0.458 [0.457, 0.463] | 0.711 [0.707, 0.716] |
  | 12 | Chain | 10.089 [10.075, 10.135] | 1.342 [1.341, 1.347] | 2.683 [2.682, 2.685] |
  | 12 | Four destinations | 10.086 [10.065, 10.097] | 0.568 [0.561, 0.574] | 0.965 [0.963, 1.138] |

  For `1 ≤ n < 64`, the XOR/AND/XOR window keeps the upper `64-n` bits of the old destination and copies the low `n` bits of the source. Rotating left by `64-n` gives SHRD. All 88 ADX fold sites shift by 9, using mask `-512` and rotate 55. The formula was also checked on 1,000 random operand pairs per count for 1–63. Counts above 31 require a mask that cannot be encoded as a sign-extended AND imm32. The scratch-free form loses on both cores. Keep the existing multiplier rule and defer the square rewrite pending the relation below.

- **Calibration:** [The multiplier proof](https://github.com/kixel-ai/rind/pull/1812) uses kernel `decide` over a parametric SHRD rule to avoid adding `Lean.ofReduceBool` to P-521. On the shared x86_64 host the routine checked in 0.92 s, Lean kernel replay took 10.03 s and `nanoda_bin` took 1.99 s. `con-ron` declines the HOL axioms and checked the bisimulation and conditional transfer in 11.81 s. The whole `admin/prove vg` run including its build took 11m32s.
- **Apply the prover:** Extend `admin/parse-asm/peephole.py` and the `RindIsa` basic-block equivalence proof for `bignum_mul_p521` to the remaining 12 x86_64 P-521 routines. Share the contract transfer and drive wrapper generation from the marked block inventory as more routines use it. Keep `admin/regenerate` checking that the rewritten assembly and Lean `Prog`s match the pinned s2n-bignum sources.
- **Model coverage:** Extend the x86_64 model, encoder and cosimulation for `bt`, `not`, `cmovs` and the local `call rel32` subroutines of `p521_jscalarmul.S`. Preserve the return address and leakage semantics of local calls when the rewrite changes their offsets.
- **Verification and gap closure:** Verify every rewritten routine passes `admin/prove bytes`, `admin/prove lean`, `admin/prove vg` cosimulation, `ctgrind`, `ct-binsec`, `ct-vartime`, and Wycheproof/differential P-521 tests. Compose the rewritten routines' bisimulation theorems into P-521's end-to-end proofs (`proofs/Rind/X86_64/P521.lean`, `P521Keygen.lean`, `P521Signature.lean`, and `EcdsaPublicKey.lean`), so the `p521-*` `✓` rows stay green. Re-benchmark `p521-ecdh`, `p521-ecdsa-sign`, `p521-ecdsa-verify`, and `p521-ecdsa-verify-der` on `desktop` (both E-cores and P-cores) and `nixos`, update `ALGORITHMS.md`, and remove the `p521-*` entry from `benchmarks/gaps.toml` (leaving `awslabs/s2n-bignum#527` as an optional upstream cleanup under `/quest/m5/upstream-reports.md`).
