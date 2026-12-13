# [M] x86_64 P-521 replaces microcoded shrd via RindIsa peephole proofs

## Goal

Replace the 80 remaining measured ADX fold sites in `bignum_sqr_p521`, `p521_jadd`, `p521_jdouble`, `p521_jmixadd`, and `p521_jscalarmul`. Use one proved lowering on the existing ADX path across x86_64 CPUs, close the `p521-*` desktop E-core gap, and preserve P-core performance.

## Plan

The pinned baseline has 194 textual SHRD sites across 13 routines. [The benchmark](https://github.com/kixel-ai/rind/pull/1507) measured 88 ADX fold sites, eight of which [the multiplier proof](https://github.com/kixel-ai/rind/pull/1812) has already replaced. The measured scratch-register rewrite took 0.73–0.75× the time on Skymont and 1.00–1.02× on P-cores. The [non-ADX and inversion follow-up](/quest/m5/speed/p521-shrd-unmeasured.md) gates the other 106 sites on caller measurements. The maintainer's 2026-12-07 decision to ship without microarchitecture dispatch still applies.

- **Lowering spike (2026-12-13):** alienware-001, Intel Core Ultra 9 275HX. Pinned with `taskset -c 2` (Lion Cove) and `taskset -c 12` (Skymont). Each of nine shuffled runs timed 400,000 iterations of 64 register-only shift-by-9 windows with fenced TSC reads after warmup. The chain reused one destination; the throughput probe rotated across four independent destinations. Values are median [min, max] TSC ticks per window, including loop overhead.

  | Core | Probe | SHRD | MOV/SHL/SHR/OR | XOR/AND/XOR/ROL |
  | --- | --- | ---: | ---: | ---: |
  | 2 | Chain | 2.350 [2.340, 2.425] | 1.173 [1.168, 1.182] | 2.349 [2.340, 2.362] |
  | 2 | Four destinations | 0.664 [0.659, 0.672] | 0.458 [0.457, 0.463] | 0.711 [0.707, 0.716] |
  | 12 | Chain | 10.089 [10.075, 10.135] | 1.342 [1.341, 1.347] | 2.683 [2.682, 2.685] |
  | 12 | Four destinations | 10.086 [10.065, 10.097] | 0.568 [0.561, 0.574] | 0.965 [0.963, 1.138] |

  For `1 ≤ n < 64`, the XOR/AND/XOR window keeps the upper `64-n` bits of the old destination and copies the low `n` bits of the source. Rotating left by `64-n` gives SHRD. All 88 ADX fold sites shift by 9, using mask `-512` and rotate 55. The formula was also checked on 1,000 random operand pairs per count for 1–63. Counts above 31 require a mask that cannot be encoded as a sign-extended AND imm32. The scratch-free form loses on both cores. Keep the existing multiplier rule and defer the square rewrite pending the relation below.

- **Equivalence for the scratch-register lowering.** Compare runs from equal entry states by termination, identical address leakage and equality of all exit state except an explicit set of caller-saved GPRs. Check that both runs fault or both succeed, including when the scratch value could reach a memory address or a condition. Keep RSP, flags, callee-saved registers and observable memory equal. Remap private local return slots as described in slice (c). Transfer the shared contract through this relation because its postcondition reads RSP, saved registers, and memory and its SAFE half reads the trace. Require every declared clobber in the Rust assembly operands. At a local call, admit only clobbers absent from the caller's live-out set. Compute that set across all successors and loop back-edges, using callee read-before-write and definite-write summaries and treating an unclassified instruction or call as observing every register. Reuse exact Bisim where the existing continuation proof can discharge the scratch register.
- **(a) Rule, shared contract and square.** The lowering spike, parametric HOL contract, and marked-block inventory are in [the draft](https://github.com/kixel-ai/rind/pull/1929). Square remains open. Prove the projected relation and transfer before selecting scratch registers for its eight sites. Bind the original bytes and import square's existing CORRECT and SAFE theorems.
- **(b) Inline point operations.** Apply the rule to `p521_jadd`, `p521_jdouble`, and `p521_jmixadd`. Use the correctness-only contract for jmixadd, whose pinned HOL file has no SAFE theorem. Check exact trace equality against the original and run the independent constant-time checks.
- **(c) Scalar multiplication and benchmarks.** Extend the checker with call, loop, conditional and frame congruence and cover `bt`, `not`, `cmovs`, and local `call rel32` in the model, encoder and cosimulation. Associate each original and rewritten call site with the same continuation label and model their concrete return addresses through that correspondence. Prove only the matching return reads each saved address, including across nested calls. Require equal stack addresses for return-slot accesses and normalize any code-address events by call-site label. Prove that relocated bytes are confined to private stack slots disjoint from observable data and hidden or restored at the outer boundary.

For each rewritten routine check pinned-source regeneration, original and replacement bytes, kernel replay, cosimulation, ctgrind, ct-binsec, ct-vartime, Wycheproof and P-521 differential tests. Recompose the P-521 ABI, keygen, signature and public-key proofs. Re-benchmark ECDH, sign, verify and DER verify on desktop E- and P-cores and on nixos before updating ALGORITHMS.md and removing the measured gap.
