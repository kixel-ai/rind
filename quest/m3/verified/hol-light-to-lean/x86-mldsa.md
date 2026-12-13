# [L] Prove x86_64 ML-DSA pointwise arithmetic in Lean

## Goal

Port `mldsa_pointwise.ml` and `mldsa_pointwise_acc_l{4,5,7}.ml` with their library and qdata proofs onto the byte-checked x86_64 programs.

## Plan

- Reuse the `hol["Wrapper"]("x86_64", path)` operand reader already in `admin/hol-axioms` and the four ML-DSA rows already in `Rind.X86_64.provenBlocks` (`RindIsa/Proven.lean`). Add the two missing pieces unless [x86 comparisons](https://github.com/kixel-ai/rind/pull/1924) or [x86 SHAEXT SHA-256](https://github.com/kixel-ai/rind/pull/1925) lands them first: a `Rind.X86_64.provenBlocks` row in `registeredProgram` (`proofs/Rind/AssemblyAxiom.lean`), and an x86_64 inline-block emitter in `admin/assembly-wrapper-bindings`.
- Adapt `pointwise_ct` and `pointwise_acc_l{4,5,7}_ct` by weakening from `True` and `PointwisePublic` to the functional precondition and the binding's `pub` equalities on RDI, RSI, RDX and RCX.
- Bind the tables through the wrappers' `qdata` argument, as `mldsa_ntt` and `mldsa_intt` already do, with no emitted-byte check in `RindIsa/Proven.lean`. The four wrappers take `qdata: &Coeffs<N>` from Aeneas-translated Rust, and `proofs/Rind/X86_64/MlDsaRoutines.lean` already proves `pointwise_qdata_eq` and `q_data_eq` on the translated constants. State the `rcx` memory premise over the 16 32-bit words the routine reads (all of `POINTWISE_QDATA` and the first 16 of `QDATA`), bind `reads` to `qdata`, and discharge the premise from those equalities with `MlDsaTables.pointwiseConsts` and `pointwiseAccConsts`.
- Require 32-byte alignment for output, inputs and qdata through the binding's `Wrapper` `align`, which `Wrapper.layout` reads from the `#[repr(C, align(a))]` that `MldsaPoly` and `Coeffs` already carry: require it to be 32, with no separate check. Keep the output disjoint from the inputs and table, and allow the two inputs to alias. The structured Lean program supplies the instructions directly, so the binding needs only the data-region disjointness.
- Keep the HOL frame for RIP and events, RAX/RDI/RSI/RDX, `SOME_FLAGS`, ZMM0–15, and RCX for accumulations only. The Lean frame intentionally preserves HOL's stronger RCX guarantee for pointwise even though the Rust wrapper declares RCX clobbered. Limit memory writes to the 1024-byte output. For pointwise, require `|a|, |b| <= 75423752`. For accumulation, require `|a| <= 8380416` and `|b| <= 75423752`. Prove `|out| <= 8380416` in both cases.
- Prove one functional theorem over `pointwiseAcc rows` by row induction against the sum over `k < rows` and instantiate it at 4, 5 and 7. Share the per-lane Montgomery lemma with `pointwise`. Whichever architecture port lands first puts the shared residue and signed-bound lemma alongside `montInv` in `proofs/Rind/S2nMlDsa.lean`. The other port reuses it.
- Remove the x86_64 `holAccL{4,5,7}_eq` detour. Keep the shared `holAccL*` definitions while `admin/hol-axioms.toml` references them, and the local AArch64 copies and `common/mldsa_pointwise_acc.ml` until [aarch64-mldsa](/quest/m3/verified/hol-light-to-lean/aarch64-mldsa.md) migrates.
- Retire the four x86_64 HOL proofs and `mldsa_pointwise_acc_lib.ml` and `mldsa_pointwise_acc_qdata.ml`. Drop the four generation entries in `admin/hol-axioms-x86_64.toml`, the `mldsa_pointwise_consts` and `mldsa_pointwise_acc_consts` vocabulary entries in `admin/hol-axioms.toml` (keeping `mldsa_pointwise`, which `admin/hol-axioms-aarch64.toml` still uses), the four theorem entries in `proofs/hol-light/x86_64/statements.json`, and the four `proof`, two `data` and four `reads` rows in `proofs/hol-light/objects.txt`. Regenerate the bindings and remove the emptied `[[source]]` block from `admin/upstream-licenses.toml`.
- Update the x86_64 AVX2 ML-DSA verification, key generation and signing rows in `benchmarks/verified.toml` and regenerate `benchmarks/report.json` with `admin/bench-report render`. Replace the retired proof and qdata descriptions in `proofs/README.md`, including the source of `pointwiseAcc_spec`, and refresh the wrapper proof comments in `proofs/Rind/X86_64/MlDsaRoutines.lean`.
- Update the disjoint-input note in `ALGORITHMS.md` and the Breaks, Workaround and Goes when lines in `UPSTREAM.md` to reflect the x86_64 Lean port and the remaining AArch64 HOL proofs. Keep the trace-proof coverage and upstream `_SAFE` inventory accurate.

## Related

- [x86 comparisons](/quest/m3/verified/hol-light-to-lean/x86-compare.md) - shared x86_64 registry and operand reader
- [x86 SHAEXT SHA-256](/quest/m3/verified/hol-light-to-lean/x86-sha2.md) - may add the same registry row and emitter first
- [AArch64 ML-DSA](/quest/m3/verified/hol-light-to-lean/aarch64-mldsa.md) - shared Montgomery residue and signed-bound lemma
