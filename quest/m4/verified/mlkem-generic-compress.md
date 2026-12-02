# [S] The portable ML-KEM compression keeps its Lean proof

## Goal

`low::generic::mlkem`'s `compress::<D, L>` is proven again to equal FIPS 203's ByteEncode_D(Compress_D) on [0, q) for D = 4, 5, 10, and 11, as it was before [kixel-ai/rind#1036](https://github.com/kixel-ai/rind/pull/1036). That Rust still runs on x86_64 without AVX2, on armv7, and on the portable backend, and AGENTS.md keeps a path's proofs until a stronger one replaces them.

## Plan

Found by the re-review of [kixel-ai/rind#1036](https://github.com/kixel-ai/rind/pull/1036) (Opus `medium`, [the re-review quest](/quest/m0/rereview-v0-27-prs.md)), still true on `main` at `b1777c43d`. #1036 moved aarch64 to s2n-bignum's compression routines and deleted the theorems (`compress_spec`, `compress_exact_*` in `proofs/Rind/Aarch64/MlKemGeneric.lean`) with the four `--start-from crate::low::generic::mlkem::mlkem_compress_d*` lines in `admin/prove`, since aarch64 no longer compiles the generic routine.

- Move the four `--start-from` lines to an extraction that still compiles `generic::mlkem`'s compression, such as x86_64's, and restore the theorems from #1036's parent, adapted to that namespace.
- `admin/prove lean` passes and the axiom ledger does not grow. No ✓ in `benchmarks/verified.toml` changes: those backends claim no ML-KEM ✓.
