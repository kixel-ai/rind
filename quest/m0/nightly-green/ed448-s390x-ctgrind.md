# [S] Eliminate secret-dependent branch in Ed448 point compression on s390x

## Goal

Compute the sign bit in Ed448 point compression (`compress_untwisted` and `compress_untwisted_with_twisted`) without letting LLVM emit a secret-dependent branch on s390x, keeping the RFC 8032 byte encoding identical, the Lean Curve448/X448 proofs passing, and `ctgrind.yml`'s `portable-targets (s390x, *)` rows green.

## Plan

Auto-kept under rind's settled constant-time contract ([AGENTS.md](/AGENTS.md#required): no branch, memory index, or variable-time instruction may depend on a secret on any target).

- Root cause: `rind/src/low/generic/curve448.rs` (`compress_untwisted` at line 844 and `compress_untwisted_with_twisted` at line 861) sets `out[56] = u8::from(ax.is_odd()) << 7`, where `Field::is_odd` (`rind/src/low/p448.rs:237`) returns `bool` (`(self.encode()[0] & 1) == 1`). On s390x, LLVM lowers `bool -> u8` on a secret-derived point (`R = r * B` during Ed448 signing and keypair derivation) to a conditional branch, failing Valgrind Memcheck in `high::signature::tests::ed448_seed_and_public_key`, `high::signature::tests::signatures_debug_as_bytes`, and `mid::ed448::tests::rfc8032_vectors` (observed on [run 49562099580](https://github.com/kixel-ai/rind/actions/runs/49562099580)).
- Fix: compute the sign bit in both `compress_untwisted` and `compress_untwisted_with_twisted` through a `low::ct::opaque`-guarded `u8` (e.g. sharing one affine-point encoding helper in `rind/src/low/generic/curve448.rs` using `low::ct::opaque(ax.encode()[0] & 1) << 7` so both compression functions and their Lean proofs share one constant-time sign extraction without extending `P448/FunsExternal.lean`, or a `Field` parity helper in `rind/src/low/p448.rs`). Keep `Field::is_odd(self) -> bool` for public verification (`decode_canonical_affine` at `rind/src/low/generic/curve448.rs:1051`) unless replacing all callers is cleaner without hurting verification or proofs.
- Lean proofs (`aadd99508`, [kixel-ai/rind#2042](https://github.com/kixel-ai/rind/pull/2042) split `p448` into `proofs/Rind/X86_64/P448/`):
  - If the `u8` parity extraction lives directly in `rind/src/low/generic/curve448.rs`, `proofs/Rind/X86_64/Curve448/FunsExternal.lean` already defines `U8.Insts.RindLowCtOpaque.opaque`, so only `Curve448/Funs.lean` (regenerated) and `compress_untwisted_spec` / `compress_untwisted_with_twisted_spec` in `proofs/Rind/X86_64/Curve448Points.lean` need updating.
  - If a helper is added to `rind/src/low/p448.rs`, also add `def U8.Insts.RindLowCtOpaque.opaque (x : Std.U8) : Result Std.U8 := ok x` to `proofs/Rind/X86_64/P448/FunsExternal.lean`, prove its spec in `proofs/Rind/X86_64/Curve448Field.lean`, and update `proofs/Rind/X86_64/Curve448Points.lean`.
- Verify: reproduce the failure before fixing and verify all three tests pass after with `sh/subshell.sh ctgrind-s390x -- admin/ctgrind unit --target s390x-unknown-linux-gnu --release -- ed448` and `signatures_debug_as_bytes`, run `admin/prove lean` covering the Curve448/X448 roots, run `just ci`, and dispatch `ctgrind.yml` scoped to `portable-targets` s390x on the PR branch to confirm the exact failing matrix rows pass on the fix revision.

## Closes

- [#2111](https://github.com/kixel-ai/rind/issues/2111)
