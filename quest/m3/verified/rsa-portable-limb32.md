# [L] The portable backend's RSA verification is proven on 32-bit limbs

## Goal

Prove portable RSA-2048 PKCS#1 v1.5 and PSS verification over 32-bit limbs on `armv7a-none-eabi`. This exercises the limb width and eager DER encoding used by wasm32 without wide arithmetic and 32-bit MCUs. Report both limb widths in `benchmarks/verified.toml`, including key loading and its explicit encoder hypothesis on the 32-bit path.

## Plan

Decided 2026-12-14 (maintainer, /quest-run, [kixel-ai/rind#1861](https://github.com/kixel-ai/rind/pull/1861#issuecomment-7719377567)):

- Build target: ✅ Translate on armv7a-none-eabi (Mcu pass with --cfg rind_portable) so verified.toml proves the real 32-bit target wasm32/MCUs run (rejected: keep x86_64 + --cfg rind_limb="32" hybrid).
- Eager `to_pkcs1_der` on 32-bit targets: ✅ Named hypothesis for to_pkcs1_der success in from_key + follow-up quest to prove the encoder (rejected: prove to_pkcs1_der inside #1861; omit key loading from 32-bit rows).
- Extending `Rind/Portable/Mont.lean`: ✅ Make pure Nat lemmas width-parametric and generate/restate limb32 @[step] specs from the 64-bit file to preserve tuned 64-bit omega times (rejected: width-generic rewrite of Mont.lean).

1. Extend `admin/prove`'s existing `Mcu` translation with the portable RSA verification path. Check that it selects `low::generic::limb32` and takes the eager encoder branch without `rind_lazy_der`.
2. Share the pure `Nat` lemmas with [the 64-bit proof](https://github.com/kixel-ai/rind/pull/1085). Prove how `limbs` and `join` split and reconstruct `PosInt`'s 64-bit words. Specialize the Montgomery `@[step]` specs for each width and check both proofs and the existing 64-bit `omega` timings.
3. Carry the named encoder-success hypothesis through `from_key` to the 32-bit verification theorems. Cite it in both padding schemes' coverage rows alongside the 64-bit proofs. Limit the coverage claim to the translated target. The shared limb width does not establish wasm32’s distinct SHA-2 implementation. Add a follow-up quest to discharge it by proving `to_pkcs1_der`.

## Related

- [RSA signing is proven](/quest/m1/rsa-sign.md) - runs the same products for its private operation
