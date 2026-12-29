# [S] Restore ML-DSA cached-verify speed and heap-wiped signing scratch after #3135

## Goal

Keep the `Interleaved` 8-way AVX-512 SHAKE win from [#3135](https://github.com/kixel-ai/rind/pull/3135) (+10.84% ML-KEM-768 encapsulation) while reversing the two regressions in `rind/src/mid/mldsa.rs`:

1. Restore direct `&Poly` packing in `finish_row` (`rind/src/mid/mldsa.rs:1199-1204`) so verification no longer allocates `high: [u8; 256]` and runs an extra 256-iteration `high_bytes` narrowing loop, recovering the +4.24% (ML-DSA-65) and +4.37% (ML-DSA-87) Xeon cached-verify regression measured in [#3135](https://github.com/kixel-ai/rind/pull/3135).
2. Move `Params::sign`'s `[Poly::ZERO; 2 * $l + $k]` scratch buffer (22.5 KiB for ML-DSA-87) back from the stack (`rind/src/mid/mldsa.rs:200-210`) onto heap-wiped `Polys`, eliminating the ~53–60 KiB debug / ~35–42 KiB release active ML-DSA-87 signing stack depth (which risks overflowing 64 KiB custom/async stacks and takes nearly half of musl's 128 KiB default thread stack) and restoring on-drop heap zeroing of secret `y`/`y_hat` scratch at zero signing throughput cost.

All ML-DSA Lean proofs, `admin/ct-vartime`, zeroing checks, and paired `swole` benchmarks pass.

Non-goals: reverting `Interleaved` / `States8` in `rind/src/low/x86_64/sha3_keccak8_f1600.rs` and `rind/src/mid/sha3.rs`, or importing new upstream `mldsa-native` kernels (tracked in [#3175](https://github.com/kixel-ai/rind/issues/3175)).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit, reversing the 2026-12-24 decision that rejected heap signing scratch after `#3135`'s paired measurements showed zero ML-DSA signing speedup, +4.24%/+4.37% Xeon cached-verify regressions, and ~53–60 KiB debug / ~35–42 KiB release active ML-DSA-87 stack depth): ✅ keep `Interleaved` 8-way SHAKE, restore direct `&Poly` packing in `finish_row`, and move `Params::sign`'s 22.5 KiB scratch back to heap-wiped `Polys` (rejected: keeping stack scratch in `Params::sign` and only fixing `finish_row`; leaving `#3135` as-is).

Implementation steps:

1. **Revert `mldsa.rs` signing scratch and verification narrowing (`rind/src/mid/mldsa.rs`, `admin/ct-vartime.toml`, `rind-tests/tests/zeroing.rs`):**
   - Restore `Polys::new(const { 2 * $l + 2 * $k })` (or `2 * $l + $k` with `w1` packed directly without `high_bytes` if keeping `w1` smaller in `attempt` is cleaner and keeps stack small — verify exact stack depth and zeroing of secret `y`/`y_hat` in `Polys`) in `params!`'s `sign` method (`rind/src/mid/mldsa.rs:200-210`), restoring `Polys`'s on-drop `low::zeroise` wipe of secret signing scratch.
   - Restore `pack_w1` taking `&Poly` directly in `finish_row` (`rind/src/mid/mldsa.rs:1199-1204,1878-1910`) so verification runs zero extra narrowing copy.
   - Update `rind-tests/tests/zeroing.rs:195-206` (where `#3135` asserted `key.sign` makes no heap allocation, `"signing allocated"`): replace that zero-allocation assertion with a helper in `zeroing.rs` that resets `UNWIPED` and sets both `HEAP` and `DROPPING` around `key.sign(...)` (asserting `UNWIPED` is zero and no blocks leak, with a negative self-check confirming an unwiped `Polys` fails; `check_heap_wiped` alone does not set `DROPPING` for scratch freed inside `sign`), and re-read `before = ALLOCATIONS.get()` after `key.sign(...)` so the following `"uncached verification allocated"` assertion still holds.
   - Update `admin/ct-vartime.toml:118-119` if `sign_internal`'s generic signature simplifies back to `sign_internal::<P>`.
   - Add a unit test exercising `MlDsa87::sign` on a bounded-stack thread (e.g. 64 KiB) to guard against future stack-frame regressions.
2. **Update ML-DSA Lean proofs & validate:**
   - Update the affected `MlDsa*` Lean proofs (`proofs/Rind/*/MlDsa*.lean`) while leaving `Sha3.lean`'s `Interleaved` proofs untouched.
   - Run `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, paired `swole` ML-DSA benchmarks on `azure-x64` and `azure-arm` (confirming Xeon cached ML-DSA-65/87 verify returns to pre-`#3135` speed with no signing regression), and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, `admin/ctgrind`, and paired `swole` benchmarks run on Linux (`azure-x64` and `azure-arm`)
