# [S] Rind/Core.lean is endian-sound and differentially tested against rustc

## Goal

The hand-written Rust standard-library models in `proofs/Rind/Core.lean` and `proofs/Rind/Portable/Compare.lean` no longer silently hardcode little-endian for `u64::to_ne_bytes`, `u64::from_ne_bytes`, `u64::to_be`, and `u128::from_ne_bytes`, so `Rind/Portable/` theorems hold honestly on big-endian targets (`s390x`, `powerpc64`) as well as little-endian ones. In addition, `admin/spec-tests` differentially tests every executable `core` and `alloc` model in `proofs/Rind/Core.lean` against `rustc` on edge cases (zero, max, overflow/panic boundaries, empty/short slices, exhausted `RangeInclusive`) and random inputs, failing on any disagreement.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ fix the endianness assumption in `Rind/Core.lean` / `Rind/Portable/Compare.lean` and differentially test `Rind/Core.lean` against `rustc`, placed in `quest/m2/confidence/` (rejected: leaving `Core.lean` review-only; placing in `m4/verified`). Why: `proofs/Rind/Core.lean:253-264` hardcodes `to_ne_bytes`, `from_ne_bytes`, and `to_be` as little-endian, and `proofs/Rind/Portable/Compare.lean:41` hardcodes `u128::from_ne_bytes` as little-endian, contradicting `proofs/README.md:2706-2708`'s claim that `Rind/Portable/` theorems hold on every target the portable backend builds for; meanwhile `Rind/Core.lean`'s ~35 hand-written stdlib models have no mechanical test against `rustc` (unlike `Simd.lean` and `Neon.lean`, which are tested against hardware).

- **Endianness soundness:**
  - Parameterize `u64::to_ne_bytes`, `u64::from_ne_bytes`, `u64::to_be`, and `Rind/Portable/Compare.lean`'s `u128::from_ne_bytes` over target endianness (e.g. a `BigEndian : Bool` parameter or opaque target endianness bit with both branches proven where the Rust is endian-invariant, as `Compare`'s XOR equality and `AesKw`'s `to_ne_bytes`/`to_be` are), or restrict little-endian definitions to little-endian targets (`Rind/X86_64`, `Rind/Aarch64`, `Rind/Armv7`) so `Rind/Portable/` cannot accidentally use a little-endian-only `Core.lean` model on big-endian targets.
  - Verify `Rind/Portable/` theorems (`Compare`, `AesKw` if/when ported) prove their specs for both endiannesses, and update `proofs/README.md` to state what is checked.
- **Differential testing of `Rind/Core.lean`:**
  - Add a `core` section to `Rind/SpecTest/Server.lean` and `admin/spec-tests` exercising every concrete `core`/`alloc` model in `proofs/Rind/Core.lean` (`div_ceil`, `ilog2`, `wrapping_neg`, `unsigned_abs`, `next_multiple_of`, `swap_bytes`, `count_ones`, `to_ne_bytes`/`from_ne_bytes`/`to_be`, `as_chunks`/`as_chunks_mut`/`chunks`, `first_chunk`/`split_first_chunk`/`last_chunk`, `as_flattened`/`as_flattened_mut`, `RangeInclusive::contains` including exhausted ranges, `Option`/`Result` combinators, `Vec::extend`, `array::from_fn`, `array::map`, etc.) against `rustc`'s actual standard library, checking both returned values and panic vs ok boundaries (`catch_unwind` on the Rust side vs `Result.fail .panic` on the Lean side).
  - Add a guard in `admin/prove` (or `admin/spec-tests`) so adding a new `def core.*` / `def alloc.*` in `proofs/Rind/Core.lean` without a corresponding test case fails the check, matching the guard on `core.core_arch` intrinsic models.
- **Docs:** Update `proofs/README.md`'s TCB table row for `Rind/Core.lean` to cite the differential test in `admin/spec-tests`.

## Related

- [Every hand model of untranslated Rust is retired](/quest/m4/verified/aeneas-fn-pointers.md) - retires `Rind/Core.lean` items as Aeneas's own stdlib gains them
- [Correctness announcement](/quest/m4/correctness-announcement.md) - waits on this quest
