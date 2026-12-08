# Binary-level ELF lifting proves zeroization and critical Rust code in RindIsa

## Goal

`admin/prove` lifts compiled release ELF bytes of secret-handling Rust routines on x86_64 and aarch64 into `RindIsa`, proving that every secret key's `Drop::drop` zeroes all `size_of::<T>()` bytes on every exit path (closing Charon/Aeneas's "drops are ignored" TCB hole) and validating post-LLVM binary constant-time and functional refinement on a core set of security-critical pure-Rust functions.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ share one automated symbolic ELF-to-`RindIsa` lifter across `Drop::drop` zeroization proofs and post-LLVM binary constant-time / translation validation, calibrating on small core sets first so proofs survive `rustc`/LLVM upgrades without hand-maintained per-instruction scripts (rejected: proving all `zeroing.rs` key types in a single XL quest before calibration; freezing wipe helpers in naked `asm!` alone; a Charon source-level taint pass, previously rejected on 2026-11-18 in `/quest/m4/verified/README.md`; dropping).

- Keep the ELF-to-`RindIsa` lifter and symbolic/`bv_decide` checker automated so routine `rustc` bumps re-check without manual proof rewrites, failing loudly only on unwiped bytes, LLVM-inserted secret branches, semantic divergence, or newly emitted unmodeled instructions.
- Once `rind-fips` unparks from `m5`, its service-epilogue stack-frame wiping can reuse the same lifter and zeroization postcondition checker.
