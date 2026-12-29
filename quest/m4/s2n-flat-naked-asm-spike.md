# [S] Spike flat zero-macro global_asm!/naked_asm! for s2n-bignum routines

## Goal

Measure on the 10 heaviest macro-expanding x86_64 `s2n-bignum` files (`p256_scalarmul*`, `p384_montjscalarmul*`, `curve25519_x25519base`, `edwards25519_scalarmulbase` — ~80k LOC combined) whether replacing `admin/parse-asm`'s `macro_rules!`-laden inline `asm!` transliterations with preprocessed, zero-macro `global_asm!` / `#[unsafe(naked)]` `naked_asm!` (`extern "sysv64"`) substantially cuts `rind --lib`'s `+457 MB` `macro_expand_crate` peak RSS and compile time (`extract-rind-low.md`), preserves `prove-bytes`, `apple-bytes`, Windows x64 (`admin/win64-stack`), and `swole` performance parity against `aws-lc-rs`, and simplifies `admin/parse-asm` + `admin/prove-bytes` (keeping upstream `ret`, eliminating rewritten local-return branches and inline clobber auditing, and preserving `endbr64`/`bti c` landing pads). Record before/after measurements and a concrete go/no-go recommendation for migrating all `s2n-bignum` routines and re-evaluating `extract-rind-low.md`.

Non-goals: converting all 150k+ LOC of `s2n-bignum` routines or deleting `admin/parse-asm` in this spike, weakening `admin/prove-bytes`, `admin/hol-axioms`, `admin/apple-bytes`, or `admin/win64-stack`, or changing `rind`'s public API.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ spike flat zero-macro `global_asm!`/`naked_asm!` on the 10 heaviest macro-expanding x86_64 `s2n-bignum` routines first to measure whether eliminating `macro_expand_crate`'s `+457 MB` RSS directly improves clean and incremental builds across every consumer (rejected: proceeding straight to a full `s2n-bignum` conversion without measuring `rustc` RSS/wall time and `hol-axioms`/`prove-bytes` impact first).

Implementation steps:

1. **Generate flat zero-macro `naked_asm!` / `global_asm!` for the 10 pilot routines:**
   - Preprocess the 10 pilot `thirdparty/s2n-bignum/x86/` `.S` files into flat, macro-free `#[unsafe(naked)] unsafe extern "sysv64"` functions (or `global_asm!` with `extern "sysv64"` declarations, matching `mlkem_compress.rs` and `vg/*.rs`), keeping each routine's upstream `ret` and `endbr64` intact and adding any needed thin Rust slice-length checking wrapper (already supported by `admin/hol-axioms`).
   - Verify Windows x64 compatibility (`extern "sysv64"` is supported on Windows x64 in Rust 1.90+; run `admin/win64-stack` and confirm SEH/red-zone safety) and macOS x86_64 / ELF symbol portability (`admin/apple-bytes` where applicable).
2. **Adapt `prove-bytes` / `hol-axioms` / `abi` for the pilot routines:**
   - Verify `admin/prove-bytes` checks the exact upstream instruction stream without inline-`asm!` stripped-`ret` or local-jump exceptions, and confirm `admin/hol-axioms` generates identical Lean statements for the pilot routines without loosening any frame or nonoverlapping checks.
3. **Measure and report go/no-go numbers:**
   - Measure before/after `rind --lib` wall time, CPU time, and peak RSS (`rustc -Z time-passes`, specifically `macro_expand_crate`) on clean and incremental edits.
   - Run paired `swole` benchmarks on P-256, P-384, X25519, and Ed25519 against `main` and `aws-lc-rs` to confirm zero call-overhead regression.
   - Run `just check`, `admin/prove bytes`, `admin/win64-stack`, `just prove lean --changed`, and `just ci`.
   - Record before/after measurements and a recommendation on (a) migrating the remaining `x86_64` and `aarch64` `s2n-bignum` routines and (b) whether `extract-rind-low.md` is still needed afterward.

## Hosts

- linux - `rustc -Z time-passes`, `admin/prove bytes`, `admin/win64-stack`, and `swole` run on Linux (`azure-x64` or `fedora`)

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - measures the `+457 MB` `macro_expand_crate` RSS bottleneck this spike attacks at its root
