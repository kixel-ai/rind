# Flat s2n-bignum assembly pilot

This report records the measurements for the ten-routine x86_64 pilot in
[PR #3147](https://github.com/kixel-ai/rind/pull/3147). The same `rustc -Ztime-passes` harness
built `rind --lib` before and after the conversion on azure-x64.

| Build | `macro_expand_crate` RSS | `macro_expand_crate` time | CPU time | peak RSS | elapsed |
|---|---:|---:|---:|---:|---:|
| Clean, before | +401 MB | 3.67 s | 18.41 s user + 2.67 s sys | 739 MB | 10.70 s |
| Clean, after | +314 MB | 2.24 s | 17.19 s user + 2.39 s sys | 668 MB | 9.00 s |
| Incremental edit, before | +400 MB | 2.96 s | 3.78 s user + 1.08 s sys | 580 MB | 4.85 s |
| Incremental edit, after | +315 MB | 2.32 s | 3.40 s user + 1.35 s sys | 516 MB | 4.80 s |

The pilot reduces `macro_expand_crate` RSS growth by about 21% and peak RSS
by about 10% in clean and incremental builds. Incremental wall time is unchanged within this measurement. The
selected `swole` comparison covered P-256, P-384, X25519, and Ed25519 rows
against `aws-lc-rs`. The reported rind rows stayed within the harness's
unchanged headline ranges, with no call-overhead regression.

## Exception

Nine of the ten routines remain flat. `curve25519_x25519base_alt` is inline
`asm!` again because upstream's `CURVE25519_X25519BASE_ALT_CORRECT` and
`CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT` count the 4-byte `endbr64`
twice, so they assume 4 bytes of code past the routine's end. `admin/hol-axioms`
accepts that only where the wrapper's register restores fill those bytes, and
a flat function has none. It can be flat again once upstream fixes the length
or rind retires its HOL Light X25519. The measurements above include all ten.

## Recommendation

Proceed with a second, maintainer-reviewed migration of the remaining
macro-heavy x86_64 s2n-bignum routines. Treat the aarch64 routines as unmeasured
until the same flat representation is prototyped on that target. Keep the existing parser for routines
that are not yet in the pilot, and require the same byte, ABI, Windows, Apple,
and Lean checks for each batch. Run `just prove-bytes` in full: with `--routine`
it returns before `admin/apple-bytes` and `admin/hol-axioms`. Do not delete `extract-rind-low.md` yet. Its
crate-boundary work remains independently useful until a broader migration
repeats these measurements across all consumers.
