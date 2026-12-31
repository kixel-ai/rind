# [S] Revert the remaining flat naked_asm! spike routines from PR #3147

## Goal

Revert the remaining nine flat `naked_asm!` routines (`curve25519_x25519base`, `edwards25519_scalarmulbase{,_alt}`, `p256_scalarmul{,_alt}`, `p384_montjscalarmul{,_alt}`, `p521_jscalarmul{,_alt}`) and dual-format infrastructure of [PR #3147](https://github.com/kixel-ai/rind/pull/3147) (`34082ee4f`) cleanly back to inline `asm!` (deleting `admin/parse-asm/flat.py`, the nine `.s` files, `docs/flat-asm-spike.md`, and the `#[unsafe(naked)]` / `_asm` special-case branches in `admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/prove_lib/bytes.py`, `admin/parse-asm/all.sh`, and `admin/upstream-licenses.toml`), after [PR #3230](https://github.com/kixel-ai/rind/pull/3230) already reverted `curve25519_x25519base_alt` and closed [#3222](https://github.com/kixel-ai/rind/issues/3222).

Non-goals: keeping the 9/10 partial pilot, migrating the remaining x86_64 `s2n-bignum` routines to flat `.s` files, editing `thirdparty/s2n-bignum/`, or weakening `admin/hol-axioms`, `admin/prove-bytes`, or `admin/apple-bytes`.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit, superseding the 2026-12-30 `#3222` keep-9/10 decision in `#3225` / [PR #3230](https://github.com/kixel-ai/rind/pull/3230)): ✅ revert the remaining 9 routines and dual-format infrastructure of [PR #3147](https://github.com/kixel-ai/rind/pull/3147) cleanly back to inline `asm!` (rejected: keeping the 9/10 pilot routines; migrating all remaining x86_64 `s2n-bignum` routines to flat `.s`). Why: `docs/flat-asm-spike.md` measured 0% incremental wall-time gain (`4.85 s` → `4.80 s`), `-10%` peak RSS (`739 MB` → `668 MB`), and `-16%` clean wall time (`10.70 s` → `9.00 s`, on which the report recommended continuing). We explicitly accept losing that clean-build speedup rather than carrying a second assembly-importer format (`flat.py` alongside `driver.py`) and dual branches in `admin/hol-axioms` and `admin/prove-bytes`—especially after `curve25519_x25519base_alt` already had to stay inline `asm!` ([PR #3230](https://github.com/kixel-ai/rind/pull/3230)) due to upstream `s2n-bignum`'s off-by-4 `endbr64` code-range typo (`0x2f51` vs `0x2f4d`). If compile cost matters later, [extract-rind-low](/quest/m4/extract-rind-low.md) isolates the entire `low/` tree without a second assembly format.

Implementation steps:

1. **Revert the remainder of [PR #3147](https://github.com/kixel-ai/rind/pull/3147) (`34082ee4f`) cleanly:**
   - Delete `admin/parse-asm/flat.py`, `docs/flat-asm-spike.md`, and all nine remaining flat `.s` files (`rind/src/low/x86_64/{curve25519_x25519base,edwards25519_scalarmulbase,edwards25519_scalarmulbase_alt,p256_scalarmul,p256_scalarmul_alt,p384_montjscalarmul,p384_montjscalarmul_alt,p521_jscalarmul,p521_jscalarmul_alt}.s`).
   - Remove the `flat.py` invocation from `admin/parse-asm/all.sh` and the `.s` entries added to `admin/upstream-licenses.toml`.
   - Remove the flat `#[unsafe(naked)]` / `_asm` special-case branches and `check_flat_forward` / `compare_s2n` / flat-pilot tests added by `34082ee4f` in `admin/hol-axioms`, `admin/test-hol-axioms`, `admin/prove-bytes`, `admin/prove-bytes-test`, `admin/apple-bytes`, and `admin/prove_lib/bytes.py` (preserving unrelated changes landed on `main` since `34082ee4f`, such as `#3170`'s `p384_montjscalarmul*` refresh and `#2946`'s `admin/hol-axioms` / `admin/prove-bytes-test` updates).
   - Regenerate all nine `.rs` wrappers via `admin/parse-asm/all.sh` (using current `main`'s refreshed `s2n-bignum` base from `#3170`, not a blind file restore of `34082ee4f~1`, so `#3170`'s December P-384 updates are preserved in inline `asm!` form).
2. **Verify end-to-end on x86_64 Linux:**
   - Run full `just prove-bytes` (no `--routine` flag), confirming `admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms`, and `admin/test-hol-axioms` all pass.
   - Run `sh/abi-check.sh --families "p256 p384 p521 curve25519"`, `just prove lean --changed`, `admin/audit check`, `admin/audit hygiene`, and `just ci`.
   - Run paired `nix run .#swole -- bench main` on x86_64 over the affected P-256, P-384, P-521, X25519, and Ed25519 curve rows against `main` and `aws-lc-rs` (per `AGENTS.md`) to confirm zero call-overhead regression.
   - Record culprit PR `#3147` via `quest pr caused-by`.

## Hosts

- linux - runs full `just prove-bytes` (`admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms`, `admin/test-hol-axioms`)
- x86_64 - verifies all nine x86_64 inline `asm!` wrappers, ABI trampolines, and HOL Light axioms

## Related

- [Promote vartime and prove-bytes to PR/queue gates and tighten --routine](/quest/m0/ci-speed/gate-vartime-and-prove-bytes-on-pr.md) - prevents `--routine` shortcuts and ungated `prove / bytes` regressions from landing on `main` again
- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - cleaner way to isolate `low/` compile cost if needed later
