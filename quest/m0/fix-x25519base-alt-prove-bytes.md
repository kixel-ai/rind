# [S] Revert x25519base_alt from flat naked_asm! pilot to fix prove-bytes

## Goal

Restore a green `just prove-bytes` (`admin/prove bytes` + `admin/apple-bytes` + `admin/hol-axioms` + `admin/test-hol-axioms`) on `main` and close [#3222](https://github.com/kixel-ai/rind/issues/3222) by reverting only `curve25519_x25519base_alt` from [PR #3147](https://github.com/kixel-ai/rind/pull/3147)'s flat `naked_asm!` pilot back to its inline `asm!` wrapper (keeping 9/10 of the pilot's flat routines intact, with zero changes to `admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, or `thirdparty/s2n-bignum`), and refreshing the two stale AArch64 P-256 inventory rows in `ALGORITHMS.md:972, 974` (if not already landed by [PR #2946](https://github.com/kixel-ai/rind/pull/2946)).

Non-goals: changing `admin/hol-axioms`, `admin/prove-bytes`, or `admin/apple-bytes` to allowlist or pad `curve25519_x25519base_alt`; adding HOL Light proofs or expanding `thirdparty/s2n-bignum`; reverting the other 9 flat routines from [PR #3147](https://github.com/kixel-ai/rind/pull/3147); or changing AArch64 `bignum_copy_row_from_table_16`'s existing exemption (`admin/hol-axioms:1589`).

## Plan

Decided 2026-12-30 (maintainer, `/quest-import` `#3222`): ✅ revert only `curve25519_x25519base_alt` back to inline `asm!` (keeping 9/10 of [PR #3147](https://github.com/kixel-ai/rind/pull/3147)'s flat naked routines, zero changes to `admin/hol-axioms`, `admin/prove-bytes`, or `admin/apple-bytes`) and refresh the two stale `ALGORITHMS.md` rows (rejected: emitting `4 × int3` after `ret` inside `curve25519_x25519base_alt.s` and extending `flat.py`, `prove-bytes`, `apple-bytes`, and `hol-axioms` to enforce exact trailing trap bytes; allowlisting by name like `bignum_copy_row_from_table_16`, which is unsound across a 4 KiB page boundary at `pc = 0x...0b0 -> pc + 0x2f50 = 0x...000`; proving a HOL Light corollary, which is logically impossible because `(word pc, 0x2f4d) ⊂ (word pc, 0x2f51)` weakens the antecedent and editing `thirdparty/s2n-bignum` violates `AGENTS.md`).

Root cause:
- Upstream `awslabs/s2n-bignum` commit `4d9b2c1793` (upstream PR #242, still unfixed upstream) hardcoded `0x2f4d` (`_mc` length = 12,109 B) instead of `0x2f49` (`_tmc` length = 12,105 B) in `CURVE25519_X25519BASE_ALT_CORRECT` (`thirdparty/s2n-bignum/x86/proofs/curve25519_x25519base_alt.ml:4394`) and `CURVE25519_X25519BASE_ALT_NOIBT_SUBROUTINE_CORRECT` (`L5153`). `ADD_IBT_RULE` (`thirdparty/s2n-bignum/x86/proofs/x86.ml:7624`) adds `+4` for `endbr64`, double-counting it to `0x2f51` (12,113 B) in `CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT` (`L5197`) and `CURVE25519_X25519BASE_ALT_SUBROUTINE_SAFE` (`L5709`).
- Before [PR #3147](https://github.com/kixel-ai/rind/pull/3147) (`34082ee4f`), `rind/src/low/x86_64/curve25519_x25519base_alt.rs`'s inline `asm!` declared `out("r12") _..out("r15") _`, giving `self.restores = 8` (`admin/hol-axioms:1185`), which covered both `+4` overruns checked at `admin/hol-axioms:1584-1590` via `admin/hol-axioms.toml:73-79` (`CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT`: `0x2f51` vs `self.mc = 0x2f4d` at `admin/hol-axioms:2219`; `core = CURVE25519_X25519BASE_ALT_CORRECT`: `0x2f4d` vs `self.tmc = 0x2f49` at `admin/hol-axioms:3356`). Converting to flat `#[unsafe(naked)] unsafe extern "sysv64"` routed the wrapper through `Wrapper.sysv()` (`admin/hol-axioms:673`, where `SYSV` at `L351` lists caller-saved registers only), setting `self.restores = 0`. A full scan across `admin/hol-axioms*.toml` confirms `curve25519_x25519base_alt` is the only x86_64 routine repo-wide with this overrun.
- [PR #3147](https://github.com/kixel-ai/rind/pull/3147) missed the failure because `admin/prove bytes --routine ...` returns early before `admin/apple-bytes` and `hol_axioms.check` (`admin/prove_lib/bytes.py:107-119`).
- Separately, `ALGORITHMS.md:972, 974` still mark AArch64 `p256_scalarmul_alt` and `p256_scalarmulbase_alt` as `; not in the Linux build` after [PR #3176](https://github.com/kixel-ai/rind/pull/3176) (`ad475ff6c`) deleted `rind/src/low/aarch64/p256_vg.rs`, blocking `admin/prove-bytes` (`admin/prove-bytes:976`) before `admin/hol-axioms` runs (open XL [PR #2946](https://github.com/kixel-ai/rind/pull/2946) carries that 2-row fix, so refresh them here if still stale when executing).

Implementation steps:

1. **Revert only `curve25519_x25519base_alt` from `34082ee4f` back to inline `asm!` (keeping the other 9 flat routines intact):**
   - In `admin/parse-asm/flat.py:135-147`, remove `curve25519_x25519base_alt` from the pilot emission loop so `"x25519"` emits only `curve25519_x25519base` while `"p256"`, `"p384"`, `"p521"`, and `"ed25519"` keep both `""` and `"_alt"` (9 routines total). Keep the `else:` branch in `emit()` (`admin/parse-asm/flat.py:98-99`), which `edwards25519_scalarmulbase_alt` still uses, and add a brief comment explaining why `curve25519_x25519base_alt` stays inline `asm!`.
   - Delete `rind/src/low/x86_64/curve25519_x25519base_alt.s` and restore `rind/src/low/x86_64/curve25519_x25519base_alt.rs` by running `just parse-asm x25519` (`admin/parse-asm/driver.x25519.py:60-80` already emits the inline `asm!` wrapper referencing `super::curve25519_x25519base::curve25519_x25519base_constant`, which flat `rind/src/low/x86_64/curve25519_x25519base.rs:39` still exports as `pub(super) static`). Verify the restored `curve25519_x25519base_alt.rs` matches `34082ee4f~1` (including `out("r12") _..out("r15") _` and `crate::low::abi::call!`) and that `admin/ledger-test:772-773` still passes.
   - Tighten `admin/upstream-licenses.toml:898` from `"rind/src/low/x86_64/curve25519_x25519base*.s"` to `"rind/src/low/x86_64/curve25519_x25519base.s"`.
   - Leave `admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/prove-bytes-test`, `admin/test-hol-axioms`, `admin/prove_lib/bytes.py`, `admin/parse-asm/all.sh`, and `thirdparty/s2n-bignum/` untouched (all non-`.rs`/`.s` changes in `34082ee4f` outside `flat.py` and `upstream-licenses.toml` are shared flat-pilot infrastructure for the remaining 9 routines).
2. **Update `docs/flat-asm-spike.md`:**
   - Note that `curve25519_x25519base_alt` stays inline `asm!` (9/10 pilot routines remain flat) because upstream `s2n-bignum`'s off-by-4 `endbr64` code-range typo in `CURVE25519_X25519BASE_ALT_CORRECT` / `CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT` requires wrapper restore bytes under `admin/hol-axioms` until upstream fixes it or HOL Light X25519 is retired.
3. **Refresh stale `ALGORITHMS.md` inventory rows if still stale on `main`:**
   - Drop `; not in the Linux build` from `ALGORITHMS.md:972, 974` (`p256_scalarmul` -> AArch64 `p256_scalarmul_alt`, `p256_scalarmulbase` -> AArch64 `p256_scalarmulbase_alt`) if [PR #2946](https://github.com/kixel-ai/rind/pull/2946) has not already refreshed them.
4. **Verify end-to-end on x86_64 Linux:**
   - Run full `just prove-bytes` (no `--routine` flag), confirming `admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms`, and `admin/test-hol-axioms` all pass.
   - Run `just abi-check curve25519`, `just prove lean --changed` (if triggered by the `rind/src/low/x86_64/curve25519_x25519base_alt.rs` change), and `just ci`.
   - In the implementation PR, record culprit PRs (`#3147`, plus `#3176` if `ALGORITHMS.md` was refreshed) via `quest pr caused-by`.

## Hosts

- linux - runs full `just prove-bytes` (`admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms`, `admin/test-hol-axioms`)
- x86_64 - verifies x86_64 `curve25519_x25519base_alt` assembly, ABI trampoline, and HOL Light axioms

## Closes

- [#3222](https://github.com/kixel-ai/rind/issues/3222)

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - tracks the broader `macro_expand_crate` compile-time and RSS work alongside the flat-asm pilot
- [Flat s2n-bignum assembly pilot](/docs/flat-asm-spike.md) - records PR #3147's pilot measurements and follow-up guidance
