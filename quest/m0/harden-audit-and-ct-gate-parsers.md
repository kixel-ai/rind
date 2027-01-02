# [S] Harden prove-bytes, win64-stack, ct-binsec, ct-vartime, and audit parsers

## Goal

Close every confirmed false-pass, bypass, and parser crash discovered in the 2027-01-02 audit of [PR #3280](https://github.com/kixel-ai/rind/pull/3280), [PR #3284](https://github.com/kixel-ai/rind/pull/3284), [PR #3312](https://github.com/kixel-ai/rind/pull/3312), and [PR #3327](https://github.com/kixel-ai/rind/pull/3327), backing each fix with a negative test (`AGENTS.md`):

1. **`admin/prove-bytes` (`#3280`):** Fix `uncommented()` (`admin/prove-bytes:766`) so char literals containing `"` (`'"'`) and nested Rust block comments (`/* /* */ out("rax") _ */`) cannot corrupt string/comment boundaries or leak commented-out operands; make register matching (`admin/prove-bytes:840`) case-insensitive (`re.I`); add AVX-512 opmask registers `k0..k7` to `VOLATILE["x86_64"]` (`admin/prove-bytes:675`) and `cmpxchg`/`cmpxchg8b`/`cmpxchg16b`/`xlat`/`lahf` to `IMPLICIT["x86_64"]` (`admin/prove-bytes:685-697`).
2. **`admin/win64-stack` (`#3280`):** Require `size > 0` on `andq $-N, %rsp` (`admin/win64-stack:86-88`, closing `andq $-0, %rsp`), reject `%esp`-based `lea`/`mov` restores (`admin/win64-stack:82`, closing `leaq -0x2000(%esp), %rsp`), handle unsigned 64-bit negative `addq` immediates or fail closed (`admin/win64-stack:91-92`), scope the `movq %reg, %rsp` frame-restore reset instead of applying it globally to every function (`admin/win64-stack:82-84`), exclude masked AVX-512 loads (`{%k1}`) from stack-probe resets (`admin/win64-stack:146-147`), and guard against `IndexError` on a `RELOCATION` line before the first function header (`admin/win64-stack:103-104`).
3. **`admin/constant_time.py` (`#3284`):** Fix `harness_error` (`admin/constant_time.py:215-224`) so `#[cfg_attr(...)]`, enclosing `#[cfg(...)] mod` blocks, and `#[cfg(feature = "...")]` naming a feature not enabled in `admin/ct-binsec`'s build command fail closed instead of silently passing.
4. **`admin/ct-binsec` (`#3284`, `#3327`) & `admin/ct-vartime` (`#3284`):**
   - Keep `#3327` landed (symbolic public initial `q0..q31` over-approximates concrete starting states), require ELF note name `"CORE"` when hiding `NT_FPREGSET` on `EM_AARCH64` (`admin/ct-binsec:1085`), add a synthetic ELF core unit test covering AArch64 vs x86_64, fix the stale comment at `admin/ct-binsec:19`, add an `UPSTREAM.md` entry, and perform a **time-boxed** bisection of which concrete `NT_FPREGSET` register(s) trigger the BINSEC stall to record a minimal reproducer (without turning this `[S]` quest into an open-ended BINSEC debugger investigation).
   - Close `#3284`'s `admin/ct-binsec:819-827` edge cases (`declassified > len(public)` panic path and `getrandom(..., 0, ...)` empty-length coverage), and add `AesCtrStream<'static, Aes256, 32>` / `AesCtr::<Aes256, 32>::stream` to `rind/src/mid/vartime_instances.rs:33-41`.
5. **`admin/audit` (`#3312`):** Fix `packaged_tests_errors` (`admin/audit:213-224`) so `stays` checks `default-features` parity (`spec.get("default-features", True)`) and `[target.'...'.dependencies]` instead of falsely marking a versionless `[dev-dependencies]` entry as retained when `[dependencies]` sets `default-features = false`.

Non-goals: patching `unisim_archisec` (`fix-binsec-aarch64-vreg-zeroing` / `#3321`), unifying `admin/panic-lints` + `admin/panic-guard`'s Rust scanners ([redesign-panic-guard-into-replay](/quest/m0/redesign-panic-guard-into-replay.md)), filing upstream BINSEC issues without maintainer approval (`AGENTS.md`), or refactoring `admin/apple-bytes`'s `FAMILIES` table into a cross-platform routine manifest before [windows-pe-bytes](/quest/m2/tcb/windows-pe-bytes.md) lands.

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ keep `#3327` landed (symbolic public initial `q0..q31` is CT-sound and unblocks non-SVE AArch64 hardware) and scope one bounded `[S]` `m0` quest covering every verified false-pass / parser bug across `prove-bytes`, `win64-stack`, `constant_time.py`, `ct-binsec`, `ct-vartime`, and `admin/audit`, without blocking on the Rust tokenizer rewrite in [redesign-panic-guard-into-replay](/quest/m0/redesign-panic-guard-into-replay.md) (rejected: reverting `#3327`; folding `#3327` follow-up into trust-boundary PR `#3321`; blocking assembly/ELF/TOML gate fixes on a shared Rust parser).

Implementation steps:

1. **Fix `admin/prove-bytes` and `admin/win64-stack` with negative tests:**
   - Fix `uncommented()`, case-insensitive register scanning, `k0..k7`, and `cmpxchg*`/`xlat`/`lahf` in `admin/prove-bytes`, adding each reproducer as a failing negative test in `admin/prove-bytes-test`.
   - Fix `andq $-0, %rsp`, `leaq -0x2000(%esp), %rsp`, unsigned negative `addq`, global `movq %reg, %rsp`, masked AVX-512 `{%k1}` probe handling, and stray `RELOCATION` in `admin/win64-stack`, adding each reproducer to `admin/win64-stack-test`.
2. **Fix `admin/constant_time.py`, `admin/ct-binsec`, and `admin/ct-vartime`:**
   - Update `harness_error` in `admin/constant_time.py` to reject `#[cfg_attr(...)]`, enclosing `#[cfg(...)] mod` wrappers, and unenabled `#[cfg(feature = "...")]` gates, with unit tests.
   - In `admin/ct-binsec`: check note name `"CORE"` on `NT_FPREGSET` hiding, add a synthetic core-dump unit test, update `admin/ct-binsec:19`, add an `UPSTREAM.md` entry documenting the `#3327` stall + removal condition, time-box bisecting which `NT_FPREGSET` fields (`v0..v31` vs `fpsr`/`fpcr`) trigger the stall to record a reproducer in `UPSTREAM.md`, and handle/test `declassified > len(public)` + `getrandom(..., 0, ...)`.
   - Instantiate `AesCtrStream<'static, Aes256, 32>` / `AesCtr::<Aes256, 32>::stream` in `rind/src/mid/vartime_instances.rs`.
3. **Fix `admin/audit` `packaged_tests_errors`:**
   - Check `default-features` parity and `[target.'...'.dependencies]` in `admin/audit:213-224`, adding negative cases to `admin/audit-test`.
4. **Verify:**
   - Run `admin/prove-bytes-test`, `admin/win64-stack-test`, `admin/ct-binsec --check`, `admin/ct-vartime-test`, `admin/audit-test`, and `just ci` (plus native AArch64 `ct-binsec` check if `admin/ct-binsec` behavior changes).

## Hosts

- linux - runs `admin/*-test`, `admin/ct-binsec --check`, and `just ci`
- aarch64 - needed only for the time-boxed `#3327` `NT_FPREGSET` register bisection

## Related

- [Patch unisim_archisec AArch64 vregsinks to zero upper bits on scalar and 64-bit vector writes](/quest/m0/fix-binsec-aarch64-vreg-zeroing.md) - sibling `admin/ct-binsec` / `UPSTREAM.md` work (expect small merge if landing concurrently with `#3321`)
- [Redesign panic-guard into kernel-replay and retire the 16k-line TOML snapshot](/quest/m0/redesign-panic-guard-into-replay.md) - separately replaces `admin/panic-lints` + `admin/panic-guard`'s regex scanner with a real Rust tokenizer
