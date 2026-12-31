# [S] Harden prove-bytes clobber checks, win64-stack tracking, and apple-bytes coverage

## Goal

Fix confirmed soundness holes and fragility bugs in the assembly/binary verification scripts `admin/prove-bytes`, `admin/win64-stack`, and `admin/apple-bytes`, proving every closed hole with a negative test (`AGENTS.md`):

1. **`admin/prove-bytes` (`admin/prove-bytes:540, 703-745`):**
   - `clobbers()` short-circuits on raw substring `'clobber_abi("C")' in body` (line 734), which matches comments/strings and accepts `clobber_abi("C")` on x86_64 SysV routines even though `clobber_abi("C")` on Windows x86_64 uses Win64 rules (preserving `rsi`, `rdi`, `xmm6..xmm15`). Strip comments/strings and verify exact ABI-appropriate clobbers (`clobber_abi("sysv64")` on x86_64 SysV or explicit clobber lists).
   - When `maychange()` returns `None` (routine proof uses `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`, lines 703-706), `clobbers()` returns `False` and skips clobber verification completely; check that such wrappers declare the full ABI clobber set (`clobber_abi("sysv64")` / `clobber_abi("C")` on aarch64) instead of skipping.
   - Guard `if proof` before `bytes(proof[0].data) == X86_ENDBR64` at line 540 (matching line 537's `and proof` guard) to prevent `IndexError` on empty instruction streams.
2. **`admin/win64-stack` (`admin/win64-stack:42-52`):**
   - Track cumulative unprobed stack subtraction across consecutive `sub`/`lea`/`add` instructions (plus `and $-N, %rsp` alignment padding, since `subq $4096, %rsp; andq $-64, %rsp` or two `subq $3000, %rsp` skip the 4096-byte guard page undetected today), resetting on an explicit probe/write to each intervening page or return/restore.
   - Flag unprobed dynamic register stack adjustments (`subq %reg, %rsp`) while explicitly allowing MSVC's probed `callq __chkstk; subq %rax, %rsp` sequence, and match `rex`-prefixed stack instructions (e.g., `rex64 subq`). Keep the existing documented exemption for indexed stack operands (`-N(%rsp,%reg,scale)` such as `aws_lc/bn_mul4x_mont.linux.s`'s `movq %r13,-8(%rsp,%r15,8)`, covered by `admin/win64-stack-test`'s `test_allows_the_rest`).
3. **`admin/apple-bytes` (`admin/apple-bytes:464-466, 705-716`):**
   - Replace prose-regex matching in `covers()` (`re.search(rf"\b{re.escape(n)}\b", row["proof"])` + the manual `UNNAMED` Vale workaround) with structured routine metadata so a routine omitted from prose text cannot silently escape macOS coverage.
   - Stop treating all-zero bytes (`00 00`, valid `add [rax], al` on x86_64) as trailing alignment padding in `is_padding()` (`apple-bytes:464-466`).

Non-goals: rewriting `admin/` parsers across unrelated scripts (owned by [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), banning positive-indexed `-N(%rsp,%reg,scale)` accesses in `aws-lc` assembly, changing PR/queue scheduling of `prove-bytes` (owned by [gate-vartime-and-prove-bytes-on-pr](/quest/m0/ci-speed/gate-vartime-and-prove-bytes-on-pr.md)), or proving Windows PE/COFF object code.

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ split `prove-bytes`, `win64-stack`, and `apple-bytes` hardening into its own `[S]` `m0` quest parallel to [fix-false-green-zeroing-panic-and-ct-gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) so neither exceeds `[M]`, and keep `win64-stack`'s positive-indexed operand exemption + `__chkstk` allowance so valid Windows disassembly passes (rejected: combining all verification script fixes into one `[L]` quest; blanket-banning `-N(%rsp,%reg,scale)` or `__chkstk`-probed `subq %rax, %rsp`).

Implementation steps:

1. **Harden `admin/prove-bytes`:**
   - Strip comments/strings before inspecting `clobber_abi(...)`, reject x86_64 `clobber_abi("C")` on SysV routines, enforce ABI clobber declarations when `maychange()` sees `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`, and guard `proof[0]` at line 540.
   - Add negative tests in `admin/prove-bytes-test` for commented-out `clobber_abi("C")`, x86_64 `clobber_abi("C")` on a SysV routine, missing ABI clobbers on `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`, and empty `proof`.
2. **Harden `admin/win64-stack`:**
   - Upgrade `check()` in `admin/win64-stack` to track per-basic-block cumulative unprobed stack growth across consecutive `sub`/`add`/`lea` + `and $-N, %rsp` (resetting on stack-page probe instructions), flag unprobed dynamic `sub %reg, %rsp` while allowing `subq %rax, %rsp` directly following `callq __chkstk`, and strip optional instruction prefixes (`rex64`, etc.). Preserve `test_allows_the_rest`'s indexed-register behavior (`movq %r13,-8(%rsp,%r15,8)`).
   - Add negative unit tests in `admin/win64-stack-test` covering each newly rejected pattern and confirming existing Windows x86_64 disassembly passes.
3. **Harden `admin/apple-bytes`:**
   - Replace prose-regex matching in `covers()` with structured routine/family fields (retiring `UNNAMED`), reject `00 00` as x86_64 alignment padding in `is_padding()`, and add negative tests in `admin/apple-bytes-test`.
4. **Verify:**
   - Run `admin/prove-bytes-test`, `admin/win64-stack-test`, `admin/apple-bytes-test`, `admin/win64-stack`, `just prove-bytes`, and `just ci`.

## Hosts

- linux - runs `prove-bytes`, `win64-stack`, `apple-bytes`, and their test suites

## Related

- [Close false-green holes in zeroing tests, panic-lints, and constant-time gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) - sibling verification-gate hardening quest
- [Promote vartime and prove-bytes to PR/queue gates and tighten --routine](/quest/m0/ci-speed/gate-vartime-and-prove-bytes-on-pr.md) - promotes `prove-bytes` and `apple-bytes` to PR/queue CI
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - later `admin/` consolidation
