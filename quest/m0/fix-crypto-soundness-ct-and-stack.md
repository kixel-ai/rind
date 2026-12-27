# [S] Fix low-level soundness, CT barrier, and stack regressions in ghash, curve25519, mldsa, and rsa_ifma

## Goal

Close four concrete low-level code issues introduced in recent PRs (`#2620`, `#2976`, `#3004`, `#2921`) and verify `kem::Algorithm`'s `UnwindSafe` bounds (`#2699`):

- Prevent safe Rust from calling `x86_64::ghash::hash_blocks` with an empty slice (which reads out of bounds and loops `2^64 - 1` times in inline assembly).
- Hide the intermediate XOR/subtract value inside `portable::curve25519::is_equal` so LLVM cannot fold it to `sext i1 (icmp eq)` on non-CMOV targets, and document or generalize `portable::curve25519::edwards25519_scalarmulbase`'s `< 2^255` precondition.
- Stop zeroing a dead 6,720-byte stack buffer on every cached ML-DSA verification, eliminate the doubled 6,720-byte fallback buffer, and replace the unchecked `(Option<&[Poly]>, &mut [Poly])` slice coupling with a typed enum.
- Stop reserving `IfmaCrt::crt`'s 33 KiB stack array on RSA-3072/4096 heap paths.

Non-goals: changing public cryptography algorithms, re-architecting `mldsa`'s sign scratch or persistent 8-way Keccak (owned by [mldsa-zero-alloc-and-keccak-reuse](/quest/m5/speed/mldsa-zero-alloc-and-keccak-reuse.md)), or altering proven assembly bytes where an `unsafe fn` signature change preserves identical machine code.

## Plan

1. **Fix `x86_64::ghash::hash_blocks` soundness (`rind/src/low/x86_64/ghash.rs:364-420`, from [#2620](https://github.com/kixel-ai/rind/pull/2620)):**
   - Under Rust 1.86+ (`target_feature_11`), `#[target_feature(enable = "pclmulqdq,ssse3")] fn hash_blocks(...)` is safely callable from superset `#[target_feature]` functions in the same module (`by16`, `_mul16`, `_mul_tail`) or `-C target-cpu=native`, yet its `asm!` has no empty-slice check (`rcx == 0` reads 16 bytes past `powers` and underflows `rax`).
   - Mark `unsafe fn hash_blocks` with a `# Safety` doc requiring `!blocks.is_empty()` (matching `unsafe fn compress_nohw` in `rind/src/low/x86_64/sha1.rs:377`, keeping machine code and proofs byte-identical), or guard `if blocks.is_empty() { return; }` before the `asm!` if proofs allow.
2. **Harden `portable::curve25519::is_equal` and document `edwards25519_scalarmulbase` (`rind/src/low/portable/curve25519.rs:474,495,519-525`, from [#2976](https://github.com/kixel-ai/rind/pull/2976)):**
   - Inside `is_equal(x: u8, y: u8) -> Limb`, wrap the intermediate value (`let d = opaque((x ^ y) as Limb);` or `opaque(d.wrapping_sub(1)) >> (Limb::BITS - 1)`) so LLVM cannot simplify `d.wrapping_sub(1) >> (Limb::BITS - 1)` into `icmp eq` before the caller's outer `opaque(...)`, matching `#2943`'s rule in `rind/src/low/ct.rs:116-119`.
   - Document the `scalar < 2^255` precondition directly on `pub(crate) fn edwards25519_scalarmulbase` (do **not** add a `debug_assert!` on `scalar`, which would branch on a secret scalar in debug builds in violation of `AGENTS.md`'s constant-time rule; only generalize to full 256-bit scalars if done branchlessly and compatibly with the Lean proofs).
3. **Eliminate dead cached-path stack zeroing & doubled fallback buffer in ML-DSA `verify_expanded` (`rind/src/mid/mldsa.rs:1047-1129,1353-1372`, from [#3004](https://github.com/kixel-ai/rind/pull/3004)):**
   - Separate the cached (`Some(kept)`) and uncached (`None`) verification loops (or hold `buf` and `rows` only inside the streaming state/path, via a 2-variant enum instead of `(Option<&[Poly]>, &mut [Poly])` with a dummy `let mut rows = [];`) so cached verification never zeroes the 6,720-byte `buf` or copies `rho`.
   - On the `< N` fallback (`fill_row` → `expand_batch(..., limit = 1)`), reuse a single-lane `[u8; FIRST]` buffer (840 B) instead of allocating a second `[[0u8; FIRST]; 8]` (6,720 B) on top of `verify_expanded`'s `buf`, keeping peak stack bounded.
4. **Split `IfmaCrt::crt`'s 33 KiB stack frame off the RSA-3072/4096 heap path (`rind/src/low/x86_64/rsa_ifma.rs:156,342-351`, from [#2921](https://github.com/kixel-ai/rind/pull/2921)):**
   - Move the stack-backed `[Line; 516]` path and the heap-backed `Vec<Line>` path into separate `#[inline(never)]` helpers so RSA-3072/4096 callers do not reserve 33 KiB of dead stack on top of their heap allocation.
5. **Check `kem::Algorithm` `UnwindSafe` test coverage (`rind/src/high/kem.rs:107,465-497`, from [#2699](https://github.com/kixel-ai/rind/pull/2699)):**
   - Either add explicit `UnwindSafe + RefUnwindSafe` bounds back where Aeneas permits or keep the explicit wrapper impls and document the concrete `MlKem512`/`MlKem768`/`MlKem1024`/`XWing` `UnwindSafe` test in `rind-tests/tests/it/unit/high/kem.rs:859-877`.
6. **Validation:**
   - Run `just prove lean --changed`, `just ci`, `admin/ctgrind`, `admin/ct-vartime`, and paired `swole` benchmarks for `mldsa` (cached + uncached verify) and `rsa_priv`.

## Hosts

- linux - Aeneas/Lean proof checks and constant-time tools run on Linux

## Related

- [Zero-alloc ML-DSA sign/verify and persistent interleaved 8-way Keccak](/quest/m5/speed/mldsa-zero-alloc-and-keccak-reuse.md) - owns the remaining ML-DSA stack and Keccak reuse work
