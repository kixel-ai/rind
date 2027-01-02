# [M] Replace per-instruction X86_64/Release/*.lean listings with a compact Kraken representation

## Goal

Stop the quadratic/linear repo and replay blowup exposed by [PR #3259](https://github.com/kixel-ai/rind/pull/3259) (where just 4 mixed-addition routines of 10,545 instructions generated `+10,927` lines / `545 KB` across 4 `@[expose] public` `proofs/Rind/X86_64/Release/P{256,384}MixAdd*.lean` files, chunked into 64-element lists `c0..c63` to dodge quadratic Lean elaboration and running Kraken's `⸨dir| ... ⸩` parser on every line plus 3× `decide +kernel` checks) before migrating further large unrolled x86_64 routines onto Kraken:

1. **Design and implement a compact `X86_64/Release/` representation** (matching AArch64's compact word arrays via an in-Lean x86_64 byte decoder over Kraken's semantics, or a compact byte/AST representation that avoids per-instruction `⸨dir| ... ⸩` parser elaboration and 64-line chunk boilerplate while keeping `binds`/`allowed`/`links` fast in the Lean kernel).
2. **Migrate all 9 existing `proofs/Rind/X86_64/Release/*.lean` files** onto the compact representation and record before/after `.lean` LOC, `.olean` size, and elaboration + `kernel-replay` wall time for `P{256,384}MixAdd*`.
3. **Close `admin/kraken-objects` and `Line.bytes` integrity gaps ([PR #3259](https://github.com/kixel-ai/rind/pull/3259), [PR #3239](https://github.com/kixel-ai/rind/pull/3239)):**
   - In `admin/kraken-objects:133-135`, verify `data == b"\xf3\x0f\x1e\xfa"` when rewriting `endbr64` to `nop 4` and preserve `Foundations/Isa/X86_64.lean:477-480`'s non-conflation between `endbr64` and padding NOPs (with a negative test in `admin/kraken-objects-test`).
   - Either bind `Line.bytes` (`proofs/Rind/X86_64/Kraken/Call.lean:33`) inside Lean (if decoding bytes in-kernel) or remove the decorative unused field so Lean's trusted statement matches what is actually checked.

Non-goals: reverting `#3259` before the compact representation is ready, forking upstream `AeneasVerif/kraken` (`AGENTS.md`), or migrating all remaining 782K x86_64 corpus instructions in this PR (owned by [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ keep [PR #3259](https://github.com/kixel-ai/rind/pull/3259) landed for now, pause adding further large unrolled routines to `proofs/Rind/X86_64/Release/`, and plan this `[M]` foundation quest to introduce a compact `X86_64/Release/` representation (matching AArch64's compact word arrays) and fix `admin/kraken-objects`'s `endbr64` byte check before scaling Kraken `Release/` across scalarmul/RSA/ChaCha/SHA/AES (rejected: reverting `#3259`'s four `Release/P{256,384}MixAdd*.lean` files immediately; continuing to emit flat per-instruction `⸨dir| ... ⸩` files across the x86_64 corpus).

Verified evidence in current `main`:
- Just 9 routines (14,598 instructions) already occupy `15,223` lines / `~770 KB` in `proofs/Rind/X86_64/Release/` (`P256MixAdd.lean` 1,474 lines, `P256MixAddAlt.lean` 2,029, `P384MixAdd.lean` 3,216, `P384MixAddAlt.lean` 4,208).
- Compare AArch64: `proofs/Rind/Aarch64/Release/MixAdd.lean` is `169` lines / `17 KB` (~32× smaller).
- `proofs/Rind/X86_64/Kraken/Call.lean:33` defines `Line.bytes`, which is never read by `Holds`, `binds`, `allowed`, or `Sound`.
- `admin/kraken-objects:133-135` matches `re.fullmatch(r"nop|endbr64|...", text)` without verifying `data == b"\xf3\x0f\x1e\xfa"`.

Implementation steps:

1. **Fix `admin/kraken-objects:133-135` `endbr64` verification:**
   - Require `data == b"\xf3\x0f\x1e\xfa"` when objdump prints `endbr64` (and reject `f3 0f 1e fa` matched as a padding NOP), adding negative tests in `admin/kraken-objects-test`.
2. **Design and implement the compact `X86_64/Release/` representation:**
   - Evaluate whether a small verified/cosim-checked in-Lean byte decoder (producing Kraken `Directive`s from packed byte arrays, like `admin/aarch64-words`) or compact structured `Array`/`ByteArray` AST literals eliminates both the `⸨dir| ... ⸩` elaborator bottleneck and the 64-line chunking while shrinking `Release/` by >5× and cutting elaboration + `kernel-replay` time on `P384MixAddAlt`.
   - Ensure `Line.bytes` is either genuinely bound in Lean's `Holds`/`binds` or removed.
3. **Migrate the 9 existing `X86_64/Release/*.lean` modules and measure:**
   - Regenerate all 9 `Release/*.lean` modules via `admin/kraken-objects`, verify `MixAddBridge.lean`, `Sha{1,256Nohw,512}Bridge.lean`, `MontNohwBridge.lean`, and `CtEqualBindings.lean` with zero new axioms, and record before/after LOC, `.olean` size, and `slean` + `kernel-replay` times in the PR body.
4. **Verify:**
   - Run `admin/kraken-objects check`, `admin/kraken-objects-test`, `just prove lean Rind.X86_64.Kraken`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `admin/kraken-objects` and Linux x86_64 Lean/Kraken checks
- x86_64 - builds Linux x86_64 release objects for `admin/kraken-objects`

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - pauses migrating additional large unrolled routines to `X86_64/Release/` until this compact representation lands
