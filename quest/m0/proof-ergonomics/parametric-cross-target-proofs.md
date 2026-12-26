# [L] Convert multi-target comment-directive proofs into typeclass-parametric Lean modules

## Goal

Convert the heaviest cross-target comment-directive proof families (starting with `Armv7/AesGcm.lean`, `Aarch64/SlhDsaGlueSpec.lean`, `X86_64/Hmac.lean`, `X86_64/Sha512.lean`, and `X86_64/X25519.lean`) from target-guarded comment blocks (`-- armv7:`, `/- armv7: ... -/`, `-- portable:`, `-- BEGIN <arch>`) into typeclass-parametric Lean modules instantiated per target, so Lean's compiler typechecks all targets directly during `lake build` instead of leaving target branches hidden inside comments.

Non-goals: blocking `/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md`, changing theorem names or statements in `benchmarks/verified.toml`, or converting trivial single-line namespace renames where a parametric wrapper adds more lines than it removes.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ run this as a focused follow-up after (or in parallel with) isolating generated Lean in `proofs/.generated/` + `copies.toml`, targeting the heaviest comment-directive families where Lean currently cannot typecheck target code (rejected: blocking `.generated/` isolation on rewriting all 75 files upfront).

Evidence: 1,426 lines of executable comment directives span 75 tracked `.lean` files (e.g., `proofs/Rind/Armv7/AesGcm.lean` embeds `-- portable: def GcmReady ...` and `-- portable: def RunsAesGcm` inside comments; `proofs/Rind/Aarch64/SlhDsaGlueSpec.lean` embeds inline `/- armv7: (h32 : ...) -/` hypotheses inside proof terms). Plain `lake build` on the source file cannot catch type errors in those commented branches.

Implementation guidance:
1. **Audit & rank the 75 comment-directive files by directive density**:
   - Prioritize files with inline term substitutions (`/- <arch>: ... -/`), commented-out `def`/`theorem` blocks (`-- <arch>: ...`), or >10 `-- BEGIN`/`-- END` blocks (including `Armv7/AesGcm.lean`, `Aarch64/SlhDsaGlueSpec.lean`, `X86_64/Hmac.lean`, `X86_64/RsaVerify.lean`, `X86_64/RsaPss.lean`, `X86_64/Sha512Context.lean`, `X86_64/X25519.lean`).
2. **Factor shared parametric modules**:
   - Define a minimal Lean `structure` / `class` per family capturing the target's translated types, operations, and contracts (e.g., following the existing `Rind.Argon2.Backend` pattern in `proofs/Rind/Argon2/Backend.lean`).
   - Prove the shared theorems once over the typeclass in `proofs/Rind/Shared/` (or `proofs/Rind/`), and give each target (`X86_64`, `Aarch64`, `Armv7`, `Portable`, `Mcu`) a tiny 10–30 line instantiation file that preserves exact theorem names for `benchmarks/verified.toml`.
   - Remove the converted entries from `admin/lean-copies` / `proofs/copies.toml` and `admin/lean_foundations.py`'s `COPY_RENAMES` where superseded.
3. **Verify**:
   - Confirm `lake build` directly typechecks every converted target instantiation without `sed` preprocessing.
   - Run `just prove lean --changed`, `admin/test-lean-dependencies`, and `just ci`, verifying zero verdict regressions.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) - isolates generated outputs and replaces docstring-anchored `sed` immediately
