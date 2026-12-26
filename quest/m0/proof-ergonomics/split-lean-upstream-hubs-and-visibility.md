# [L] Split upstream Lean DAG hubs and enforce leaf-proof visibility hygiene

## Goal

Break the four highest-blast-radius upstream Lean hub barrels before `m1` foundation signing (while `HUMAN_REVIEWED_FOUNDATIONS` is empty, avoiding re-signing churn) and restore Lean 4 module-system private-body caching across proof modules:
1. Extract `Rind.<Arch>.SimdTypes` (`__m128i` / `__m256i` / `__m512i` definitions only, zero `Vale`/`AesInverse`/`Clmul` imports) for `TypesExternal.lean`, and eliminate the `Rind.Der.Funs` `@[discriminant]` import workaround in `TypesExternal.lean` by disambiguating/prefixing colliding `@[discriminant]` instance names during Aeneas post-processing first.
2. Split `proofs/Rind/Spec.lean` into a dependency-free `proofs/Rind/Spec/Bytes.lean` (`leNat`, `beNat`, `wordsNat`, `words32Nat`) and separate `proofs/Rind/Spec/{Nist,ChaCha,X25519}.lean` so editing `Rind.Exec.ChaCha` stops invalidating NIST, RSA, AES, SHA, ML-KEM, and ML-DSA proofs.
3. Split monolithic `proofs/Rind/<Arch>/FunsExternal.lean` into a minimal shared runtime core (`zeroise`, CPUID, `ct_equal`) plus per-family `<Family>/FunsExternal.lean`, and split `proofs/Rind/Core.lean` into stable `Core/Basic.lean` (primitives, slices, `Option`, `Result`) plus opt-in domain modules (`Core/{Iter,Num,Alloc,Fmt,Random}.lean`).
4. Add an `admin/lean-modules` visibility lint prohibiting `@[expose] public section` and `public import` on newly added leaf proof modules (with a shrink-only allowlist for existing files, migrating the split hubs and non-definition leaves off `public import`).

Non-goals: weakening theorem statements, changing Aeneas output semantics, duplicating [trim-core-hand-models](/quest/m1/foundations/trim-core-hand-models.md)'s deletion of unused `Core` models, or duplicating [decouple-clean-theorems](/quest/m1/foundations/decouple-clean-theorems.md)'s theorem-level taint decoupling.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` inner-loop & DAG audit): ✅ split all upstream Lean hubs now before `m1` foundation signing and enforce a leaf-proof visibility lint against unnecessary `@[expose] public section` / `public import` (rejected: hub splits without visibility lint; deferring `FunsExternal`/`Core` splits past `m1` signing).

Evidence (measured across 1,986 tracked `Rind.*` modules + 628 projected template copies):
- `Rind.X86_64.FunsExternal`: 133 edits in 90d (81 in 30d) × 429 tracked / 1,164 projected reverse dependents; currently `public import`s `MlKem.TypesExternal`, `Rind.Spec`, and `VerifiedGarbage.TCB.Mem`.
- `Rind.Core`: 37 edits in 90d × 875 tracked / 1,561 projected reverse dependents.
- `Rind.X86_64.TypesExternal` (51 edits/90d × 1,427 projected) `public import`s all of `Simd.lean` (`L10`, pulling `Rind.Vale` -> `Lanes` -> `Exec.Clmul` -> `AesInverse` into every x86_64 family) and `Rind.Der.Funs` (`L8`, solely as a `@[discriminant]` ordering hack).
- `Rind.Spec` (20 edits/90d × 1,624 projected) bundles byte helpers with `public import Rind.Exec.Nist`, `Rind.Exec.ChaCha`, `Rind.HolX25519`, and `Mathlib.Data.ZMod.Basic` — so editing `Rind.Exec.ChaCha` invalidates 1,626 projected modules.
- 94.9% (`1,884 / 1,986`) of tracked `Rind.*` files declare `@[expose] public section` and 84.9% (`5,154 / 6,068`) of imports are `public import`, defeating Lean 4's private-body `.olean` caching.

Implementation guidance:
1. **`TypesExternal` + `SimdTypes` + `Der.Funs` decoupling**:
   - Create `proofs/Rind/X86_64/SimdTypes.lean` holding only the SIMD carrier types (`__m128i`, `__m256i`, `__m512i`) with zero `Vale`/`AesInverse`/`Clmul` imports; have `X86_64/TypesExternal.lean` import `SimdTypes` instead of `Simd`, and import `Simd` only in AES/GHASH/ChaCha/SIMD-intrinsic modules.
   - First resolve the `@[discriminant]` global instance-name collision between `Rind.Der.Funs` and `Rind.<Arch>.Types` (such as `high.asn1.Error`) during `admin/prove`'s Aeneas post-processing—either removing duplicate colliding instances or giving `Rind.Der` distinct instance names (as `admin/prove` already post-processes Argon2's generated types)—confirm `proofs/Rind/X86_64/DerLink.lean` elaborates cleanly when importing both `Rind.X86_64.Types` and `Rind.Der.Funs`, and then remove `public import Rind.Der.Funs` from `TypesExternal.lean` so non-DER families never depend on `Rind.Der.*`.
2. **`Rind.Spec` split**:
   - Move `leNat`, `beNat`, `wordsNat`, `words32Nat`, and generic byte/limb lemmas into `proofs/Rind/Spec/Bytes.lean` (zero algorithm or Mathlib `ZMod` imports).
   - Move algorithm specs into `proofs/Rind/Spec/{Nist,ChaCha,X25519}.lean`; update `Rind.Bytes` and `FunsExternal` to import only `Rind.Spec.Bytes` so ChaCha/NIST/X25519 edits never invalidate unrelated families.
3. **`FunsExternal` & `Rind.Core` modularization**:
   - Keep root `proofs/Rind/<Arch>/FunsExternal.lean` limited to cross-family runtime externals (`zeroise`, CPUID, `ct_equal`), moving family-specific `opaque` declarations and imports (`MlKem.TypesExternal`, `VerifiedGarbage.TCB.Mem`, etc.) into per-family `<Family>/FunsExternal.lean` modules.
   - Split `proofs/Rind/Core.lean` into `proofs/Rind/Core/Basic.lean` (stable primitives, slices, arrays, `Option`, `Result`) plus opt-in `proofs/Rind/Core/{Iter,Num,Alloc,Fmt,Random}.lean`, updating family `TypesExternal`/`FunsExternal` modules to import only the `Core/*` slices they actually reference.
   - Update module-path references in `admin/lean-reviewed`, `admin/lean_foundations.py`, `admin/lean-copies`, and `admin/spec-tests/src/core_models.rs` (note: `admin/lean_foundations.py` and `admin/lean-reviewed` are under `.github/CODEOWNERS`, requiring `@kixelated` approval per `CONTRIBUTING.md#signed-foundations`).
4. **Leaf-proof visibility lint (`admin/lean-modules`)**:
   - Add a check in `admin/lean-modules` rejecting `@[expose] public section` and `public import` on newly added leaf proof modules (modules that declare only theorems/lemmas and no shared types/specs/axioms) outside a shrink-only allowlist (`admin/lean-visibility-allowlist`), and convert the split hub dependents + representative leaf families to non-public `import` / private proof sections.
   - Add negative tests in `admin/lean-modules-test` verifying that adding `@[expose] public section` or unnecessary `public import` to a new leaf proof fails cleanly.
5. **Verify**:
   - Verify statically that editing `Rind.Exec.ChaCha`, `Rind.X86_64.Simd`, `Rind.Der.Funs`, or `Rind.X86_64.MlKem.TypesExternal` reaches only its own family (reducing blast radius from 800-1,600 modules to <100).
   - Run `just prove lean --changed`, `admin/lean-modules-test`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean elaboration and kernel replay run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Break the cross-arch RindIsa.Proven to Abi assembly diamond](/quest/m0/proof-ergonomics/decouple-assembly-abi-diamond.md) - breaks the assembly-side upstream hub
- [Trim unused and avoidable stdlib hand-models from Rind/Core.lean](/quest/m1/foundations/trim-core-hand-models.md) - trims `Core.lean` models before/alongside splitting `Core/` (check open PR [kixel-ai/rind#2832](https://github.com/kixel-ai/rind/pull/2832) before touching `proofs/Rind/Core.lean`)
- [Maintainer reviews and hash-pins the foundations of today's live checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - benefits from landing these module splits before signatures are pinned
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - complementary theorem-level decoupling
