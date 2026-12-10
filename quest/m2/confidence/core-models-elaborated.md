# [S] check-core-models inspects Lean's elaborated .olean environment

## Goal

Replace the regex lexer in `admin/spec-tests/check-core-models` with an inventory read from Lean's elaborated `.olean` environment after `lake build`, deleting the regex lexer outright so declaration placement, native-endian placement, and differential-test coverage all read the same elaborated inventory. Keep the pre-build `Portable`/`Mcu` transitive-import check ahead of `lake_build` in `admin/prove lean`, run the elaborated declaration and native-endian checks after `lake_build` in the same per-push job, and run `coverage` where `.olean`s exist (`admin/prove spec-server`) rather than in `prove.yml`'s `spec-tests` rows that take a prebuilt `SPEC_TESTS_SERVER` without `.olean`s. Non-goals: changing which models `admin/spec-tests` tests, or folding compiler-override auditing ([olean-tcb-audit](/quest/m2/confidence/olean-tcb-audit.md)) into `check-core-models`.

## Plan

Decided 2026-12-10 (maintainer, `/quest-run` import of [#1730](https://github.com/kixel-ai/rind/issues/1730)): ✅ plan as an `[S]` quest in `quest/m2/confidence/`, requiring [core-models-guard-hardening](/quest/m2/confidence/core-models-guard-hardening.md) ([#1729](https://github.com/kixel-ai/rind/pull/1729)); list declarations from Lean's elaborated `.olean` environment after `lake build` and delete the regex lexer outright, moving `coverage` to the `.olean` inventory too (rejected: keeping the regex lexer for `coverage`'s `Core.lean` listing; closing the issue).

- **Elaborated `.olean` inventory helper.** Add a small Lean script (e.g. `admin/spec-tests/list-core-models.lean`, run with `lake env lean --run` from `proofs/` and hashed into `lean`'s `result_key` in `admin/prove`) following `admin/kernel-replay.lean`'s `readModuleDataParts` pattern:
  - Read each module's `.olean`, `.olean.server`, and `.olean.private` parts independently without importing conflicting targets into one environment, failing if any expected module's `.olean` (or `.olean.private` for `isModule` files) is missing.
  - Drive completeness from Lake's module list (`lake query --text Rind:modules` for `admin/prove lean`, and `Rind.Core` + `Rind.CoreLittleEndian` for `coverage`), failing if any expected module is absent instead of silently dropping it.
  - Emit `(module, canonical_name, kind)` records (JSON or TSV) for non-theorem, non-internal declarations (`defn`, `opaque`, `axiom`, `induct`, excluding `ctor`/`rec`/`quot`), using Lean's own predicates (`Lean.Name.isInternalDetail`, `Lean.isAuxRecursor`, `Lean.isNoConfusion`, `Lean.isProjectionFn`, `Lean.isMatcher`; for `coverage` over `Rind.Core` and `Rind.CoreLittleEndian`, which do not conflict, import them into one `Environment` so `structure` auxiliaries like `ctorElim`/`ctorElimType` and `partial_fixpoint` auxiliaries are filtered by Lean itself rather than a hand-maintained suffix list). Preserve the canonical name for reporting and also normalize `_private.<module>.<n>.` prefixes (via `Lean.privateToUserName?`) so private declarations cannot evade the check.
- **Placement and native-endian checks (in `admin/prove lean`, after `lake_build`).**
  - Keep the pre-build `Portable`/`Mcu` transitive-import check (`check-core-models imports` or `endianness`) before `lake_build` so import-graph violations still fail before compiling.
  - Delete `LEX`, `BLOCK`, `DECL`, `lean_code()`, and the `git ls-files` source scan from `admin/spec-tests/check-core-models`.
  - After `lake_build` in `admin/prove lean`, run the elaborated check over all `Rind:modules`:
    - Verify `ENDIAN_MODELS` (`core.num.U64.to_ne_bytes`, `core.num.U64.from_ne_bytes`, `core.num.U64.to_be`) live in `Rind.CoreLittleEndian` and no declaration in `Rind.Core` matches `NATIVE_ENDIAN` (`(?:_ne_bytes|\.(?:to|from)_(?:be|le))$`).
    - Keep Aeneas-generated `*.Funs` and `*.Types` translation modules in the `.olean` completeness inventory, but apply the hand-written placement rule only to non-generated modules (excluding `Rind.Core`, `Rind.CoreLittleEndian`, and `*.Funs`/`*.Types`), since Aeneas legitimately emits dictionaries and rind trait impls on core types inside `*.Funs` (for example `rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice`, `rind.der.core.option.Option.Insts.RindHighAsn1Type` + `.TAG`/`.parse_with_tag`, and `rind.armv7.core.num.error.TryFromIntError.Insts.CoreFmtDebug`).
    - In every checked hand-written module, match any standard-library declaration name, whether at root (`core.*`, `alloc.*`, `<Unqualified>.Insts.(Core|Alloc).*`) or inside a `rind.<...>.` target namespace (`rind.<...>.core.*`, `rind.<...>.alloc.*`, `rind.<...>.<Unqualified>.Insts.(Core|Alloc).*`). Keep the `P.Insts.CoreOpsFunction*` `UPSTREAM.md` error message.
    - Preserve the `core.core_arch.*` allowance deliberately and scope it to the two intrinsic-model modules (`Rind.Aarch64.Neon` and `Rind.X86_64.Simd`), not arbitrary modules.
    - Pin the four existing target-local `opaque` exceptions by exact `(module, canonical_name, kind)` tuple and fail if any allowlist entry is stale:
      - `("Rind.Der.FunsExternal", "rind.der.core.option.Option.Insts.CoreFmtDebug.fmt", "opaque")`
      - `("Rind.Der.FunsExternal", "rind.der.core.option.Option.Insts.RindHighAsn1Type.encoded_len", "opaque")`
      - `("Rind.Der.FunsExternal", "rind.der.core.option.Option.Insts.RindHighAsn1Type.encode_with_tag", "opaque")`
      - `("Rind.Armv7.FunsExternal", "rind.armv7.core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt", "opaque")`
- **Differential-test coverage check (in `admin/prove spec-server`).**
  - Move the `cargo run --release --locked -q -p spec-tests -- --list-core-models | admin/spec-tests/check-core-models coverage` pipeline out of `spec_tests()` (where `.github/workflows/prove.yml`'s `spec-tests` job passes a prebuilt `SPEC_TESTS_SERVER` with no `.olean`s) into `spec_server_build()` right after `lake_build spec-server` (which already runs in `nix develop .#prove` with Cargo, builds `Rind.Core` and `Rind.CoreLittleEndian` `.olean`s once for `spec-server-build`, and is also called by local `admin/prove spec-tests` runs without `SPEC_TESTS_SERVER`).
  - Read `Rind.Core` and `Rind.CoreLittleEndian` definitions from the same `.olean` inventory (filtering to `defn` models, excluding `getrandom.*` opaques and `structure` types, so the executable set matches the registered differential models minus `NON_EXECUTABLE`) and keep the differential-test registration check separate from placement.
- **Negative verification.** Before restoring scratch edits, verify the elaborated check catches each lexer bypass from [#1730](https://github.com/kixel-ai/rind/issues/1730) (`'"'` char literal before a misplaced `def`, `def Insts.CoreFooBar.baz` inside `namespace Shared0Slice`, `def «core».num.U8.extra`, an unlisted target-local `opaque` or `instance`, a `.Insts.Alloc*` decl, and a misplaced model in a non-`FunsExternal.lean` module), rejects a missing `.olean` module, and passes unmodified `admin/prove lean` and `admin/prove spec-server`.

## Required

- [check-core-models catches new native-endian models and shadowing on every push](/quest/m2/confidence/core-models-guard-hardening.md) - lands the native-endian name guard, per-push wiring, and niche-clone cleanup this builds on

## Closes

- [#1730](https://github.com/kixel-ai/rind/issues/1730)

## Related

- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m2/confidence/olean-tcb-audit.md) - also inspects `.olean` parts directly with `readModuleDataParts`
