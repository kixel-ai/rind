# [S] Trim Core/FunsExternal shims and DerLink

## Goal

Every ✓ carries footnote ⁶, since each proof reaches some Lean written by hand for Rust that Aeneas does not translate. Remove or translate the avoidable ones, so that ⁶ marks only proofs over models that matter, and some ✓s need no footnote:

1. The small shims in `Rind.Core.{Basic,Num,Alloc,Fmt,Random}`, `Rind.Hide`, `Rind.FunsExternal`, and `Rind.*.{FunsExternal,TypesExternal}`—including deleting the four unused empty `proofs/Rind/{Aarch64,Mcu,Portable,X86_64}/Aes/TypesExternal.lean` stubs left by [PR #3312](https://github.com/kixel-ai/rind/pull/3312) (confirming Charon/Aeneas extraction does not regenerate them).
2. `Rind.*.DerLink`, which only converts between two translations of the same Rust types.
3. Translating AArch64 `mlkem_rej_uniform_vartime`'s `assert!(input.len().is_multiple_of(24))` wrapper ([PR #3277](https://github.com/kixel-ai/rind/pull/3277)) through Aeneas by leaving only `mlkem_rej_uniform_vartime_unchecked` and `MLKEM_REJ_UNIFORM_TABLE` opaque (`--opaque ...::MLKEM_REJ_UNIFORM_TABLE`, matching `proofs/extract/x86_64.toml:165`), updating the hard-coded outer wrapper rewrite at `admin/hol-axioms:2518`, and restating the generated axiom as `_unchecked_generated` (noting that any new entry in `proofs/allowed-axioms.jsonl` requires maintainer approval per `AGENTS.md`).

Non-goals: duplicating [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)'s deletion of `*DigestDispatch`, or [der](/quest/m2/tcb/spec-grounding/der.md)'s deletion of `Rind.Der.FunsExternal`.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ plan this `[S]` quest to shrink the shims (rejected: leaving shim sprawl untouched). [#3224](https://github.com/kixel-ai/rind/pull/3224) already deleted `Graph.alias()` and the signed table, the quest's other half.

Amended 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ fold AArch64 `mlkem_rej_uniform_vartime`'s `assert!` Aeneas translation (following `x86_64`'s `_unchecked` split plus `--opaque ...::MLKEM_REJ_UNIFORM_TABLE` from `proofs/extract/x86_64.toml:165`, updating `admin/hol-axioms:2518`, and flagging any new `proofs/allowed-axioms.jsonl` entry for maintainer approval) and deleting the four unimported `proofs/Rind/*/Aes/TypesExternal.lean` stubs (`#3312`) into this trust-shrinking quest rather than creating a separate `m0` quest (rejected: adding an urgent `m0` quest when `mlkem_rej_uniform_vartime_generated` already requires `input.length % 24 = 0`).

1. **Trim the shims and unused stubs:** list what each ✓'s statement reaches in [the hand models](/admin/lean_foundations.py) with `admin/lean_dependencies.py --reach`. Replace each shim with Aeneas's own model, translated Rust, or an `opaque` where no proof needs its value, delete the four unused `proofs/Rind/{Aarch64,Mcu,Portable,X86_64}/Aes/TypesExternal.lean` stubs (confirming extraction does not regenerate them), translate AArch64 `mlkem_rej_uniform_vartime`'s outer `assert!` wrapper by making only `mlkem_rej_uniform_vartime_unchecked` and `MLKEM_REJ_UNIFORM_TABLE` opaque (updating `admin/hol-axioms:2518` and obtaining maintainer approval if `proofs/allowed-axioms.jsonl` gains a new `_unchecked_generated` entry), and record why any remaining shims must stay.
2. **Eliminate `DerLink`:** share the `asn1` and `error` types across Aeneas's extraction groups, so `rind.der.*` and `rind.<target>.*` are one translation.
3. **Validate:** run `admin/test-lean-dependencies`, `admin/ledger check`, `just prove lean --changed`, and `just ci`, and report how many ✓s still carry footnote ⁶, before and after.

## Hosts

- linux - runs Charon/Aeneas extraction, `admin/test-lean-dependencies`, and `just prove lean --changed` on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - separately deletes the 17 `*DigestDispatch`/`DigestAlgorithm` shims
- [Rule on the DER schemas rind states over EverParse](/quest/m2/tcb/spec-grounding/der.md) - separately retires `Rind.Der.FunsExternal`
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - sibling `admin/` and `site/` pruning quest
