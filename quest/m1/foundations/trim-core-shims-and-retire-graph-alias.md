# [S] Translate the AArch64 ML-KEM rejection sampler wrapper

## Goal

Check the `input.len().is_multiple_of(24)` assertion in
`rind/src/low/aarch64/mlkem_rej_uniform_vartime.rs` through Aeneas. Preserve
the existing table binding and sampler preconditions from
[PR #3277](https://github.com/kixel-ai/rind/pull/3277).

## Plan

- Translate both Rust wrappers. Leave `mlkem_rej_uniform_vartime_unchecked`
  and `MLKEM_REJ_UNIFORM_TABLE` opaque, as in `proofs/extract/x86_64.toml`.
- Replace the outer-wrapper rewrite in `admin/hol-axioms` with a binding to
  the unchecked call. Check the table argument against the generated table.
  Prove the assertion from the existing input-length premise and retire
  the outer call model in `Rind.Aarch64.MlKem.AssemblyExternal`.
- With approval, replace the existing entry in `proofs/allowed-axioms.jsonl`,
  regenerate the published axiom and replay its callers. Run
  `admin/test-hol-axioms`, `admin/ledger check`, `just prove lean --changed`
  and `just ci origin/main`.

## Waiting

- Maintainer: May the AArch64 sampler replace `rind.aarch64.mlkem_rej_uniform_vartime_generated` in `proofs/allowed-axioms.jsonl` with `rind.aarch64.mlkem_rej_uniform_vartime_unchecked_generated` to bind the assembly call directly?
  - Approve the replacement (Recommended) - Aeneas checks the Rust assertion and the assembly contract retains its length and table conditions.
  - Keep the current entry - the proof continues to rely on the quoted outer wrapper and the generator's special case.

## Hosts

- linux - Charon, Aeneas and Lean replay
