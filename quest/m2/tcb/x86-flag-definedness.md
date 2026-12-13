# [S] Check x86_64 flag definedness against upstream HOL Light

## Goal

Fail `admin/prove cosim` if Lean defines a flag that upstream s2n-bignum's
HOL Light x86 model leaves undefined or gives a different value. Hardware
cosimulation alone can agree with a particular CPU's choice of an undefined
flag. Split from [x86_64 directed cosimulation](https://github.com/kixel-ai/rind/pull/1868).

## Plan

Landed in [#1887](https://github.com/kixel-ai/rind/pull/1887): `vg-cosim
--hol-flags` writes fixed register-only cases from VG's and rind's models,
`admin/prove cosim` replays them on the pinned upstream HOL Light model, and
any mismatch fails, with no allowlist.

Decided 2026-12-13 (maintainer, #1887): the one known mismatch, 64-bit `btr`
keeping ZF in VG's model where HOL Light leaves it undefined (Intel leaves
ZF unaffected, AMD leaves it undefined, and rind supports both), is fixed in
VG's model, not allowlisted. What remains once VG's model is fixed: move
`admin/import-vg`'s REV to that model, re-vendor it with
`admin/import-vg-models`, regenerate `proofs/hol-light/x86_flag_cases.tsv`
with `admin/prove vg` (BTR's rows drop ZF from the defined mask), and run
`admin/prove cosim` to see the replay pass.

## Waiting

- pyca/verified-garbage: `execBtr` in `lean/VerifiedGarbage/TCB/X86_64/Gpr.lean` passes `s.zf` (ZF kept) and must pass `none` (ZF undefined), with VG's proofs that use `btr` still checking; verify by reading `execBtr` at VG's main.
