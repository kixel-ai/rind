# [L] Check x86_64 flag definedness against upstream HOL Light

## Goal

Fail `admin/prove cosim` if Lean defines a flag that upstream s2n-bignum's
HOL Light x86 model leaves undefined or gives a different value. Hardware
cosimulation alone can agree with a particular CPU's choice of an undefined
flag. Split from [x86_64 directed cosimulation](https://github.com/kixel-ai/rind/pull/1868).

## Plan

Decided 2026-12-12 (maintainer, /quest-run): Split the HOL flag check from
directed CPU cosimulation. The CPU check shares one fixed matrix across
VG and rind, crossing pairwise GPR boundaries with all 16 flag inputs
and varying vectors, masks and memory placements on existing encodings.
It tries unaligned addresses even for aligned forms, skips and counts
model faults once and requires runnable cases in every block. It caps
images for the stream size and 90-minute job, without synthetic aliases,
exhaustive masking modes or per-instruction reports.

The HOL check is implemented. `vg-cosim --hol-flags` writes 308 cases from
the VG and rind encoders and models. On x86_64, `admin/prove vg` compares the
output to the committed fixture. Lean model faults are omitted. The matrix
uses zero, one and larger shift counts where modeled and tests multiply
with and without overflow. The models have no scalar bit scans.

`admin/prove cosim` replays four bounded shards against the
`admin/upstream s2n-bignum` checkout, with pinned mnemonic and width
coverage, exact GPR results, and a residue of `T` for each Lean-defined
flag. It fails on a missing decode or unfinished step, and on unknown
or stale allowlist entries. The ledger records BTR's ZF disagreement.

The local fixture check and all four HOL flag shards passed. The existing
CPU campaigns in the full local `admin/prove vg` and `admin/prove cosim`
runs are still in progress.
