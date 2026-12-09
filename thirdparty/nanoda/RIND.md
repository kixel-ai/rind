# rind's fork of nanoda

This directory is rind's fork of [nanoda](https://github.com/ammkrn/nanoda_lib),
an independent Rust type checker for Lean 4 export files. `admin/prove lean`
runs its `nanoda_bin` on every group of declarations the kernel replay
exports, in place of the `nanoda_bin` 0.4.17
(`4c544ed4099c8227f07d5de77ad1e69fb0740a27`) that `leanprover/lean4:v4.36.0`
bundles. That binary gives each checking worker Rust's default stack, about
2 MiB, and has no setting to raise it, so several groups overflow it. It also
keeps unfolding a proof after the two sides' types already differ, and
`rind.aarch64.chacha20poly1305asm.sflags_flagsAdd` then passes the 8 GB cap
on one step. This revision is upstream's 0.4.33. A worker's stack is
`stack_size_bytes`, and comparing two proofs stops when their types differ
instead of unfolding them.

The `prove` dev shell builds this tree. `admin/external-kernels` calls that
binary, not the one on `PATH` after the toolchain's directory is prepended,
and passes a 64 MiB stack. `con-ron` comes from rind's fork in `thirdparty/con-ron`.

Base: `7aa17cf6d5aca6a298db935f5a317076db2d1e25`

Every file here is upstream's at that commit, unchanged, except this one and
the files below. `admin/prove lean` checks that, through
`admin/upstream nanoda`.

## Moving the base

The fork holds upstream's whole tree, so moving the base is a merge: apply
upstream's changes from the base to the new commit, which
`admin/upstream nanoda <commit>` checks out into
`.tmp/upstream/nanoda@<commit>`, resolve them against each change below,
delete a change upstream has made, and set the base above. Once the Lean
toolchain rind pins ships a `nanoda_bin` that checks every group within the
cap, delete the fork and call the toolchain's binary.

## Changed files

Each bullet names one file. The stack setting and the stop on proofs of
different types are upstream's, carried by this base; the change below is
rind's.

- `src/tc.rs` - `def_eq_succ_closed`, which `delta_try_nat` tries first on
  two closed terms when exactly one is `Nat.succ a`: it takes the other to
  weak head normal form, answers false when that is zero, and compares `a`
  with `k` when it is the literal `k + 1`. Upstream instead reduces
  `Nat.succ a` to a numeral, and on
  `rind.x86_64.mulx4x.sub_ok` (`proofs/Rind/X86_64/Mulx4xTail.lean`) `a` is
  `Nat.add` unfolded to `Nat.rec` over a literal near 2^63, which it peels
  one successor at a time: it overflows a 64 MiB stack in 13 s, and a
  1 GiB one reaches the 8 GB cap. Patched, that declaration's export checks
  in 7 s and 0.2 GB. Both answers are the kernel's own, since zero is never a
  successor and `Nat.succ` is injective.
- `src/expr.rs` - `pred_of_nat_succ_app`, the `Nat.succ` application case of
  `pred_of_nat_succ` without its literal case, which `def_eq_succ_closed`
  uses to tell a successor from a literal.
