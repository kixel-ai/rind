# rind's fork of con-ron

This directory is rind's fork of [con-ron](https://github.com/leanprover/con-ron),
the Rust port of the Lean checker con-leche, verified against it with Aeneas.
`admin/prove lean` runs its `con-ron` on every group of declarations the
kernel replay exports, in place of the `con-ron` that
`leanprover/lean4:v4.36.0` bundles. That binary was built from a revision of
September 2026, before upstream gave the checker's loops 2^62 fuel, and on
group 1 it stops with exit 3 and `fuel exhausted: whnfCore` at
`curve25519.Ristretto.mapRepField_equation`. This revision is upstream's
master of 2026-12-08, which accepts that export (70,615 declarations in
9.5 s and 0.5 GB).

Upstream's checker declines every axiom beyond Lean's own (`propext`,
`Classical.choice`, `Quot.sound`, the compiler-trust family), with exit 2,
so it could not check any export that rests on rind's pinned upstream axioms
(s2n-bignum's HOL Light theorems, Vale, aws-lc, `bv_decide`'s certificates).
Its `--compare` justifies an axiom only with a proof from a solution file,
which those pins lack. rind's first change adds `--permitted-axioms=FILE`,
the counterpart of `nanoda_bin`'s `permitted_axioms`: `admin/external-kernels`
passes each export's pinned axioms, the list it gives `nanoda_bin`, and
con-ron installs each after checking its type as it checks any axiom's. An
axiom the file does not name still declines. A run with the flag is outside
upstream's soundness theorem, which admits no such axiom; every other check
it makes is upstream's `--verified`.

The second change lets con-ron read those exports at all. `bv_decide`'s
axioms carry their LRAT certificate as a string literal of millions of
characters, which upstream's reader copies one stack frame per character:
on `rind.armv7.gcm_mul32_nohw_spec.mvcgen_spec` it overflowed the 1 GiB
checking stack in 5 s, and needed a 16 GiB stack and 13 GB resident to
finish. With a loop, that export checks in 4.8 s and 1.9 GB.

The `prove` dev shell builds this tree's `con-ron` crate.
`admin/external-kernels` calls that binary, not the one on `PATH` after the
toolchain's directory is prepended.

Base: `27711c4d1d27fbde2db91f499705f6bb8f504dde`

Every file here is upstream's at that commit, unchanged, except this one and
the files below. `admin/prove lean` checks that, through
`admin/upstream con-ron`.

## Moving the base

The fork holds upstream's whole tree, so moving the base is a merge: apply
upstream's changes from the base to the new commit, which
`admin/upstream con-ron <commit>` checks out into
`.tmp/upstream/con-ron@<commit>`, resolve them against each change below,
delete a change upstream has made, and set the base above. Once the Lean
toolchain rind pins ships a `con-ron` that checks every group, delete the
fork and call the toolchain's binary.

## Changed files

Each bullet names one file. The three code changes are rind's.

- `vendor/aeneas` - left out. Upstream's Aeneas submodule, which only
  upstream's proof build reads; a submodule inside rind's tree would need its
  own checkout, and building the checker does not.
- `crates/con-ron-core/src/arena/check_decl.rs` - `PERMITTED_AXIOMS`, a set
  of names the binary fills once before checking, and `permitted_axiom`. In
  `check_axiom_decl_rest`, the last arm, which upstream makes a decline for
  any other axiom, installs the axiom instead when the set names it (its
  components joined by `.`). By then `check_axiom_decl_std` has checked the
  axiom's name, universe parameters and type, as for every axiom, and a
  standard axiom's name with another type still declines first. Unset, the
  set is empty and the checker is upstream's.
- `crates/con-ron/src/bin/con-ron.rs` - `take_permitted_axioms`, which takes
  `--permitted-axioms=FILE` (one name a line) out of the arguments before
  upstream's verified driver parses them, fills `PERMITTED_AXIOMS`, and
  prints how many axioms it permits, outside the soundness theorem. It
  refuses a second file and `--schedule`, whose workers are other
  processes the list would not reach. The help lists the flag.
- `crates/con-ron-core/src/kernel/core_types.rs` - `code_points_from`, a
  loop where upstream's recursion took a frame per code point. It pushes the
  same code points in the same order, so `code_points` returns what it did.
