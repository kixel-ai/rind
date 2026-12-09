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

Each bullet names one file.

- `vendor/aeneas` - left out. Upstream's Aeneas submodule, which only
  upstream's proof build reads; a submodule inside rind's tree would need its
  own checkout, and building the checker does not.
