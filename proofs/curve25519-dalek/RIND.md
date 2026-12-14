# curve25519-dalek

`admin/import-dalek` copies the Lean dependencies of rind's X25519 and
Ed25519 proofs from [BAIF's fork](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/f6351dfe59cdd894f94260bc66de33d6bff8e6f6/curve25519-dalek/lean).
Run `admin/upstream curve25519-dalek` and
`admin/import-dalek .tmp/upstream/curve25519-dalek` to regenerate this tree.

`Curve25519Dalek` is BAIF's Aeneas translation. `admin/prove dalek` compares
the definitions reached by armv7 and portable Ed25519 and armv7 X25519
against a translation of the crates.io release using rind's Aeneas revision.
Lake builds the unchanged definitions
with that revision's Lean library in rind's workspace.

## Local changes

`admin/import-dalek` pins the original SHA-256 of each edited file.

- `Proofs/Helpers/Coords.lean` proves the four `toXZ_toU` lemmas via a
  field-generic equality to avoid reducing division in `ZMod p` during replay.
- `ForHumans/Specs/External/Core.lean` puts BAIF's models in
  `Curve25519Dalek` to avoid duplicate declarations with `Rind.Core`.
- `ForHumans/Specs/External/Alloc.lean` puts the vector iterator in the
  same namespace and proves `RustAx.alloc` using Aeneas's slice iterator.
