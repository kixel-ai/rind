## curve25519-dalek's proofs

[Beneficial AI Foundation](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork)
(BAIF) proves curve25519-dalek's serial backends in Lean, through Charon and
Aeneas. rind vendors and checks the proofs of the operations X25519 and
Ed25519 call on armv7 and the portable backend. `admin/import-dalek`
follows the imports of the
individual proof modules and copies the translation, specs, lemmas and
license into [curve25519-dalek/](../curve25519-dalek/RIND.md). Its hash-pinned edits
isolate external models that also occur in `Rind/Core.lean`, prove
`RustAx.alloc` from Aeneas's slice iterator and prove a Montgomery
coordinate equality over any field to keep kernel replay from unfolding
division in `ZMod p`. They leave the generated
`Curve25519Dalek/Types.lean` and `Funs.lean` unchanged. `admin/regenerate`
and `admin/prove dalek` check the entire import.

Lake builds these modules with rind's Lean and Aeneas libraries and its
[elliptic-curve fork](../elliptic-curve/RIND.md). The full `admin/prove lean`
replays them through Lean's kernel and audits their compiled axioms.
`Rind/Armv7/Dalek.lean` pins the proved
iterator contract and the remaining assumptions `RustAx.subtle` and
`RustAx.zeroize` from the [ledger](ledger.md#tcb--axiom-ledger).
The Ed25519 and X25519 public-key proofs use only `RustAx.subtle` of
those two. X25519 agreement also uses `RustAx.zeroize` for the ladder.
Portable X-Wing key generation uses only `RustAx.subtle`, while
encapsulation and decapsulation use both contracts.
These are functional contracts. They give no guarantee about timing or
physical memory erasure.

`Rind/Armv7/Curve25519/TypesExternal.lean` uses BAIF's `32bit-tables` Edwards point,
with its own `toPoint`, curve equation and limb bounds.
`FunsExternal.lean` calls the vendored functions, copying the bytes and
choice flag between the two translations of `Scalar` and `CtOption`.
`Dalek.lean` derives the step rules for Montgomery multiplication,
Edwards decompression, compression, negation, base and double-scalar
multiplication, scalar reduction from 32 and 64 bytes, canonical decoding,
multiplication and addition from their checked theorems.
`Rind/DalekEdwards.lean` proves, with no axiom, that BAIF's group of Edwards
points is `Rind/Ed25519Group.lean`'s, and that its encoding and lenient
decoding are `Rind/Ed25519.lean`'s on the encodings rind passes it.

BAIF's theorems are about its translation of the fork's source, and rind
builds the crates.io release, so `admin/prove dalek`, which `admin/prove
lean` runs, checks that the two are the same code. It translates the release
with rind's Charon and Aeneas, checking that the translator's revision
matches Lake's Aeneas library. BAIF used an older translator for its fork.
Both translations use BAIF's patches, Charon options, four configurations
and the features rind's manifest asks of dalek. `admin/dalek-closure`
checks every definition these functions reach on armv7 (32-bit with
precomputed tables) and portable X25519 and Ed25519 (32- and 64-bit with precomputed
tables) against the vendored translation Lake compiles. For the 64-bit
field, the release computes the limbs of 16p with a const function. Before
translation, the driver writes the limbs out as BAIF does and adds a Rust
const assertion checking each limb against the original initializer.
There are no exceptions to the text comparison. A patch
that does not apply to the release is reported and skipped, so a
definition it would have changed fails that comparison if the roots reach it.
One patch writes the code of the ladder's `mul_bits_be` and `bits_le` into
their caller, so the comparison reads BAIF's copy: `admin/prove`'s
`dalek_copied` names them, and their source must be the fork's. The
filename and SHA-256 of every translation patch are pinned alongside
`dalek_copied`. A patch change requires reviewing what the roots reach
before updating those pins.
