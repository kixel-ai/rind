# Hand models

The hand models [the hand-model quest](/quest/m4/aeneas-fn-pointers.md)
retires stay until Aeneas translates the Rust they quote: the dispatch models,
`DigestDispatch`, `DigestAlgorithm`, `HmacDispatch`, and `EcdsaDispatch`, on
function pointers
([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500));
`X86_64`'s `AesGcmModel` and `GhashModel`, and `X86_64`'s
`FunsExternal`'s `zeroise`
on raw pointers, whose model is merged only into a side branch
([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)), `ptr::eq`,
`transmute`, and zipped iterators
([#1053](https://github.com/AeneasVerif/aeneas/issues/1053)).
`Poly1305Blocks` relates the scalar state to VG's streaming
Poly1305 update wrappers.
`X86_64/MlKem`'s
`AssemblyExternal`'s `MLKEM_REJ_UNIFORM_TABLE` and `Aarch64/MlKem`'s
`AssemblyExternal`'s `mlkem_rej_uniform_vartime` on its table, too long a
literal for Lean to elaborate; and the `Held` hypothesis on `Cell`, which
Aeneas models as pure
([#1525](https://github.com/AeneasVerif/aeneas/issues/1525)); and
`Rind/Core/` on the other standard-library items, which Aeneas's library
has no model of. `{X86_64,Aarch64}/MlKem/AssemblyExternal` models `mlkem_keygen_interleaves`
because the translation leaves `crate::low` opaque. `{X86_64,Aarch64}/ChaCha20/FunsExternal`
models `VgState::uninit` as returning bytes no proof can read, since Rust does not
say what they are. Each `Rsa/TypesExternal` and `Rsa/FunsExternal` but the
microcontrollers' models `WaitOnce`, the atomic cell an RSA public key keeps its encoding in, as the
placeholder its constructor takes.

## Shared Rust types and core operations

`Rind.Shared.Types` translates the error enums, `KeyRejected`, `ObjectId`,
`sec1::Decoded`, RSA components and ML-DSA's private key in the parent
`rind` namespace. Normalization rejects a different declaration under
the same name, including a different discriminant attribute. Only the
key families import `Rind.Der.Exports`, which makes the translated
functions available at the same paths without converting results. Aeneas
translates `Curve::oid` and the call to `ObjectId::clone`.

The remaining models supply operations missing from the pinned Aeneas library.

- `Core.Basic` supplies slice views and write-back, option borrows, trait
  methods and `ManuallyDrop`. `Core.Alloc` connects owned byte buffers to
  slice views and models `Vec` extension, including the write-back and
  length checks the AEAD and cipher proofs use.
- `Core.Num` supplies numeric conversions, nonzero operations and rounding.
  It also proves arithmetic lemmas about Aeneas's operations. Formatting
  calls in `Core.Fmt` stay opaque because proofs do not use their results.
- `FunsExternal` leaves the system draw opaque. `Core.Random` projects its
  length-preserving borrow to the translated slice signature. Witnesses use
  both the return condition and that length, even on an error.
- `Hide` models empty assembly and `black_box` once for all four targets.
  The arithmetic proofs need their identity semantics. The quote check
  covers each Rust body, including a 64-bit word passed as two halves.
- Target externals leave CPU feature tokens, entry and dispatch checks,
  and assembly calls opaque. Portable and Mcu translate the entry guard
  type so the differential tests can construct it. The constructors stay
  opaque to proofs. Where a proof needs a wipe to return, the
  returned bytes stay opaque. The translated code cannot express the
  raw-pointer writes or the inline assembly.

The AEAD, QUIC, and HKDF key APIs pick their algorithm by type, so Aeneas
translates them whole, the `Sealer` and its key borrow included. Key agreement,
HPKE, RSA, and OAEP `match` on enums, so Aeneas translates their dispatch too.
`Rind/X86_64/HpkeSetup.lean` models only `agreement::PublicKey::from_spki`,
over DER's own translation.
The signature API's `ecdsa::KeyPair` reaches each curve's code, and
`ecdsa::PublicKey` each ECDSA key's parser and verifier, through function
pointers; `Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also
writes for aarch64, models them for P-256 with SHA-256, P-384 with SHA-384, and
P-521 with SHA-512, each with fixed-length signatures, and verification on each
curve with any of the three hashes and either encoding.

`admin/prove` fails if a hand model's quote no longer matches the source, if
the source names `Ops` outside the dispatch models' quotes, if it builds a
digest `Algorithm` outside `DigestAlgorithm.lean`'s, or if `signature/ecdsa.rs` mentions `Key::` or
`EcdsaKey::`, clones a `Key`, builds a `VerifyOps`, `EcdsaOps`, or
`EcdsaPair`, or reads an `ops` outside `EcdsaDispatch.lean`'s.

## Run against the compiled Rust

A quote only shows that the Rust a model was written from has not changed.
These requests run the model and rind on the same input and compare every
result, error and written buffer. `admin/spec-tests` runs each on fixed,
boundary and random inputs ([spec tests](spec-tests.md)).

| Request | Hand models |
| --- | --- |
| each name in `core_models.rs` | `Rind/Core` |
| `digest-model` | `DigestAlgorithm`, `DigestDispatch` |
| `hmac-model` | `HmacDispatch` |
| `hkdf-model` | `Kdf`'s externals |
| `pbkdf2-model` | PBKDF2's `Keyed.chain` |
| `rsa-model` | the translated RSA API's loading and verification, using the shared DER decoders |
| `der-model` | the shared DER decoders with x86_64's translated curve OIDs |
| `poly-words` | `Mcu/WordCast` |

`digest-model` to `pbkdf2-model` run Portable's translation and `rsa-model`
MCU's. `admin/prove` generates every target's copy of those models from x86_64's file, over that target's own kernels.

A model that proofs must not see through, such as the entry guard, is an
`opaque` with a value: compiled code runs the value and no proof can use it.

`ReuseCache`'s atomics and `UnsafeCell` have no model. Aeneas translates the
rest of it, and `Rind/ReuseCache/TypesExternal.lean` states what the proofs
assume of the type and of its six methods over those two. A use calls each of
the six at most once, so no proof can rest on two calls agreeing, which other
threads could make untrue. `cargo test -p rind-loom` checks the assumptions
against the Rust, over every interleaving of two threads. A ✓ that rests
on them carries footnote ⁶.

The contract holds for any invariant of a cache, but only if all its uses take
the same one, which it cannot say. So it is private, and each key type has one
module that names its cache's invariant and proves the cache's calls against
it. `admin/lean-modules` refuses any other module that opens the contract, and
`Rind/ReuseCacheTest.lean` checks that a theorem cannot name another
invariant.

Nothing runs these, for the reason given:

- **They call assembly, which Lean only declares**: `EcdsaDispatch`, `AnyKey`,
  the VG wrappers (`VgAesCtr`, `VgRsa`, PBKDF2's), and
  `Rsa/AssemblyExternal`'s length guards.
- **They have no value to compare**: `VgState::uninit`, and `WaitOnce::new`, an
  empty cell no translated function reads.
- **[Their epic](/quest/m1/foundations/simd-to-asm/README.md) or its splits
  replace them first**: assembly replaces the SIMD ones, `AesGcmModel` and
  `GhashModel`.
