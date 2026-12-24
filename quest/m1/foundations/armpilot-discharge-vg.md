# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

**Done**

Every form in the AArch64 inventory refines Arm's Sail model, and every
registered routine lifts from its loaded words to the machine's own
word-by-word runs through RET, or for an inline block to its end. Git history holds the slices.
[`proofs/README.md`](/proofs/README.md) describes the lifts:

- `LoadedCode.paired` covers placed, call-free RindIsa functions. `SailRun` is
  the run relation an ABI rule reads in place of RindIsa's `Exec`, and
  `SailBlock` the one for an inline block, which ends at the word after it.
- `Rind/AssemblyAxiom.lean` requires those relations, and their leakage claims,
  of every AArch64 routine it binds.
- The `Direct` theorems and `block_direct` cover the VPAES callers, and
  `VgRoutines`' `OnSail` theorems every VG registration.
- `Bignum.Contract` covers the eight inline bignum blocks, whose arithmetic
  stays in HOL Light.
- `admin/linked-words` checks the image assumptions against rind's own link.

`aapcs64_call.rsamont`, `aes`, `aesgcm`, `aesgcmshort`, `argon2`, `ghashneon`,
`ghashpmull`, `pointselect`, `compare`, `mixadd`, `mldsa`, `chacha20poly1305`,
`sha1`, `sha256` and `vpaes` read Sail runs, and the generated `ct_compare_bytes`
axiom comes from them. RindIsa's instruction semantics are no longer trusted for
RSA's Montgomery products, the eight-way AES-192-GCM kernels, short AES-GCM
messages, aws-lc's VPAES key setup, single blocks, CTR and CBC, Argon2's
compressors, either GHASH's key setup and block hashing (`gcm_init_*` and
`gcm_ghash_*`), P-521's comb row select (`bignum_aff_point_select_p521_neon`),
the P-256 and P-384 mixed additions, ML-DSA's three inner products, the
comparisons behind `ct_equal`, aws-lc's NEON ChaCha20-Poly1305, or any SHA-256
block function (`_hw`, `_nohw` and `_x4`), which TLS 1.3, HMAC, HKDF and
SLH-DSA's SHA2 sets rest on. No axiom under AES-GCM's proofs reads `Exec` any
more. The three VG axioms behind AES-192 without SHA3 name no run: they restate
contracts VG proves over its own `Exec`.

The AES, `aesgcm`, `aesgcmshort`, `argon2`, `compare`, `ghashneon`, `ghashpmull`, `mixadd`, `mldsa`,
`pointselect`, `rsamont`, `sha1`, `sha256` and `vpaes` rules, and the `vg*` rules other than `vgpbkdf2`, read no RindIsa program,
encoder or VG state either: a call names the Rust computation, its `CallDesc`, the
release build's words and `ArmPilot`, our Lean model generated from Sail's Arm
specification, running them (the design below).

`CallDesc.possible` in `Aapcs64Possible.lean`, and `CallDesc.possible_with` in
`Aapcs64ResultProof.lean`, prove that every call over release words has an entry
state, a loaded machine in that state, which `SailRun` is vacuous without, and a
readback. That
needed a bound on the slices, below 2^63 bytes in total: no memory holds the
2^64 - 64 bytes the axioms used to allow beside the scalar SHA-256 routine's
144-byte frame.
`SailLink.lean` links objects into one image, resolving the BL, ADRP and ADD
relocations rind's encoder emits, and gives a machine at each. `linked_alone` serves a call-free function or an
inline block. `plain_placed` places a long straight-line block in one pass, where
`placedInline` is quadratic in its length, and `plain_words` compares one with
the release words.

`vpaes` calls helpers, and key setup's leave a return address below the stack
pointer, so no one exit state fits every image as `SailRun` needs. The rule over
release words runs from a machine and its image instead, and
`Aapcs64CallsProof.lean` proves such calls: `Built` compares a program and every
function it reaches with the release words, and `LoadedCalls` requires each one at
its symbol with direct BLs.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. This avoids
  trusting silent linker steps or proving every veneer template up front.

Of the seven `vg*` rules, ChaCha20, ChaCha20-Poly1305, SHA-512, P-256, P-384 and RSA's
take their calls from `CallDesc.callWith` over release words. `VgReleased.lean` has the
kernel compare those words, their callees' and their tables with VG's programs, and
`VgRelease.lean` carries VG's contracts onto them. PBKDF2's takes its call from `vgCall` in
`VgCallLayout.lean`, which reads `CallDesc`'s description of the Rust call off the
machine. No theorem in `benchmarks/lean-proofs.json` rests on it, and moving it would delete that file. VG's
state, contracts and `Exec` left the trusted rules and appear only
in the proofs (`VgCallSail.lean`). `VgWitness.lean` proves an entry state and a
readback for every call the rules admit. The rules' bounds did not change: slices
below 2^63 bytes already leave room for the stack and the tables beside them.

**Remains**

102 published theorems name our own modules (`ArmPilot.*`, `RindIsa.*`,
`VerifiedGarbage.TCB.*`). 89 of them name only `ArmPilot`'s machine, which is `EL0`, `Step` and the
decoder and instructions generated from Sail. The other 13 also name older models: `seals` and
`opens` by route 1, and 11 by route 3. The routes:

1. The statements of the calling rules not yet over release words reach them. A
   theorem drops them only when every rule it rests on has moved. Left to move:
   `chacha20poly1305` and `vgpbkdf2`. `ArmPilot` stays the model under
   them, and https://github.com/kixel-ai/rind/issues/2689 is to prove it equal to
   Arm's specification. `compare`, `mldsa` and `mixadd` are to leave it for
   s2n-bignum's HOL Light model instead, which the maintainer
   [allowed on 2026-12-24](https://github.com/kixel-ai/rind/issues/2689#issuecomment-8044268934).
2. A `bv_decide` certificate's axiom names the formula it refutes, which
   `admin/lean_dependencies.py` counts as stated
   (https://github.com/kixel-ai/rind/pull/2494). Restating a rule cannot remove
   these; whether they should count is a separate, maintainer-approved change.
3. AES-GCM's seal and open, and HPKE's above them, rest on three axioms for
   AES-192 without SHA3, `vg_aes_gcm_{prepare,seal_contiguous_prepared,open_prepared}_aes_ffi`,
   which state VG's memory, signatures and specs. ML-KEM-768's key check and encapsulation, and
   X-Wing's above them, rest on such axioms too, `vg_mlkem768_*_ffi`. One rule over release words
   replaces them, once an Arm model is chosen
   (https://github.com/kixel-ai/rind/issues/2689).

No published theorem names our modules in a statement of its own any more: a
VPAES key is what `VpaesKey::new` makes (`VpaesKeyIs.lean`), not a schedule in
RindIsa's tables.

### Design: a rule over release words

A call's trusted statement names the Rust computation, its `CallDesc`, the
release build's words as data, and Arm's Sail machine. RindIsa programs, the
encoder, `RindRelated`, `SailRun` and VG's contracts stay in the proofs.

- `ArmPilot/Step.lean` holds `step`. It is part of the ISA model, so it stays
  under a prefix nobody can sign.
- `Rind/Aarch64/Machine.lean`, trusted, imports only the Sail slice. It holds
  `Image` (words and symbol addresses), `Code`, `Code.Loaded` and `Code.Runs`.
  `Code` is a list of pieces: `words`, an ADRP/ADD `address` pair and a BL
  `call`, the last two of which the linker fills in. It also lists its callees
  and says whether it is an inline block, so one relation covers a function, a
  block and a function that calls others. `Loaded` keeps the link assumptions:
  relocated or relaxed address pairs, and direct calls with no veneer.
- `Rind/Aarch64/Aapcs64.lean`, trusted, keeps `CallDesc` but numbers registers as
  the machine does, and states entry, frame and result on the machine. The frame
  keeps every register up to x30 that the call does not list as changed, x18 and
  x29 included, where RindIsa's `Frame` could not say x18.
- `Rind.abi.Invocation` takes a state and a trace type instead of a `VG.ISA`. The
  x86_64 rule passes the same types as before, so what it states does not change.
- `Rind/Aarch64/Aapcs64Result.lean`, trusted, adds `CallDesc.callWith` for code that
  returns an integer, writes a buffer Rust drops or takes one pointer twice. The
  generators write its `value` and `copies` from the Rust.
- `Rind/Aarch64/Release/*.lean` holds each family's words and address pairs, and
  the generated call names the statics. `admin/aarch64-words` writes them from the
  release listing that `admin/prove` extracts, which fails if a file differs.

New trusted modules are not added to `admin/lean-reviewed`, so each is a named
blocker until the maintainer signs it.

Kernel-checked:

- `Sound.sail`, `Sound.sailBlock`, `Sound.sailBlockUsize` and `Sound.words` in `Aapcs64Proof.lean` turn the
  rule for release words into the contract a routine's proof already meets.
  `release_words` has the kernel compare the proof's program with the words, so a
  bridge proof changes by one term.
- `CallDesc.possible` and `possible_usize` prove every described call `Possible`, and `constant_time`
  carries leakage to the words, which `checkCalls` requires of each call.

A `✓` also requires spec grounding from
[vg-spec-equivalence](/quest/m1/foundations/vg-spec-equivalence.md),
sign-off from [signed foundations](/CONTRIBUTING.md#signed-foundations), and
`ArmPilot.EL0` and `Generated.{Decode,Execute}` proven equal to Sail's own Lean
output (https://github.com/kixel-ai/rind/issues/2689). Sail leakage claims feed the separate constant-time badge in
[replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md).

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces bespoke `*Binding.lean` files with generic `Aapcs64` `CallDesc` over release words
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures every `aapcs64_call` constructor carries entry and output satisfiability witnesses
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - consumes Sail leakage proofs for the separate constant-time column
