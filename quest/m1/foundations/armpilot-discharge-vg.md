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
  of every AArch64 routine it binds except those its `onExec` lists.
- The `Direct` theorems and `block_direct` cover the VPAES callers, and
  `VgPlacement`'s `_emitted` theorems all 26 VG registrations.
- `Bignum.Contract` covers the eight inline bignum blocks, whose arithmetic
  stays in HOL Light.
- `admin/linked-words` checks the image assumptions against rind's own link.

`aapcs64_call.rsamont`, `aesgcm`, `aesgcmshort`, `argon2`, `ghashneon`,
`ghashpmull`, `pointselect`, `compare`, `chacha20poly1305` and `vpaes` read Sail
runs, and the generated `ct_compare_bytes` axiom comes from one. RindIsa's
instruction semantics are no longer trusted for RSA's Montgomery products, the
eight-way AES-192-GCM kernels, short AES-GCM messages, aws-lc's VPAES key setup,
single blocks, CTR and CBC, Argon2's compressors, either
GHASH's key setup and block hashing (`gcm_init_*` and `gcm_ghash_*`), P-521's
comb row select (`bignum_aff_point_select_p521_neon`), the comparisons behind
`ct_equal`, or aws-lc's NEON ChaCha20-Poly1305. No axiom under AES-GCM's proofs reads
`Exec` any more. The three VG axioms behind AES-192 without SHA3 name no run:
they restate contracts VG proves over its own `Exec`.

`gcm8x192.linked_entry` and `linked_output` in `AesGcm8x192Witness.lean` prove
that every call `aesgcm` admits has an entry state, a loaded machine in that
state, which `SailRun` is vacuous without, and a readback. `imageOf_loaded` and
`machineOf_related` there serve any call-free routine without relocations.

`vpaes` calls helpers, and key setup's leave a return address below the stack
pointer, so no one exit state fits every image as `SailRun` needs. `CallsRun` in
`SailMachineLayout.lean` holds the image and machine in its states instead, and
`LoadedCalls` requires every function in `Code.calls` at its symbol with direct
BLs. `callsCall` builds such a call from a RindIsa entry, frame and output.
`VpaesWitness.lean` proves its entry states and readbacks. Its `linked` image
puts each routine on its own page and resolves its relocations, a pattern the
next family with calls can copy.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. This avoids
  trusting silent linker steps or proving every veneer template up front.

**Remains**

1. Move the other `aapcs64_call` rules in `Rind/Aarch64/Abi.lean` onto Sail
   runs, a family per PR (preserving `#check_spec_boundary` entry and output
   satisfiability witnesses per [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)
   and coordinating with `Aapcs64` `CallDesc` in
   [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)):
   - `mixadd` and `mldsa` are inline blocks behind the generator, so prove a
     `SailBlock` theorem with `sailBlock`, as `CompareSail.lean` does, name it in
     `admin/assembly-wrapper-bindings` and drop the routine from `onExec`.
     Their callers' `#print axioms` pins then become `#bv_axioms`. The lift also
     brings `bv_decide` certificates into any witness that reaches the rule.
     Where the checked theorem does not reach it, prefer a witness that avoids
     it, as HPKE's `recipient_result` does, or else name the certificates with
     `#check_witness ... with [...]`, as `ssse3.TableFor.rows` does.
   - The generated SHA-256 axioms (`_hw`, `_nohw` and `_x4`) use no rule but
     still come from `Exec`. Their functions need `sailFunction` instead.
   - The `vg*` rules need `CallsRun`'s shape over VG's state, from the `_emitted`
     theorems.
2. Once no rule reads `Exec`, update the compiled foundation classifier after
   [statement-level classification](/quest/m1/foundations/statement-level-trust-and-burndown.md)
   lands (earning `✓` also requires spec grounding from
   [vg-spec-equivalence](/quest/m1/foundations/vg-spec-equivalence.md) and
   hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` sign-off from
   [codeowners-and-human-reviewed-foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md);
   Sail leakage claims feed the separate constant-time badge/column in
   [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)).
   Keep the existing marks until then.

## Related

- [Classify proof marks from statement-level dependencies and publish full blocker burndown](/quest/m1/foundations/statement-level-trust-and-burndown.md) - owns the classifier the last slice updates
- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces bespoke `*Binding.lean` files with generic `Aapcs64` `CallDesc` over `SailRun`/`SailBlock`/`CallsRun`
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures every `aapcs64_call` constructor carries entry and output satisfiability witnesses
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - consumes Sail leakage proofs for the separate constant-time column
