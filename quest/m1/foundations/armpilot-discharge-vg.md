# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

**Done**

Every form in the AArch64 inventory refines Arm's Sail model, and every
registered routine lifts from its loaded words to the machine's own
word-by-word runs through RET, or for an inline block to its end. Git history holds the slices.
[`proofs/README.md`](/proofs/README.md) describes the lifts:

- `LoadedCode.paired` covers placed, call-free RindIsa functions, and
  `SailRun` is the run relation an ABI rule reads in place of RindIsa's `Exec`.
- The `Direct` theorems and `block_direct` cover the VPAES callers, and
  `VgPlacement`'s `_emitted` theorems all 26 VG registrations.
- `Bignum.Contract` covers the eight inline bignum blocks, whose arithmetic
  stays in HOL Light.
- `admin/linked-words` checks the image assumptions against rind's own link.

`aapcs64_call.rsamont`, `argon2`, `ghashneon` and `ghashpmull` read Sail runs,
so RindIsa's instruction semantics are no longer trusted for RSA's Montgomery
products, Argon2's compressors, or either GHASH's key setup and block hashing
(`gcm_init_*` and `gcm_ghash_*`). The operations above them still reach `Exec`
through other rules: Argon2's `verify_spec` and AES-GCM's open through
`compare`, and AES-GCM also through `aesgcm` and `vpaes`.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. This avoids
  trusting silent linker steps or proving every veneer template up front.

**Remains**

1. Move the other `aapcs64_call` rules in `Rind/Aarch64/Abi.lean` onto Sail
   runs, a family per PR:
   - `aesgcm` and `pointselect` are call-free, so change their `abi.Call` to
     `SailCall` and prove a `SailContract` with `sailContract`, as
     `GhashPmullSail.lean` does. Their callers' `#print axioms` pins then become `#bv_axioms`.
   - `chacha20poly1305`, `compare`, `mixadd` and `mldsa` go through the
     generator, so teach `Rind/AssemblyAxiom.lean` to emit `SailRun` for
     `proven` entries. The last three are inline blocks, which need a sibling
     relation that ends at the block's exit instead of RET.
   - `vpaes` calls helpers, so its relation needs every callee loaded over `Image.direct`.
   - The `vg*` rules need the same relation over VG's `Exec`, from the
     `_emitted` theorems.
2. Once no rule reads `Exec`, update the compiled foundation classifier after
   [statement-level classification](/quest/m1/foundations/statement-level-trust-and-burndown.md)
   lands. Keep the existing marks until then.

## Related

- [Classify proof marks from statement-level dependencies](/quest/m1/foundations/statement-level-trust-and-burndown.md) - owns the classifier the last slice updates
- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
