# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

**Conditional lifts in [PR 2170](https://github.com/kixel-ai/rind/pull/2170)**

- Refined 286 of the 305 instruction forms then in use, including LD1 single-lane, STR SIMD register-offset and SUBHN.
- Construct matching inputs with arbitrary unused tails and exact x30 agreement. Lift copy and the two-call VPAES block paths.
- Compose linked VG execution through nested frames, indirect dispatch, alignment and immutable tables. Apply the correctness and leakage results to all 26 VG registrations under explicit image placement assumptions.

This slice parameterizes the Sail `Returned` contract by the same precondition
used by its checked x30-preservation theorem. Call-free lifts now receive that
preconditioned preservation theorem, and `ReturnedConstant` reuses the
resulting `Returned` proof. The SHA-256 scalar lift derives its theorem from
`Post.abi` and execution determinism, so a spilling, call-free routine lifts
through its final RET under its real precondition. The VPAES binding wrappers
remain scoped to their model runs and do not claim to discharge linked
calling-function lifts. The one-block VPAES wrappers now also have a checked
x30-preservation theorem for both directions.

This slice refines both `.reg` and `.sp` bases of `ldrReg`, along with `movZero`,
against Sail and updates the generated AArch64 inventory with those refinements.
Their linked Sail execution path is exposed through the existing `block_sail`
theorem. Slice 14 closes the emitted-layout certificates for those wrappers.

Slice 4 adds checked model x30-preservation theorems for both key-setup
directions and for the shared CTR/CBC mode callers. The proofs use the
existing `setKey_run` and `ModePre.run` executions, align arbitrary runs by
execution determinism, and pin the resulting ABI preservation in
`Rind.Aarch64.RindRoutines`. No new Sail layout certificate is claimed yet.

Slice 5 adds a checked model x30-preservation theorem for the zero-count
`EmptyPre` CTR/CBC path, using `empty_run` and execution determinism. Its
`#print axioms` pin is limited to Lean's built-in logical axioms. No Sail
layout certificate or per-stream calling-function lift is claimed.

Slice 6 adds the checked model x30-preservation theorem for the VPAES schedule
core. It aligns arbitrary executions with `schedule_correct` by
trace determinism and derives the returned link register from the saved outer
frame the schedule core pushes. The theorem's `#print axioms` pin remains limited to Lean's built-in
logical axioms.

Slice 7 exposes the complete `schedule_correct` model witness through
`ArmPilot.Routine.vpaesScheduleCoreRun`, with an explicit axiom pin. This keeps
the schedule-core result ready for composition once its emitted layout is
certified.

Slice 8 rechecked the 19 remaining `bn_mul_mont` forms after
[PR 2309](https://github.com/kixel-ai/rind/pull/2309). Together with
`movZero` and `ldrReg`, all 21 now have Sail refinements. The scoped ArmPilot
replay checks those proofs. The AArch64 inventory and cosimulation use
`BnMulMont.pieces` for the blocks and branch tests. The only unmarked rows
in this inventory are AESD and AESIMC, tracked by the
[AES-GCM quest](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md).

Slice 9 tightens the AArch64 inventory's emitted-image checks. Registered
functions now reject relocation targets missing from their declared statics,
and relocation-free `provenBlocks` report any unexpected relocation by path.
The compiled foundation classifier remains unchanged.

Slice 10 adds the input-stream contract needed by the linked Sail routine
lift for VPAES key setup. `KeyPre.feed` makes the precondition stable under an
arbitrary continuation stream. `vpaesSetKeyInputs` uses the existing
constant-time theorem to hold the model trace fixed, derives x30 preservation,
and restates `KeyPost` against the original state. `vpaesSetKeyTotal` consumes
that contract as a shared `Total` bound. The theorems retain Lean's built-in
axiom boundary.

Slice 11 fixes the schedule setup before choosing helper-call inputs.
`vpaesScheduleCoreInputs` gives every stream the same trace, restored x30
and `Done` for the original setup. `vpaesScheduleCoreTotal` bounds those runs.
Given a `Layout` and final RET, `vpaesScheduleCoreSail` proves matching Sail
fetch and data traces for public-equivalent calls and returns each caller's
own schedule. The model proofs use only Lean's logical axioms. The linked
proof also uses ArmPilot's bit-vector certificates.

Slice 12 proves linked placement for the emitted VPAES schedule core, all
six helpers and both key setup callers. `Layout.exitZero` follows the shared
CBZ on entry and after each unconditional back edge. `VpaesPlacement` checks
the three key sizes against the emitted words and relocation records.
`vpaesScheduleCoreSail` and `vpaesSetKeySail` derive their layouts and final
returns under the image loading, relocation and mangle alignment assumptions.

Slice 13 proves the per-stream CTR/CBC contracts, including zero counts,
and lifts them through the emitted returns. `VpaesPlacement` checks both
callers and all six cipher helpers. CBC assumes a 16-byte-aligned entry.
The even path skips a NOP that odd fall-through executes. Empty CBC shares
the encryption RET, while decryption uses a separate RET. Empty CTR still
saves and restores its frame. The linked proofs produce matching Sail
executions under the existing image and veneer assumptions.

Slice 14 proves placement for both one-block VPAES wrappers. `blockLayout`
checks their save and restore words, both CALL26 sites, each preheat and
single-block core, and the wrapper RET. `VpaesSail` composes those layouts
with the existing per-stream and constant-time lifts. This slice leaves
veneer PCs silent and keeps the current matching-execution contract.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. Existing
  VPAES and VG results that resolve calls through silent veneers remain
  conditional matching-execution witnesses. This avoids trusting silent
  linker steps or proving every veneer template up front.

Slice 15 proves placement of the scalar SHA-256 function. `LoadedCode`
requires only plain words and static addresses. `sha256ScalarLayout` checks
the K256 relocations, both loop back edges and the final RET.
`sha256ScalarSail` links the digest, frame and ABI postconditions to matching
Sail executions with equal fetch and data traces for public-equivalent calls.

Slice 16 proves word-by-word execution for direct calls. `Image.direct`
reads the image without veneers, so `Loaded im.direct` requires each BL's
encoded target to be the callee's symbol. `SailExec.run` shows every Sail
execution there is the machine's own run (`Image.run`). `Paired im.Runs`
states the paired lifts for those runs. `sha256ScalarSail` now concludes it,
and the VPAES `Direct` theorems and `block_direct` derive it from direct
loading. `admin/linked-words` links rind's release objects with lld and checks
every word of the 48 AArch64 functions against `Loaded im.direct`, including
all 32 BLs. The `placed` check follows a call-free program's generic
layout through its emitted function. It accepts 33 of the 40 call-free
registered functions, and `proven_loaded` lifts those with refined
instructions from `LoadedCode` alone. Scalar SHA-256 now uses it in place
of its hand-written certificate.

Slice 17 admits lld's default relaxation and places every call-free function
generically. ArmPilot refines ADR against Sail's ADR clause, which shares
ADRP's decoder and executor. `AddressWords` accepts the relocated ADRP/ADD
pair or lld's NOP and ADR in `LoadedCode`, `Placed` and VG's `Words`. The
inventory gains `layout.adr` rows, and the rind cosimulation runs each
address load as both pairs. `admin/linked-words` links with lld's defaults
and checks the pairs lld relaxes in rind's release link. `Placed.align`
and VG's `Words.align` take any run of NOP words, which drops the mangle and
CBC entry-alignment hypotheses. `placed` now follows alignment NOPs, rounds
sharing their entry and branches skipping a taken arm's alignment, and
accepts all 40 call-free registered functions. The VPAES mangle and cipher
cores lose their hand certificates, and ChaCha20-Poly1305's seal and open
lift through `proven_loaded`.

Slice 18 makes the 26 VG registrations take `Lifts` for the printed program
and a fetched RET. The shared proof derives correctness and equal traces
without importing `VgImage`. Existing placement proofs can supply
`Placed.lifts`. These results remain conditional on the lift.

Slice 19 adds direct-run conversions for foundation discharge.
`Registered.direct` converts the existing conditional `Registered` theorem to
word-by-word `Image.Runs` when a direct-image lift is supplied. `Placed.call`
now requires the encoded CALL26 target to equal the registered symbol and
rejects linker veneers. `Placed.liftsDirect` maps a placement over any image
to a lift over `Image.direct`, so future emitted-image certificates can feed
the direct-run contract without threading a separate image through each
placement.

Slice 20 checks every `BnMulMont.piece` against the printer's flat image,
including the branch displacements, fallthroughs and RETs. `Mont.Loaded.same`
lifts any equal-trace pair of graph runs. `Mont.generic`, `Mont.mul4` and
`Mont.square8` give paired word-by-word Sail runs with the existing arithmetic
and ABI postconditions. `Mont.square8Trace` preserves the weaker public-only
trace precondition. The eight inline bignum programs in `provenBlocks` lift
their successful-run leakage theorems to the exact printed blocks, ending
before RET. Their arithmetic contracts remain in HOL Light.
All lifts assume the printed words are loaded and the input states related.

Slice 21 derives `Placed` and the fetched RET from the emitted image for
all 26 VG registrations. `VgPlacement` checks the printer lines for each
root and attached callee, including labels and cold arms after RET. It
requires the encoded words and alignment NOPs at their computed offsets,
relocated or relaxed address pairs, immutable tables, and each CALL26
targeting the named entry directly. BLR alternatives share one instruction.
Each `_emitted` theorem applies `Placed.liftsDirect` and `Registered.direct`
to give correctness and equal traces over word-by-word `Image.Runs`.
The loaded-image facts remain hypotheses for the consumer's link.

Slice 22 proves termination for all eight inline bignum blocks from aligned,
non-wrapping buffers and per-limb permissions. Modular inversion also needs
three scratch buffers, 32 writable bytes below a 16-byte-aligned SP and
`k < 2^57`. Its outer loop counts down from `128*k` by 58 bits.
`Bignum.Contract` now derives both model executions and equal Sail traces
from the entry conditions, public agreement, related states and loaded words.
Arithmetic correctness remains in HOL Light.

Slice 23 checks the AArch64 release ELF against the RindIsa listing,
all eight inline bignum blocks at their Rust offsets and all 26 VG
registrations with their attached callees. `vg-words` emits Lean's word
layout, relocation sites and constant tables. It checks each registration's
BLR alternatives against its function address loads. `Emission.checked`
compares that layout at each placement offset alongside the printer lines.
`admin/linked-words` compares object relocations and linked words, including
padding, cold branches, direct calls, dispatch slots and relaxed address
pairs. Single-word mutations must fail. This exercises the image assumptions
for one link. Consumers still supply their own loaded-image facts.

**Remains**

- Slice 24 will update the compiled foundation classifier in
  `admin/lean_foundations.py` after discharging the end-to-end obligations.
  Keep the existing marks until then.

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
