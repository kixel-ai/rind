# [XL] Check five AArch64 instructions against Sail's Lean translation

## Goal

Build and replay the first Arm ASL refinements for `addImm`, `subs`, `ldr`,
`aese` and SVE2 `xarS`. Exercise scalar arithmetic, flags, memory, crypto
and scalable vectors before extending the checked AArch64 inventory.
Keep all existing byte checks and cosimulation.

## Plan

Decided 2026-12-12 (maintainer, /quest-run): adopt quest advise's revisions
to [AArch64 grounding](/quest/m2/tcb/sail-lean-aarch64.md). Test an
end-to-end slice first (rejected: generating all instructions at once).

- Pin the Arm ASL release, `sail-arm`, Sail Lean backend and generated
  artifact or build inputs. Record provenance in `admin/upstream` and
  `admin/audit`'s `PINS`, regenerate `AUDIT.md`, and include the applicable
  notices and `admin/upstream-licenses.toml` entries. Verify reproduction
  and exact output membership in `admin/regenerate` inside the 30-minute
  `regenerate.yml` job. No Sail on proof runners. Check that changing an
  input, dropping a decode guard or adding a stale output fails the check.
- Keep A64 decode dispatch, field extraction and execution from the pinned
  translation. Never replace the decoder with an opcode selected by the
  model. For legal operands prove encoding succeeds and fits 32 bits.
  For every related initial state on which the model succeeds, show
  decoding and executing that word succeeds, advances PC by four, leaves
  related state and has the same ordered `addrs`. Test a flipped opcode
  and swapped operands. Exhibit successful states so premises cannot be
  vacuous.
- Relate VG's GPRs and RindIsa's x29, preserve unmodeled x18, and relate
  SP, NZCV, PSTATE.DIT, flat little-endian memory and the low 128 bits of
  each Z register. Account for AdvSIMD upper-zeroing and independence
  from upper lanes for `xarS`. State EL0 assumptions including ordinary
  accessible memory, SCTLR_EL1.A=0, SA0=1, E0E=0, PSTATE.SM=0, enabled
  FP/AdvSIMD and required features, and legal SVE vector lengths ≥128.
  Use simplification, algebra and extensionality for functions and Nat/Int
  arithmetic, and `bv_decide` for suitable finite goals.
- Build a Lean-core-only library in `proofs/verified-garbage/` with Lean
  4.36 module headers. Extend `admin/lean-modules` to cover it. Reject
  proof-reachable `partial`, `sorry`, `admit`, `native_decide` and unpinned
  axioms. Pin theorem dependencies, including any LRAT checks. Explicitly
  build and replay the library in `admin/prove lean` and the AArch64
  `admin/prove vg` job, measuring time and peak memory. The root Lake
  default builds only `Rind`, and `kernel_replay` only follows its imports.
  Keep this check independent of the full self-hosted Lean job.
- Bind inventory changes to the actual checked theorems. Document the
  slice, trusted generation steps, preconditions and remaining gaps in
  `proofs/README.md`. The ledger checks axioms, not instruction coverage.

## Waiting

- Maintainer: The available opencompl snapshot has empty instruction files at HEAD. Its [earlier ADD translation](https://github.com/opencompl/sail-arm-lean/blob/24d057376795b3d92f00962e2ad4025ff3385ff4/Armv9/Instrs64.lean#L494-L550) discards the computed sum and immediate in local bindings. How should the pilot regenerate a trustworthy slice while keeping proof runners free of Sail?
  - Pin a separately generated snapshot and slice it in Python (Recommended) - produce the artifact reproducibly from pinned sources, audit its runtime licenses and check its digest and slice in the existing regeneration shell.
  - Build Sail in the regeneration shell - pin OCaml and Sail in `devShells.regenerate` only and measure generation against the workflow's 30-minute limit.

## Required

- [AArch64 instruction inventory](/quest/m2/tcb/sail-lean-inventory.md) - checks the inputs and records the ungrounded forms

## Related

- [Independent Lean kernels](/quest/m1/external-lean-kernels.md) - add these to strict replay when available
- [Self-hosted Lean job](/quest/m0/nightly-green/prove-lean-time-limit.md) - the full Lean check is currently local
