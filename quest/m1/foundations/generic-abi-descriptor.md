# [L] Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture

## Goal

Replace Rind's **34 remaining hand-written `*Binding.lean` files (2,528 lines: 19 for x86_64, 15 for AArch64)** with descriptions that `admin/assembly-wrapper-bindings` writes from the Rust, under **one small trusted rule per architecture**: `proofs/Rind/X86_64/SysV.lean`, which exists, and a matching `Aapcs64`. Each rule proves once that every description has an entry state and a result, so no call axiom built on it can be vacuous ([#2552](https://github.com/kixel-ai/rind/issues/2552)), and reviewing a routine means reading about eight generated lines.

Non-goals: deleting non-ABI proof, math, instruction-word, or Sail-adapter modules that happen to be named `*Layout.lean` (such as `MlKemLayout.lean`, `VpaesLayout.lean`, `Sha1Layout.lean`, or `Sail*Layout.lean`), migrating `Generated/VgLinked.lean` (handled as VG families move off bespoke contracts in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)), rewriting existing assembly correctness proofs (each routine keeps a kernel-checked bridge lemma from the generic `Entry` to its own), or blocking [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ replace the bespoke `*Binding.lean` files with one generic calling-convention descriptor per architecture, and count ABI bindings under `AGENTS.md`'s rule to minimize the trusted base (rejected: continuing to add bespoke ~70-line `*Binding.lean` files per routine family).

**What exists.** `SysV.lean` (111 lines) defines `Layout`, `Arg`, `CallDesc`, `Entry`, `Frame` and `Output`. `SysVLayout.lean` holds the size facts a description needs, `SysVProof.lean` proves `entry_satisfiable` and `output_satisfiable`, and `Abi.lean` may import only the first (`admin/vg-bridges --imports`). `CopyRow` and `MlDsaPoint` use them, `admin/test-hol-axioms.lean` checks that #2552's impossible calls have no description, and `admin/prove-bytes-test` checks that a changed Rust signature changes the description or is refused.

**What the two pilots showed:**
- **System V does not cover every x86_64 call.** `MlDsaPoint`, `MixAdd`, `Compare`, `KeccakPermute`, `KeccakStore` and `Sha256x8` are inline `asm!` blocks, where Rust relies on every register the block does not list. One rule serves both kinds because a description names each argument's register and the clobbers.
- **The rule is paid for once.** For the pilots' five calls, trusted code went from 112 lines to 103, and its hand-written part from 89 to 53. Each further call adds 8 to 11 generated lines. The AArch64 rule costs about 55 lines again.
- **The bridges are the work, not the descriptions.** `copyRow.bridge` is about 30 lines and `MlDsaPointBridge.lean` about 200 for four calls. Reuse `read_le` and `flatMap_le` from `SysVProof.lean`.
- **`Frame` asks for all of MXCSR**, though System V keeps only its control bits. `mxcsr.kept` in `Mxcsr.lean` proves it for a program that never writes MXCSR. A routine that sets status flags (check `Sha2`, whose proof gives only the control bits) needs a flag in the description.
- **Constant time is stated by hand.** `#assembly_axiom` checks it for the calls it generates. `AssemblyBoundary.lean` refuses a described call without a constant-time theorem, but a person still reads which registers that theorem calls public. Generating it needs a secrecy flag per argument.

**Slices, each its own PR.** Extend the rule only by what the slice's calls need, and keep each feature a field that defaults to the strictest reading.

| Slice | Size | Files (lines) | What the rule still lacks |
|---|---|---|---|
| x86_64 inline blocks: `MixAdd`, `KeccakPermute`, `KeccakStore`, `Sha256x8`, `Compare` | M | 5 (196) | vector clobbers other than exactly `zmm0`–`zmm15`, vector arguments, a result in a register |
| x86_64 functions: `GhashSsse3`, `Argon2Avx512`, `RsaMont`, `Power5` | L | 4 (291) | the return address the code may read at `rsp`, a pointer to a local (`&n0`), a status in `rax`. `Power5` also takes a seventh argument on the stack and its input in place |
| x86_64 constant tables: `Affine`, `OnePass`, `ChaCha20Ssse3`, `Sha2`, `Rsaz`, `Argon2Avx2`, `Argon2Ssse3` | L | 7 (600) | aligned symbols, one buffer passed twice, 32-bit immediates. `OnePass` returns a `u128` beside its buffer, and `ChaCha20Ssse3` is a graph program, so `CallDesc.call` must be generic in the code |
| x86_64 keys: `VaesInit`, `AesCbcVaes`, `Vpaes` | M | 3 (309) | `Layout` for key structs and schedules, scratch the caller does not see |
| `Aapcs64`, with `PointSelect` and `MlDsaAcc` as pilots | L | 2 (95) | the whole rule: `x29`, the link register, `v8`–`v15`'s low halves, and both `abi.Call` and `SailCall` semantics. `SailRun` holds vacuously of a state no loaded machine represents, so the rule must also prove that one exists, as `AesGcm8x192Witness.lean` and `VpaesWitness.lean` do |
| AArch64 scalars: `Compare`, `Mix`, `RsaMont`, `Argon2` | M | 4 (170) | register results, a pointer to a local |
| AArch64 hashes: `Sha1`, `Sha256Scalar`, `Sha256Hw`, `Sha256x4` | L | 4 (295) | symbols reached through relocations, slices that share a length |
| AArch64 AEADs: `GhashPmull`, `AesGcm192`, `AesGcmShort`, `ChaCha20Poly1305`, `Vpaes` | L | 5 (572) | one buffer passed twice, a `u128` in `x0` and `x1`, the `repr(C)` `Data` block on Rust's stack. `GhashNeon` moves here too, though its calls are in `GhashNeonSail.lean`. `Vpaes` calls helpers, so it runs over `CallsRun`, whose states also hold the image and machine |

- Do the x86_64 slices in table order: each adds features the next one uses. The AArch64 rule can start at any time.
- Compose over `SailRun`/`SailBlock`/`CallsRun` ([armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md)) and `Kraken` ([x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) so that no migrated call loses its ISA grounding.
- Refuse in `admin/assembly-wrapper-bindings` whatever a description cannot say, and add a refusal case to `CallDescTests`.
- Delete each retired `*Binding.lean` and any calling-convention-only `*Layout.lean` helper it leaves unused. Give each migrated family its one-line `*_possible` theorem in `AssemblyBoundary.lean`.
- Report trusted code lines before and after in each PR.
- Validate with `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Role

- advice - extending a trusted calling-convention rule without making it wrong or vacuous requires careful judgment

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - guards the families that have not moved yet, and closes [#2552](https://github.com/kixel-ai/rind/issues/2552)
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - shares closed family call rules that sit directly on top of this generic descriptor
- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, upstream metadata, and hash-pinned human review for all non-upstream ✓ foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - records the "minimize untrusted Lean" goal in `AGENTS.md` and supplies the transitive hash-pinning registry
- [Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs off the two generic ABI rules instead of the bespoke binding files
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the two generic calling-convention modules under `proofs/Foundations/`
- [Bind aarch64 AES block, key setup, inversion, CTR and CBC to proven assembly](/quest/m1/foundations/aarch64-aes-assembly-bindings.md) - adopts `CallDesc` rather than authoring a new bespoke binding
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies `SailRun`/`SailBlock`/`CallsRun` semantics composed under `Aapcs64` `CallDesc`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies `Kraken` semantics composed under `SysV` `CallDesc`
