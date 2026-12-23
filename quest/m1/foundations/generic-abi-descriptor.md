# [L] Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture

## Goal

Replace Rind's **32 remaining hand-written `*Binding.lean` files (2,433 lines: 19 for x86_64, 13 for AArch64)** with descriptions that `admin/assembly-wrapper-bindings` writes from the Rust, under **one small trusted rule per architecture**: `proofs/Rind/X86_64/SysV.lean` and `proofs/Rind/Aarch64/Aapcs64.lean`, over the part they share, `proofs/Rind/CallDesc.lean`. Each rule proves once that every description has an entry state and a result, so no call axiom built on it can be vacuous ([#2552](https://github.com/kixel-ai/rind/issues/2552)), and reviewing a routine means reading about eight generated lines.

Non-goals: deleting non-ABI proof, math, instruction-word, or Sail-adapter modules that happen to be named `*Layout.lean` (such as `MlKemLayout.lean`, `VpaesLayout.lean`, `Sha1Layout.lean`, or `Sail*Layout.lean`), migrating `Generated/VgLinked.lean` (handled as VG families move off bespoke contracts in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)), rewriting existing assembly correctness proofs (each routine keeps a kernel-checked bridge lemma from the generic `Entry` to its own), or blocking [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ replace the bespoke `*Binding.lean` files with one generic calling-convention descriptor per architecture, and count ABI bindings under `AGENTS.md`'s rule to minimize the trusted base (rejected: continuing to add bespoke ~70-line `*Binding.lean` files per routine family).

**What exists.** `CallDesc.lean` defines `Layout`, `Arg` and `Operands`: the arguments, the stack, the clobbers, what holds on entry (`Passed`) and how Rust reads the result (`Returned`). `SysV.lean` and `Aapcs64.lean` each add their target's `CallDesc`, `Entry` and `Frame`. `CallLayout.lean` holds the size facts a description needs. `CallDescProof.lean` proves that registers and memory can hold any `Operands`, and `SysVProof.lean` and `Aapcs64Proof.lean` build each target's entry state from that (`possible`). `Abi.lean` may import only the rules and the size facts (`admin/vg-bridges --imports`). `CopyRow`, `MlDsaPoint`, `PointSelect`, `MlDsaAcc` and `Aes` use them, `admin/test-hol-axioms{,-aarch64}.lean` check that impossible calls have no description, and `admin/prove-bytes-test` checks that a changed Rust signature changes the description or is refused.

**What the four pilots showed:**
- **System V does not cover every x86_64 call.** `MlDsaPoint`, `MixAdd`, `Compare`, `KeccakPermute`, `KeccakStore` and `Sha256x8` are inline `asm!` blocks, where Rust relies on every register the block does not list. One rule serves both kinds because a description names each argument's register and the clobbers.
- **The rules are paid for once.** Together they are 84 hand-written lines, 24 of them only for AArch64. Each call adds 8 to 11 generated lines.
- **The bridges are the work, not the descriptions.** `copyRow.bridge` is about 30 lines and `MlDsaPointBridge.lean` about 200 for four calls. `PointSelect` needed about 15 lines and `MlDsaAccBridge.lean` 40 for three calls, because they reuse `read_words` and `read_le` from `CallDescProof.lean`, the coefficient lemmas in `MlDsaCall.lean`, and `Frame.of` from `Aapcs64Proof.lean`, which turns a proof's own register frame into the rule's.
- **An AArch64 function runs on Arm's Sail model** through `CallDesc.sail`, which takes only code that assembles without relocations. `sail_possible` proves that a machine loaded with that code represents an entry state, without which `SailRun` would hold vacuously. `CallDesc.call` runs on RindIsa's `Exec`, and `registered_program%` refuses it any program off `onExec` in `AssemblyAxiom.lean`. `MlDsaAcc` moves to Sail with [armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md), which needs a third constructor over `SailBlock`, with `inlineObject` in place of `function` in `Loads`.
- **AES needed one more field for 21 calls** ([PR #2580](https://github.com/kixel-ai/rind/pull/2580)). `Arg.out` is an uninitialized output, which gives a length and no entry bytes. Writing `u64::from(counter)` in the Rust avoided a 32-bit immediate, and checking for an empty slice in the translated caller avoided a premise on the length. The generator now reads functions that a file's own macros write.
- **`Frame` asks for all of MXCSR**, though System V keeps only its control bits. `mxcsr.kept` in `Mxcsr.lean` proves it for a program that never writes MXCSR. A routine that sets status flags (check `Sha2`, whose proof gives only the control bits) needs a flag in the description.
- **Constant time is stated by hand.** `#assembly_axiom` checks it for the calls it generates. `AssemblyBoundary.lean` refuses a described call without a constant-time theorem, but a person still reads which registers that theorem calls public. Generating it needs a secrecy flag per argument.

**Slices, each its own PR.** Extend the rule only by what the slice's calls need, and keep each feature a field that defaults to the strictest reading.

| Slice | Size | Files (lines) | What the rule still lacks |
|---|---|---|---|
| x86_64 inline blocks: `MixAdd`, `KeccakPermute`, `KeccakStore`, `Sha256x8`, `Compare` | M | 5 (196) | vector clobbers other than exactly `zmm0`–`zmm15`, vector arguments, a result in a register |
| x86_64 functions: `GhashSsse3`, `Argon2Avx512`, `RsaMont`, `Power5` | L | 4 (291) | the return address the code may read at `rsp`, a pointer to a local (`&n0`), a status in `rax`. `Power5` also takes a seventh argument on the stack and its input in place |
| x86_64 constant tables: `Affine`, `OnePass`, `ChaCha20Ssse3`, `Sha2`, `Rsaz`, `Argon2Avx2`, `Argon2Ssse3` | L | 7 (600) | aligned symbols, one buffer passed twice, 32-bit immediates. `OnePass` returns a `u128` beside its buffer, and `ChaCha20Ssse3` is a graph program, so `CallDesc.call` must be generic in the code |
| x86_64 keys: `VaesInit`, `AesCbcVaes`, `Vpaes` | M | 3 (309) | `Layout` for key structs and schedules, scratch the caller does not see |
| AArch64 scalars: `Compare`, `Mix`, `RsaMont`, `Argon2` | M | 4 (170) | register results, a pointer to a local, stack (a 16-byte aligned `sp` and `wr` below it), which `noStack` refuses |
| AArch64 hashes: `Sha1`, `Sha256Scalar`, `Sha256Hw`, `Sha256x4` | L | 4 (295) | symbols reached through relocations, slices that share a length |
| AArch64 AEADs: `GhashPmull`, `AesGcm192`, `AesGcmShort`, `ChaCha20Poly1305`, `Vpaes` | L | 5 (572) | one buffer passed twice, a `u128` in `x0` and `x1`, the `repr(C)` `Data` block on Rust's stack. `GhashNeon` moves here too, though its calls are in `GhashNeonSail.lean`. `Vpaes` calls helpers, so it runs over `CallsRun`, whose states also hold the image and machine |

- Do the x86_64 slices in table order: each adds features the next one uses. The AArch64 slices can start at any time.
- Compose over `SailRun`/`SailBlock`/`CallsRun` ([armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md)) and `Kraken` ([x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) so that no migrated call loses its ISA grounding.
- Refuse in `admin/assembly-wrapper-bindings` whatever a description cannot say, and add a refusal case to `CallDescTests`.
- Delete each retired `*Binding.lean` and any calling-convention-only `*Layout.lean` helper it leaves unused. Give each migrated family its one-line `*_possible` theorem in `AssemblyBoundary.lean`, name it after `using` in the family's pin, and delete the family from `exemptions` in `CallBoundary.lean`.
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
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies `SailRun`/`SailBlock`/`CallsRun` semantics composed under `Aapcs64` `CallDesc`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies `Kraken` semantics composed under `SysV` `CallDesc`
