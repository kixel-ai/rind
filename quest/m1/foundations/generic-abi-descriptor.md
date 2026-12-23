# [L] Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture

## Goal

Collapse Rind's **35 bespoke `*Binding.lean` files (2,515 LOC)**—plus the pure calling-convention boilerplate in `*Layout.lean` and `Generated/AssemblyLinked.lean` that only those bindings use—into **one small generic declarative calling-convention descriptor per architecture** (`SysV` for x86_64 and `Aapcs64` for AArch64, ~100 trusted LOC each), with per-argument and per-symbol alignment and kernel-checked generic `entry_satisfiable` and `output_satisfiable` theorems proven **once** for every valid descriptor (whose padded stack, buffer, and symbol-table layout fits below `2^64`), so per-routine ABI review scales O(1) (~5 lines per routine, checked mechanically against Rust `extern "C"` / `asm_call!`) and `#2552`-class vacuous ABI axioms become unrepresentable by construction.

Non-goals: deleting non-ABI proof, math, instruction-word, or Sail-adapter modules that happen to be named `*Layout.lean` (such as `MlKemLayout.lean`, `VpaesLayout.lean`, `Sha1Layout.lean`, or `Sail*Layout.lean`), migrating `Generated/VgLinked.lean` (handled as VG families move off bespoke contracts in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)), rewriting existing assembly correctness proofs (each routine keeps a kernel-checked bridge lemma `GenericEntry → ExistingEntry`), or blocking [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md) from closing [#2552](https://github.com/kixel-ai/rind/issues/2552) immediately while bindings migrate.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit, validated by throwaway Lean 4.36 spike on `azure-x64`): ✅ replace the 35 bespoke `*Binding.lean` files with one generic System V / AAPCS64 calling-convention descriptor per architecture (`CallDesc` + generic `Entry`/`Frame`/`Output` + generic `entry_satisfiable` and `output_satisfiable` theorems) and explicitly add ABI bindings to `AGENTS.md`'s rule to minimize the unverified/trusted Lean TCB (rejected: continuing to add bespoke ~70-line `*Binding.lean` files per routine family).

Observed spike results on `azure-x64` (Lean 4.36, zero `sorry`, `[propext, Quot.sound]` only):
- Unaligned prototype System V descriptor (`CallDesc` + `Entry`/`Frame`/`OutputMut`) was ~75 trusted LOC; `entry_satisfiable` and `output_satisfiable` proved once for all routines fitting below `2^64`.
- `copy_row` shrank from `CopyRowBinding.lean` (49 LOC) + `CopyRowLinked` to a 5-line `CallDesc`, with `copyRow_implies_real_entry` proving generic `Entry` implies `Rind.X86_64.CopyRow.Entry` with zero changes to the assembly proof, and `issue_2552_rejected` showing `#2552`'s broken bounds cannot construct a `CallDesc`.
- Repo-wide audit of all 35 `*Binding.lean` files (2,515 LOC): 17/35 (856 LOC) use buffer/scalar args (several requiring 16/32-byte pointer alignment such as `MlDsaPointBinding`, `Argon2*Binding`, `Power5Binding`), +11/35 (895 LOC) also use read-only constant tables with alignment (e.g., `OnePassBinding` 32-byte, `RsazBinding` 32-byte), and the remaining 7/35 (764 LOC) are flat `repr(C)` structs (`AES_KEY`, `PmullTable`, `Data`) that lower to aligned fixed-length byte buffers.

- **Core generic ABI modules (one per architecture, under `proofs/Foundations/` once quarantined):**
  - Define `Arg` (`mutBuf (bytes) (align := 1)`, `roBuf (bytes) (align := 1)`, `imm`, plus optional in-place alias mode where a routine permits `in == out`), `Sym` (`name`, `bytes`, `align := 1` for read-only constant tables), and `Ret` (`mutArg i`, `pairMut i j`, `u64Reg`, `boolZeroReg`).
  - Define `CallDesc` enforcing register count (`≤6` SysV / `≤8` AAPCS64), valid power-of-two alignments (`align ≥ 1`, dividing address placement), and a **padded total size bound** covering stack alignment, every buffer's alignment padding + byte length, and every symbol table's alignment padding + byte length (`paddedTotal stackBytes args syms < 2^64`), so adding alignment never breaks linear placement or reintroduces `#2552`-style unsatisfiability.
  - Define generic `Entry` (including `(ptr.toNat % align = 0)` for every aligned buffer and symbol table), `Frame` (SysV / AAPCS64 callee-saved GPRs + vector regs + `abi.Outside` of stack and writable buffers), and `Output` directly from `CallDesc`, composing cleanly over `SailRun`/`SailBlock`, and over `CallsRun`, whose states also hold the image and machine, for functions that call others such as `Vpaes` ([armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md)) and `Kraken` ([x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) so migrating bindings never regresses ISA grounding.
  - Prove once per architecture:
    1. `entry_satisfiable (d : CallDesc) : ∃ s, Entry d s` (using aligned linear placement via `roundUp`)
    2. `output_satisfiable (d : CallDesc) (s u) : Entry d s → Frame d s u → ∃ r, Output d s u r`
  - Add negative tests confirming `#2552`'s broken bounds (`8 * z.length < 2^64`, `8 * table.length < 2^64`) and an alignment-padded overflow near `2^64` cannot construct a `CallDesc`.
- **Mechanical Rust-to-descriptor checking (`admin/assembly-wrapper-bindings`):**
  - Generate or verify each routine's ~5-line `CallDesc` directly against its Rust `extern "C"` / `asm_call!` signature, buffer mutability, pointer/struct alignment (`align_of` / `#[repr(align(N))]`), slice lengths, return type, and constant-table symbols, replacing bespoke per-family Lean builders.
- **Incremental migration of all 35 `*Binding.lean` files (sliceable by tier):**
  - **Tier 1 (17 files, 856 LOC):** buffer/scalar calls (`CopyRow`, `MlDsaPoint`, `Compare`, `PointSelect`, `RsaMont`, `Mix`/`MixAdd`, `MlDsaAcc`, `Keccak*`, `GhashSsse3`, `Power5`, `Sha256x8`, `Argon2*`). Pilot **`CopyRow`** (unaligned) and **`MlDsaPoint`** (four 32-byte aligned pointers) first to prove both unaligned and aligned bridge ergonomics end-to-end.
  - **Tier 2 (11 files, 895 LOC):** aligned `syms` support and migration of `Sha1`, `Sha256*`, `Sha2`, `Affine`, `Argon2{Avx2,Ssse3}`, `ChaCha20Ssse3`, `OnePass`, `Rsaz`.
  - **Tier 3 (7 files, 764 LOC):** lower flat `repr(C)` struct arguments (`AES_KEY`, `PmullTable`, `Data`) to aligned fixed-size byte-buffer views and migrate `GhashPmull`, `Vpaes`, `VaesInit`, `AesGcm192`, `AesCbcVaes`, `ChaCha20Poly1305`.
  - Delete each retired `*Binding.lean` file (and any calling-convention-only `*Layout.lean` helper that becomes unused) as its family migrates; keep non-ABI proof/math/word `*Layout.lean` modules intact, and keep each routine's `GenericEntry → ExistingEntry` bridge lemma in proof space outside the trusted statement closure.
- **Validation:**
  - `admin/prove lean --changed`, `admin/ledger check`, and `just ci`, verifying all 35 `*Binding.lean` files (2,515 LOC) are replaced by the two generic calling-convention modules (~100 trusted LOC per arch) plus ~5-line mechanically checked descriptors.

## Role

- advice - designing a minimal, sound calling-convention abstraction across both architectures and all 35 bindings requires careful judgment

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - closes [#2552](https://github.com/kixel-ai/rind/issues/2552) immediately while bindings migrate
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - shares closed family call rules that sit directly on top of this generic descriptor
- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, upstream metadata, and hash-pinned human review for all non-upstream ✓ foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - records the "minimize untrusted Lean" goal in `AGENTS.md` and supplies the transitive hash-pinning registry
- [Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs off the two ~100-line generic ABI rules instead of 35 bespoke binding files
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the two generic calling-convention modules under `proofs/Foundations/`
- [Bind aarch64 AES block, key setup, inversion, CTR and CBC to proven assembly](/quest/m1/foundations/aarch64-aes-assembly-bindings.md) - adopts `CallDesc` rather than authoring a new bespoke binding
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies `SailRun`/`SailBlock`/`CallsRun` semantics composed under `Aapcs64` `CallDesc`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies `Kraken` semantics composed under `SysV` `CallDesc`
