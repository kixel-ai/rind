# [L] Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture

## Goal

Replace Rind's **11 remaining hand-written `*Binding.lean` files (1,034 lines: 10 for x86_64, 1 for AArch64)** with descriptions that `admin/assembly-wrapper-bindings` writes from the Rust, under **one small trusted rule per architecture**: `proofs/Rind/X86_64/SysV.lean` and `proofs/Rind/Aarch64/Aapcs64.lean`, over the part they share, `proofs/Rind/CallDesc.lean`. Each rule proves once that every description has an entry state and a result, so no call axiom built on it can be vacuous ([#2552](https://github.com/kixel-ai/rind/issues/2552)), and reviewing a routine means reading about eight generated lines.

Non-goals: deleting non-ABI proof, math, instruction-word, or Sail-adapter modules that happen to be named `*Layout.lean` (such as `MlKemLayout.lean`, `VpaesLayout.lean`, `Sha1Layout.lean`, or `Sail*Layout.lean`), migrating `Generated/Vg<Family>Linked.lean` (handled as VG families move off bespoke contracts in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)), rewriting existing assembly correctness proofs (each routine keeps a kernel-checked bridge lemma from the generic `Entry` to its own), or blocking [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ replace the bespoke `*Binding.lean` files with one generic calling-convention descriptor per architecture, and count ABI bindings under `AGENTS.md`'s rule to minimize the trusted base (rejected: continuing to add bespoke ~70-line `*Binding.lean` files per routine family).

Decided 2026-12-27 (maintainer, #2725 clean port): ✅ include GHASH NEON, GHASH PMULL, AES-192-GCM, and RSA precompute in this slice, including their `Generated/*Linked.lean` rules and release-word families (rejected: deferring these four families to the later VG migration wave).

**What exists.** `CallDesc.lean` defines `Layout`, `Arg` and `Operands`: the arguments, the stack, the clobbers, what holds on entry (`Passed`) and how Rust reads the result (`Returned`). `SysV.lean` and `Aapcs64.lean` each add their target's `CallDesc`, `Entry` and `Frame`. `CallLayout.lean` holds the size facts a description needs. `CallDescProof.lean` proves that registers and memory can hold any `Operands`, and `SysVProof.lean` and `Aapcs64Possible.lean` build each target's entry state from that (`possible` and `usize_possible` on x86_64, and `CallDesc.possible` and `CallDesc.possible_usize` on AArch64). `Abi/<Family>.lean` may import only the rules and the size facts (`admin/vg-bridges --imports`). Every x86_64 inline block with a calling rule, `CopyRow`, SSSE3 GHASH, Argon2's AVX-512 compression, RSA's Montgomery products and powers, `PointSelect`, `MlDsaAcc`, `Aes`, `Sha1`, `Sha256`, `Compare`, `Mix`, `RsaMont` and `Argon2` (the last four on AArch64) use them, `admin/test-hol-axioms{,-aarch64}.lean` check that impossible calls have no description, and `admin/prove-bytes-test` checks that a changed Rust signature changes the description or is refused.

**What the finished slices showed:**
- **System V does not cover every x86_64 call.** `MlDsaPoint`, `MixAdd`, `Compare` and the Keccak blocks are inline `asm!` blocks, where Rust relies on every register the block does not list. One rule serves both kinds because a description names each argument's register and the clobbers.
- **The rules are paid for once.** Together they are 170 hand-written lines without comments, 54 of them only for x86_64 and 57 only for AArch64. Each call adds 7 to 19 generated lines.
- **The bridges are the work, not the descriptions.** `copyRow.bridge` is about 30 lines and `MlDsaPointBridge.lean` about 200 for four calls. `KeccakLanesBridge.lean` is about 120 for three, whose rows need their own layout lemmas. `PointSelect` needed about 15 lines and `MlDsaAccBridge.lean` 40 for three calls, because they reuse `read_words` and `read_le` from `CallDescProof.lean`, the coefficient lemmas in `MlDsaCall.lean`, and `Frame.of` from `ModelCallProof.lean`, which turns a proof's own register frame into the rule's.
- **AArch64 calls run the release build's words on `ArmPilot`** ([design](/quest/m1/foundations/armpilot-discharge-vg.md#design-a-rule-over-release-words)). `CallDesc.call` serves a function, an inline block and a function that calls others, over a `Code` that `admin/aarch64-words` writes to `Release/`. It takes only code a linker can place (`Linkable`), and `CallDesc.possible` proves that a machine loaded with that code has an entry state and a result. No rule may name a RindIsa program or state: `Sound.sail`, `Sound.sailBlock`, `Sound.sailBlockUsize` and `Sound.words` in `Aapcs64Proof.lean` turn the rule into the contract a routine's proof has.
- **AES needed one more field for 21 calls** ([PR #2580](https://github.com/kixel-ai/rind/pull/2580)). `Arg.out` is an uninitialized output, which gives a length and no entry bytes. Writing `u64::from(counter)` in the Rust avoided a 32-bit immediate, and checking for an empty slice in the translated caller avoided a premise on the length. The generator now reads functions that a file's own macros write.
- **The AArch64 hashes needed a stack and statics** ([PR #2599](https://github.com/kixel-ai/rind/pull/2599)). `stack` must be a multiple of 16 bytes, and `statics` gives the symbol and bytes of each `static` the code loads, which `Release/` holds beside the words. `Frame` asks an AArch64 routine for all of `PSTATE.DIT`, and `dit.kept` in `Dit.lean` proves it for a program that never writes it. Three or more slices take one bound on their total length, which memory must have room for. `ArmPilot` reads any address, so the rule also takes what each wrapper's `# Safety` section asks, at least one block and as many in each of four slices, and the generator refuses a section whose words change. SHA-1's proofs name words instead of a RindIsa program, so its bridge goes through `Sound.words`. `ShaCall.lean` is what all five bridges share.
- **The AArch64 scalars needed no new field.** aws-lc's Montgomery product adds 32 to two pointers, so its proof needs every buffer to end below `2 ^ 64`. Rust promises that of any allocation, so `Entry.whole` says it for every call, which replaces the binding's own claim about Linux and macOS user addresses. Its stack grows with the modulus and can pass `2 ^ 31`, so `near` bounds a stack only when the call has statics, and memory has room for that stack only because the slices are as long as the modulus, which the description takes from the wrapper's assertion. Rust drops the status in `w0`, so the call returns its buffer alone. Argon2's mode was a run-time flag over a `MaybeUninit`, so `kernel!` now writes one wrapper for each kernel and mode.
- **`SysV.lean`'s five newest fields, each absent by default,** say what a System V function may count on beyond its registers: `ret` lets it use the return address's word if it puts it back, `pushed` holds the arguments past the sixth, `statics` the symbols its relocations name (from `registered_statics%`, and at the alignment of each Rust type), `same` a register that repeats an argument, and `limit` an address its memory ends below (`2 ^ 64`, or user space's `2 ^ 63`, which `adox` carry chains need). `distinct`, `symbols` and `room` keep such a description possible. The address of a local (`&n0`) is an ordinary 8-aligned `Arg.ref`, and a status that Rust drops needs nothing, since `rax` is volatile.
- **The old `Power5` binding assumed two things that Rust does not promise:** that 256 bytes past the table are clear of the frame, and that every shared buffer is clear of the pushed argument. The proofs now need only that the table ends below `2 ^ 63` and that the written buffer is clear of the pushed argument, both of which `Entry` gives.
- **A leaf wrapper lets Aeneas translate its caller.** Moving each `asm_call!` into an `unsafe fn …_call` replaced four hand models, of RSA's length checks and dispatch and of `Ssse3Table::ghash`, with translations.
- **Import no proof into the generated table.** Its imports are what a reader of the rule must trust, and one convenient lemma can bring in thousands of lines.
- **A rule promises nothing about flags**, so a Rust block it describes cannot say `preserves_flags`.
- **A result in a register is a second constructor, `CallDesc.usize`, or `CallDesc.callUsize` on AArch64**, because it changes the call's type: `CallDesc.call` stays strict, and a `CallDesc Unit` can hold no mutable buffer. It says only whether the result is zero, since Lean allows a 32-bit `usize`. On AArch64, `CallDesc.callWith` reads a result of the declared width. AES-192-GCM passes the same buffer twice, and RSA setup drops its scratch buffer. Both GHASHes use `CallDesc.call`. One-pass AES-GCM returns its tag in two registers. VPAES uses a shared table, direct calls to helpers and two key layouts generated from Rust.
- **`ct_compare_bytes` needs no description.** It is plain Rust on every target but armv7 ([PR #2830](https://github.com/kixel-ai/rind/pull/2830)).
- **`Frame` asks for all of MXCSR**, though System V keeps only its control bits. `mxcsr.kept` in `Mxcsr.lean` proves it for a program that never writes MXCSR. A routine that sets status flags (check `Sha2`, whose proof gives only the control bits) needs a flag in the description.
- **Constant time is stated by hand.** `#assembly_axiom` checks it for the calls it generates. `#check_spec_boundary` refuses a rule over a described call without a constant-time theorem, but a person still reads which registers that theorem calls public. Generating it needs a secrecy flag per argument.

**Slices, each its own PR.** Extend the rule only by what the slice's calls need, and keep each feature a field that defaults to the strictest reading.

| Slice | Size | Files (lines) | What the rule still lacks |
|---|---|---|---|
| x86_64 constant tables: `Affine`, `OnePass`, `ChaCha20Ssse3`, `Sha2`, `Rsaz`, `Argon2Avx2`, `Argon2Ssse3` | L | 7 (600) | 32-bit immediates in the generator (`Arg.imm32` has the rule). `OnePass` returns a `u128` beside its buffer, and `ChaCha20Ssse3` is a graph program, so `CallDesc.call` must be generic in the code |
| x86_64 keys: `VaesInit`, `AesCbcVaes`, `Vpaes` | M | 3 (309) | `Layout` for key structs and schedules, scratch the caller does not see |
| AArch64 `ChaCha20Poly1305` | L | 1 (131) | The `repr(C)` `Data` block on Rust’s stack |

- Do the x86_64 slices in table order: each adds features the next one uses. The AArch64 slices can start at any time.
- State AArch64 calls with `CallDesc.call` over `Release/` words ([armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md)), and compose x86_64's over `Kraken` ([x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) so that no migrated call loses its ISA grounding.
- Refuse in `admin/assembly-wrapper-bindings` whatever a description cannot say, and add a refusal case to `CallDescTests`.
- Delete each retired `*Binding.lean` and any calling-convention-only `*Layout.lean` helper it leaves unused. Give each migrated family its one-line `*_possible` theorem in its `Boundary/<Family>.lean`, name it after `using` in the family's pin, and delete the family from `exemptions` in `CallBoundary.lean`.
- Report trusted code lines before and after in each PR.
- Validate with `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Role

- advice - extending a trusted calling-convention rule without making it wrong or vacuous requires careful judgment

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - guards the families that have not moved yet, and closes [#2552](https://github.com/kixel-ai/rind/issues/2552)
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - shares closed family call rules that sit directly on top of this generic descriptor
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs off the collapsed generic ABI rules instead of the bespoke binding files
- [Collapse per-family ABI axioms to one per audited ISA](/quest/m1/foundations/retire-ct-compare-and-collapse-abi.md) - collapses the 42 per-family axioms on top of `CallDesc`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - supplies the rule over release words that `Aapcs64` `CallDesc` states
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies `Kraken` semantics composed under `SysV` `CallDesc`
