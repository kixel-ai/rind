# [M] Expand binary-level machine-code verification beyond Linux ELF drop glue

## Goal

Advance `VISION.md` Bold Bet #3 (*"Pull `rustc`/LLVM out of the TCB. Expand binary-level machine-code verification beyond drop glue and CT leaves"*) on top of `#2630`'s Sail/Kraken release-ELF drop-glue proofs ([proofs/docs/release-rust.md](/proofs/docs/release-rust.md#drops-proven-from-machine-code)):

1. **Multi-OS release drop-glue proofs:** Extend Sail/Kraken drop-glue verification from Linux ELF alone to macOS Mach-O (AArch64/x86_64) and Windows PE/COFF (once [windows-pe-bytes](/quest/m2/tcb/windows-pe-bytes.md) provides PE/COFF extraction) so key-wiping guarantees are proven directly on every shipping OS binary.
2. **Binary-level verification of security-critical Rust leaves:** Prove machine-code functional correctness and constant-time (no secret-dependent branch, memory address, or variable-time instruction) directly on the emitted `rustc`/LLVM object bytes via Sail and Kraken for the small, high-leverage Rust leaves that sit right at the `rustc`/LLVM CT & wiping TCB boundary—starting with `low::generic::zeroise`, `low::ct` constant-time select/mask/compare helpers, and `mid` tag-verification / implicit-rejection leaves—failing CI if a `rustc`/LLVM upgrade introduces a secret-dependent branch or elides a wipe.

Non-goals: replacing `rustc` with a verified compiler here (tracked in [verified-rust-compilation-pilot](/quest/m4/verified-rust-compilation-pilot.md)), duplicating Linux ELF drop-glue proofs already shipped in `#2630`, or loosening Sail/Kraken ISA grounding rules.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ plan this `[M]` quest in `m4` (parallel to [verified-rust-compilation-pilot](/quest/m4/verified-rust-compilation-pilot.md)) so `VISION.md` Bold Bet #3 has concrete, actionable machine-code verification work that can run independently of upstream verified-compiler readiness.

1. Reuse `#2630`'s Sail/Kraken release-binary extraction pipeline to cover macOS Mach-O drop glue first, then Windows PE/COFF once [windows-pe-bytes](/quest/m2/tcb/windows-pe-bytes.md) lands.
2. Pilot proving `low::generic::zeroise` and `low::ct` constant-time select/compare directly on emitted x86_64 (Kraken) and aarch64 (Sail) machine code (also retiring `zeroise`'s raw-pointer hand model on hot tiers), with negative tests proving a planted branch or elided store fails the proof.
3. Measure incremental proof/replay overhead so this stays compatible with `VISION.md`'s seconds-scale proof budget, and verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - runs Kraken/Sail binary proofs and ELF extraction
- macos - extracts Apple Silicon Mach-O release objects for Mach-O drop-glue verification

## Related

- [Verify emitted Windows PE/COFF bytes and Win64/ARM64 assembly wrappers](/quest/m2/tcb/windows-pe-bytes.md) - supplies PE/COFF extraction for Windows drop-glue proofs
- [Pilot end-to-end verified Rust compilation on a self-contained rind module](/quest/m4/verified-rust-compilation-pilot.md) - complementary Bold Bet #3 quest tracking verified compiler backends
- [Fold constant-time proofs into end-to-end ✓ classification and theorems](/quest/m2/tcb/constant-time/fold-ct-into-top-level-theorems.md) - reduces Rust/LLVM CT trust at the machine-code level
