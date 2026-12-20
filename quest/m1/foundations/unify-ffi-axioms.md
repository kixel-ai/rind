# [L] Collapse per-routine FFI axioms into one ABI axiom per calling convention

## Goal

Replace every per-routine assembly FFI axiom with a kernel-checked wrapper theorem using the shared `sysv_x86_64_call` and `aapcs64_call` rules. Keep each rule limited to calling-convention and linkage facts, with the machine computation proved separately.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): Pass execution evidence to each family's existing contract boundary and instantiate it in audit modules, as for ChaCha20-Poly1305. This keeps concrete VG registrations out of ordinary proofs and preserves weekly nanoda coverage.
- Decided 2026-12-17 (afk, /quest-afk): Stage the first 42 replacements separately. The [PR decisions](https://github.com/kixel-ai/rind/pull/2180) record maintainer approval for this stage and the audit split. Keep this quest open until the remaining 48 VG, eight comparison and SHA-2, and two VAES update assumptions are gone.
- Decided 2026-12-17 (afk, /quest-afk): The second stage migrates the six ChaCha20 stream contracts (`init` and `apply` on both targets) and leaves 43 VG contracts, including aarch64 RSA precompute, which landed in the meantime. This SHA-512 slice retires one AArch64 VG contract and leaves exactly 42 VG contracts in `proofs/allowed-axioms.jsonl`. `StreamRuns` stops at `chacha20_apply_keystream`, the streaming sealer and x86_64's separate passes, which `ChaCha20Audit.lean` closes.
- Convert the remaining VG calls in `admin/vg-bridges` family by family. Match the printed program and functional contract, preserve Rust object and joint layout bounds, and pin each closed wrapper, dispatch result and witness in the architecture inventory. Check the weekly eligible module names before and after each conversion.
- Migrate variable-length comparison, SHA-2 and VAES updates to the closed architecture-specific linkage relations. For AArch64 SHA-512, `VgSha512Audit` uses `sha512Runs` to prove `sha512Hw`. `Rind.Aarch64.Axioms` pins `sha512Hw`, `runsSha512`, `sha512_compress_blocks_closed` and their witnesses. Keep `aapcs64_call` under `#check_spec_boundary` in `Rind.Aarch64.AssemblyBoundary` and `sysv_x86_64_call` under the same check in `Rind.X86_64.AssemblyBoundary`, then retire each replaced assumption from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
- Separately, where direct proofs are feasible for the six small P448 operations (`add`, `sub`, `opp`, `selectznz`, `carry`, `relax`), make both reads and writes translatable through the fiat-crypto importer and quote checks. Prove the arithmetic over the Aeneas translation before dropping each Coq restatement.

## Related

- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - covers statement generation for remaining external-prover axioms
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the remaining two ABI axioms under `proofs/Foundations/Axioms/`
