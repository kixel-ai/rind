# [L] Share closed ABI axioms by calling convention and assembly family

## Goal

Replace every per-routine assembly FFI axiom with a kernel-checked wrapper theorem using one closed rule per assembly family under `sysv_x86_64_call` or `aapcs64_call`. Keep each rule limited to calling-convention and linkage facts, with the machine computation proved separately.

Lean follows every constructor in a rule’s input relation. Keep unrelated families in separate relations so [their foundations](https://github.com/kixel-ai/rind/issues/2378) do not affect each other’s marks. Share the rule across variants and parameter sets. Audit each family on each architecture.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): Pass execution evidence to each family's existing contract boundary and instantiate it in audit modules, as for ChaCha20-Poly1305. This keeps concrete VG registrations out of ordinary proofs and preserves weekly nanoda coverage.
- Decided 2026-12-17 (afk, /quest-afk): Stage the first 42 replacements separately. The [PR decisions](https://github.com/kixel-ai/rind/pull/2180) record maintainer approval for this stage and the audit split. Keep this quest open until the remaining 48 VG, eight comparison and SHA-2, and two VAES update assumptions are gone.
- Decided 2026-12-17 (afk, /quest-afk): The second stage migrates the six ChaCha20 stream contracts (`init` and `apply` on both targets) and leaves 43 VG contracts, including aarch64 RSA precompute, which landed in the meantime. The SHA-512 slice retired one AArch64 VG contract and the AArch64 P-256/P-384 curve slice five more. AArch64 RSA public precomputation retired one more and AArch64 PBKDF2 retired four. The x86_64 HMAC-SHA-384 and HMAC-SHA-512 key setups retired two, leaving 30 VG contracts in `proofs/allowed-axioms.jsonl`. `StreamRuns` stops at `chacha20_apply_keystream`, the streaming sealer and x86_64's separate passes, which `ChaCha20Audit.lean` closes.
- Convert the remaining VG calls in `admin/vg-bridges` family by family. Match the printed program and functional contract, preserve Rust object and joint layout bounds, and pin each closed wrapper, dispatch result and witness in the architecture inventory. Check the weekly eligible module names before and after each conversion.
- Migrate variable-length comparison, SHA-2 and VAES updates to the closed architecture-specific linkage relations. For AArch64 SHA-512, `VgSha512Audit` uses `sha512Runs` to prove `sha512Hw`. `Rind.Aarch64.Axioms` pins `sha512Hw`, `runsSha512`, `sha512_compress_blocks_closed` and their witnesses. For x86_64 HMAC, `VgHmacAudit` proves `hmacVg`, and `Rind.X86_64.Axioms` pins it, `runsHmac512`, `key_sha384_closed`, `key_sha512_closed` and their witnesses. Keep every family rule under `#check_spec_boundary` in its architecture’s `AssemblyBoundary`, then retire each replaced assumption from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
- Separately, where direct proofs are feasible for the six small P448 operations (`add`, `sub`, `opp`, `selectznz`, `carry`, `relax`), make both reads and writes translatable through the fiat-crypto importer and quote checks. Prove the arithmetic over the Aeneas translation before dropping each Coq restatement.

## Related

- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - covers statement generation for remaining external-prover axioms
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - houses the family ABI axioms under `proofs/Foundations/Axioms/`
