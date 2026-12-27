# [M] Single-boundary MCDT for vendored VG Poly1305 and ChaCha20-Poly1305

## Goal

Eliminate the ~75.8 ns/call redundant `stmxcsr`/`ldmxcsr`/`lfence` round-trip paid on `MCDT_NO` CPUs (Intel Granite Rapids, AMD Zen 4/5) by vendored VG Poly1305 and ChaCha20-Poly1305 routines:

- Strip `call {vg_mcdt_enter}` (and its test/branch) from the only two vendored VG files in `rind` that emit it (`rind/src/low/x86_64/vg/vg_poly1305_blocks_ifma.rs` and `vg_poly1305_blocks_avx2.rs`), maintained cleanly in `admin/import-vg`, and prove both over VG's existing unguarded `inner` proofs.
- Switch the four Rust wrappers (`rind/src/low/x86_64/poly1305.rs` `update_ifma`/`update_avx2` and `chacha20poly1305.rs` `seal_ifma`/`open_ifma`) from `Mcdt::enter_restoring()` to `Mcdt::enter()` (matching every other x86_64 VG routine in `rind`, where `Mcdt::enter()` is 0 ns on `MCDT_NO` CPUs and sets/restores MXCSR once on vulnerable Intel CPUs).
- Delete `rind/src/low/x86_64/vg/vg_mcdt_enter.rs` and `Mcdt::enter_restoring()` (`rind/src/low/mcdt.rs`, `mcdt_none.rs`, `admin/vg-bridges`).
- Re-measure and retune `HaveIfmaForVgChaCha20Poly1305` and `VG_FROM` cutoffs on `MCDT_NO` CPUs (Granite Rapids, Zen 4/5) and MCDT-affected Intel CPUs so IFMA activates at shorter lengths where it now wins.

Non-goals: weakening MCDT mitigation on Intel CPUs without `MCDT_NO` (`admin/ct-vartime` continues to enforce `Mcdt::enter()` coverage over every MCDT instruction), or writing a new 4-way AVX2 stitched ChaCha20-Poly1305 assembly kernel for Zen 3/Arrow Lake.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Limit scope to single-boundary MCDT cleanup for VG Poly1305 / ChaCha20-Poly1305 (rejected: also writing a new 4-way AVX2 stitched ChaCha20-Poly1305 kernel, which would add substantial ungrounded x86_64 assembly sitting at `?` until Kraken covers it; dropping).
- ✅ Strip `call {vg_mcdt_enter}` from the 2 vendored VG Poly1305 routines (`vg_poly1305_blocks_{ifma,avx2}`), prove over VG's existing unguarded `inner` proofs, switch the 4 Rust wrappers to `Mcdt::enter()`, and delete `vg_mcdt_enter.rs` + `Mcdt::enter_restoring()` (rejected: keeping `call {vg_mcdt_enter}` and making `vg_mcdt_enter` check `low::mcdt::NEEDED`, which still breaks `VG.Spec.Mcdt.enterContract` and pays a call/ret + register-scrub epilogue per call).

Implementation steps:

1. **Strip `vg_mcdt_enter` from vendored VG Poly1305 routines (`admin/import-vg`):**
   - Update `admin/import-vg` and `admin/import-vg-models` so `vg_poly1305_blocks_ifma` and `vg_poly1305_blocks_avx2` emit their unguarded `inner` entry (no `call {vg_mcdt_enter}`, no `test eax, eax; je` fallback branch) and stop importing `vg_mcdt_enter.rs`.
   - Delete `rind/src/low/x86_64/vg/vg_mcdt_enter.rs` and remove its `mod` declaration and `admin/sources.toml` / `admin/vg-unused.toml` references.
2. **Switch Rust wrappers to `Mcdt::enter()` and delete `Mcdt::enter_restoring()`:**
   - Replace `Mcdt::enter_restoring()` with `Mcdt::enter()` in `rind/src/low/x86_64/poly1305.rs` (`update_ifma`, `update_avx2`) and `rind/src/low/x86_64/chacha20poly1305.rs` (`seal_ifma`, `open_ifma`).
   - Delete `Mcdt::enter_restoring()` from `rind/src/low/mcdt.rs` and `rind/src/low/mcdt_none.rs` (and its unit tests in `mcdt.rs`), and update `admin/vg-bridges` to expect `let _mcdt = Mcdt::enter();`.
   - Verify `admin/ct-vartime` still confirms every MCDT-sensitive instruction in `vg_poly1305_*` and `vg_chacha20_poly1305_*` runs under `Mcdt::enter()` on every path.
3. **Update VG Lean proofs:**
   - Point the x86_64 Poly1305 and ChaCha20-Poly1305 Lean proofs (`VerifiedGarbage/Impl/Poly1305/X86_64/{Ifma,Avx2}.lean`, `Proof/Poly1305/X86_64/{Ifma,Avx2,Update,UpdateCall}.lean`, `Proof/ChaCha20Poly1305/X86_64/CT.lean`, and `proofs/Rind/X86_64/{Poly1305Blocks,Poly1305Unbounded,ChaCha20Poly1305Audit,VgPoly1305Audit,VgPoly1305Ct}.lean`) at VG's unguarded `inner` definitions/theorems (requiring the caller's `Mcdt::enter()` guard rather than calling `vg_mcdt_enter`), preserving every existing functional and leakage theorem with zero new axioms or ISA instructions.
4. **Retune IFMA cutoffs & verify:**
   - Run paired `swole` sweeps of `chacha20_poly1305` (seal/open, 64 B to 16 KiB) and `aead_sealer` on `azure-x64` (Granite Rapids, `MCDT_NO`), Zen 4/5 (`MCDT_NO`), and an MCDT-affected Intel core (if available / via SDE check) to lower `HaveIfmaForVgChaCha20Poly1305` / `VG_FROM` cutoffs where IFMA now beats AVX2 cleanly (update `rind/src/low/x86_64/cpu.rs` and `poly1305.rs`, noting any `HUMAN_REVIEWED_FOUNDATIONS` / `ENVIRONMENT` re-hash goes through `@kixelated` CODEOWNERS review).
   - Run `admin/prove bytes`, `admin/prove lean --changed`, `admin/vg-bridges`, `admin/ct-vartime`, `admin/ct-sde`, `admin/ct-binsec`, `admin/ctgrind`, and `just ci`.

[PR #2837](https://github.com/kixel-ai/rind/pull/2837) covers the wrapper changes and the Zen 5 sweep. Keep this quest open for step 4. Run paired seal and open sweeps on Granite Rapids, Zen 4 and an MCDT-affected Intel CPU, then confirm or retune the cutoffs on those hosts.

## Hosts

- linux - Lean proof checking, `admin/ct-vartime`, and `admin/ct-sde` run on Linux
- x86_64 - x86_64 AVX-512 IFMA benchmarking (`azure-x64`) and SDE checks require x86_64

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - removing `vg_mcdt_enter` lets VG pruning sever the unused `Mcdt` proof module too
