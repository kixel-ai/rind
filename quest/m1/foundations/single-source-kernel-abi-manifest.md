# [S] Spike single-source Kernel ABI and public byte-range secrecy metadata on AArch64 VgChaCha20

## Goal

Extend `admin/wrapper-abi` with an explicit per-argument **public byte-range** specification (`[(offset, length)]`, defaulting to `[]` = wholly secret) and a separate, non-trusted Lean secrecy view over `rind.abi.Operands`, piloted on **AArch64 `VgChaCha20`** (`vg_chacha20_init`, `vg_chacha20_apply_neon`, `vg_chacha20_apply_sve2` — which already use `Operands` via `proofs/Rind/Aarch64/VgCallLayout.lean`, have `admin/ct-binsec` `CONTRACTS`, and exercise both zero-partial-leak `init` and partial-range `apply` bytes `128..136`), so one single-source descriptor checks agreement across Lean `Operands`, the Lean `ConstantTime` public-observation contract, `rind/src/low/abi.rs` canary calls, and `admin/ct-binsec`'s `CONTRACTS` — closing the silent observation-drift gap documented in `proofs/docs/vg.md` without expanding trusted `proofs/Rind/CallDesc.lean`.

Non-goals: modifying `CODEOWNERS`-trusted `proofs/Rind/CallDesc.lean`, `SysV.lean`, or `Aapcs64.lean`, introducing a parallel `kernels.toml` that codegens Rust `extern` wrappers, migrating x86_64 VG `*Linked` families onto `Operands` in this spike (tracked in `/quest/m1/foundations/unify-ffi-axioms.md` and `/quest/m1/foundations/generic-abi-descriptor.md`), or weakening `#check_spec_boundary` / `CODEOWNERS` foundation rules.

## Plan

Decided 2026-12-26 (maintainer, `/quest-plan` clean-room architecture + review):
- ✅ Extend existing `admin/wrapper-abi` with per-argument public `(offset, length)` byte ranges (defaulting to `[]` = wholly secret) and a separate non-trusted Lean secrecy view over `Operands` (leaving trusted `proofs/Rind/CallDesc.lean` untouched), piloted on AArch64 `VgChaCha20` (`vg_chacha20_init`, `vg_chacha20_apply_neon`, `vg_chacha20_apply_sve2`) to cross-check Lean CT contracts, `low/abi.rs` canary calls, and `admin/ct-binsec` `CONTRACTS` (rejected: adding secrecy directly to trusted `CallDesc.lean`; binary per-arg `public`/`secret` flags that cannot express partial-buffer leaks like `APPLY`'s bytes `128..136`; introducing a parallel `kernels.toml` Rust codegen DSL; piloting on `SHA-256` or x86_64 `VgChaCha20` which lack one half of the cross-check).

Implementation guidance:
1. **Per-argument public byte-range metadata in `admin/wrapper-abi`:**
   - Extend `admin/wrapper-abi/families/Aarch64/VgChaCha20.py` (and the shared schema in `admin/wrapper-abi`) with explicit public byte ranges per argument (`[]` by default = wholly secret; e.g. `vg_chacha20_init` has `[]`, while `vg_chacha20_apply_{neon,sve2}` declares arg 0 bytes `(128, 8)` plus public pointer/length metadata).
   - Keep `proofs/Rind/CallDesc.lean` untouched so zero new trusted code enters `CODEOWNERS`.
2. **Non-trusted Lean secrecy view + mechanical cross-checks:**
   - Emit or check a non-trusted Lean secrecy view over `proofs/Rind/Aarch64/Generated/VgChaCha20Linked.lean`'s `Operands` (`chacha20_init_operands`, `chacha20_apply_operands`) and prove/check in `proofs/Rind/Aarch64/VgChaCha20Ct.lean` (or a sibling audit module) that the derived public-observation predicate matches the `ConstantTime` contract's `.pub` relation (`chacha20InitContract` / `chacha20ApplyContract`).
   - Add a checker in `admin/wrapper-abi` (wired into `just ci` / `admin/vg-bridges`) verifying that every routine in the pilot family:
     1. Has a matching `low::abi::call!` canary harness entry in `rind/src/low/abi_inventory.rs` / `abi.rs` matching its calling convention and argument count.
     2. Matches the exact `(arg, offset, len)` public observations and output lengths declared in `admin/ct-binsec`'s `CONTRACTS["aarch64"]["ct_binsec_chacha20_vg"]`, failing loud on any drift (`proofs/docs/vg.md`).
   - Add negative unit tests verifying that changing a public byte range, omitting an observation, or drifting a `ct-binsec` tuple fails the checker before Lean or BINSEC runs.
3. **Verify:**
   - Run `just prove lean --changed`, `admin/prove-bytes-test`, `admin/vg-bridges-test`, `admin/ledger check`, `admin/ct-binsec` scoped to `ct_binsec_chacha20_vg` (on AArch64 or its dry-run/contract test), and `just ci`.
   - Note rollout steps in the PR body for the remaining AArch64 `VgCallLayout` families (`VgChaCha20Poly1305`, `VgP256`, `VgP384`, `VgPbkdf2`) and for x86_64 VG families once they migrate onto `Operands`.

## Role

- advice - aligning constant-time public-observation contracts across Lean and BINSEC requires careful verification of secrecy boundaries

## Hosts

- linux - Lean proof checking, `admin/wrapper-abi`, and `admin/ct-binsec` checks run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - establishes `CallDesc` across remaining assembly families
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - migrates remaining x86_64 VG families onto `CallDesc` / `Operands`
- [Collapse per-family ABI axioms to one per audited ISA](/quest/m1/foundations/retire-ct-compare-and-collapse-abi.md) - collapses per-family ABI axioms on top of `CallDesc`
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - guards non-vacuity of `CallDesc` rules
- [kixel-ai/rattle2#465](https://github.com/kixel-ai/rattle2/issues/465) - companion cross-repo issue to share `low/abi.rs` canary trampolines across `rattle2`, `rind`, and `kodecs`
