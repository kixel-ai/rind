# [S] Remove heap allocation from AArch64 VG PBKDF2 verify

## Goal

Eliminate the unbounded infallible heap allocation (`alloc::vec![0u8; previously_derived.len()]`) in AArch64 `pbkdf2::Secret::verify` (`rind/src/mid/pbkdf2_vg.rs`) so verifying an untrusted `previously_derived` slice of any RFC 8018-legal length (up to `hash_len * u32::MAX`) never OOM-aborts, while keeping verified-garbage's fast AArch64 assembly path allocation-free on a fixed stack buffer for practical output lengths (`<= 256` bytes) and falling back to block-by-block `Rind::verify` above that cap.

Non-goals: changing PBKDF2's public API or error variants, modifying vendored `vg_pbkdf2_hmac_*` assembly ABIs, capping `Secret::verify` below RFC 8018's `u32::MAX` block limit, or changing x86_64/armv7/portable PBKDF2 behavior.

## Plan

Culprit PRs: [kixel-ai/rind#850](https://github.com/kixel-ai/rind/pull/850) introduced `alloc::vec![0u8; previously_derived.len()]` in `rind/src/mid/pbkdf2_vg.rs::Key::verify` because VG's AArch64 routine derives from block 1 up to `out.len()` without a starting-block parameter, and [kixel-ai/rind#890](https://github.com/kixel-ai/rind/pull/890) proved functional correctness in Lean without modeling allocator OOM. Because `check_len` permits up to `u32::MAX` blocks (~256 GiB for SHA-512), passing a huge untrusted `previously_derived` slice to `pbkdf2::Secret::verify` on AArch64 triggers an infallible OOM abort (violating `AGENTS.md`'s hostile-input bounded-cost rule), whereas `high::pbkdf2::Rind::verify` already verifies block-by-block with zero heap allocation. Even on typical 20–64 byte verifies, `mid::pbkdf2_vg` currently pays a heap allocation, `zeroise`, and free on every call.

Decided 2026-12-25 (maintainer delegated via `/quest-plan`): ✅ verify `previously_derived.len() <= 256` on a fixed stack buffer via VG and fall back to block-by-block `Rind::verify` (keyed from `vg`'s normalized HMAC key bytes) above 256 bytes, keeping zero heap allocation and exact RFC 8018 parity across all lengths (rejected: using `try_reserve_exact` and returning an allocation error, which still allocates gigabytes when RAM permits and diverges from `Rind::verify`; rejecting outputs longer than a fixed cap below RFC 8018's limit; adding a starting-block parameter to vendored VG assembly).

Implementation steps:

1. **Stack-buffered VG verify with `Rind::verify` fallback (`rind/src/mid/pbkdf2_vg.rs`, `rind/src/high/pbkdf2.rs`):**
   - In `rind/src/mid/pbkdf2_vg.rs`, define `const MAX_VERIFY_STACK: usize = 256;` (covering 20/32/48/64-byte digests and up to 4× SHA-512 blocks without heap allocation) and expose `pub(crate) fn key_bytes(&self) -> &[u8]` returning `&self.key[..self.len]`.
   - Change `Key::verify` to return `Option<Result<(), Error>>`: validate `previously_derived.len() >= self.tag_len` and `self.check_len(previously_derived.len())` first (returning `Some(Err(Error::WrongLength))` on invalid lengths), return `None` when `previously_derived.len() > MAX_VERIFY_STACK`, and otherwise derive into `let mut derived = [0u8; MAX_VERIFY_STACK];` on the stack (`&mut derived[..previously_derived.len()]`), compare with `ct_equal`, and return `Some(Ok(()))` or `Some(Err(Error::BadSignature))` (leaving the stack temporary unwiped per `AGENTS.md`, and dropping `alloc` / `zeroise` from `Key::verify`).
   - In `rind/src/high/pbkdf2.rs::Secret::verify`, handle `Keyed::Vg(algorithm, vg)` by matching `vg.verify(iterations, salt, previously_derived)`: on `Some(result)` return it; on `None` run `Rind(hmac::Key::new(algorithm.get(), vg.key_bytes())).verify(iterations, salt, previously_derived)` (which reuses `vg`'s normalized HMAC key and verifies block-by-block with zero heap allocation, preserving `docs/architecture.md`'s `high -> mid -> low` layering).
2. **Proofs (`proofs/Rind/Aarch64/Pbkdf2Vg.lean`, `proofs/Rind/X86_64/Pbkdf2.lean`, `proofs/Rind/X86_64/Kdf/FunsExternal.lean`):**
   - Update the opaque `mid.pbkdf2_vg.Key.verify` signature and add opaque `mid.pbkdf2_vg.Key.key_bytes` in `proofs/Rind/X86_64/Kdf/FunsExternal.lean` (stand-ins only, no `HUMAN_REVIEWED_FOUNDATIONS` change; `Keyed::Vg` remains unreachable on x86_64/portable).
   - Update `vg_key_verify_spec` in `proofs/Rind/Aarch64/Pbkdf2Vg.lean` (removing `alloc.vec.from_elem_global_spec` and `low.generic.zeroise.zeroise`) and compose the `None` fallback branch in `Secret::verify` with `Rind::verify`'s existing theorem using `hmacOf_vgKeyBytes` (already proved in `Pbkdf2Vg.lean`), preserving the exact existing `Secret::verify` functional and `PanicFree` statements with zero new axioms.
3. **Tests & validation:**
   - Add tests in `rind/src/high/pbkdf2.rs` covering `Secret::verify` across all four hashes at boundary lengths (`tag_len`, `256`, `257`, `320` bytes — both matching and single-bit-flipped mismatches) plus `tag_len - 1` (`WrongLength`), verifying `Keyed::Vg` agrees with `Keyed::Rind` on AArch64.
   - Extend `secret_password` (for `admin/ctgrind`) and `ct_qemu_pbkdf2` (for `admin/ct-qemu`, which traces VG's hardware SHA-384/SHA-512 paths that Valgrind hides) in `rind/src/high/pbkdf2.rs` to verify one output length above 256 bytes (e.g., 300 bytes) alongside 100 bytes, so both the stack VG path and the `None` `Rind::verify` rekeying fallback are constant-time checked.
   - Run `just prove lean --changed`, `admin/ctgrind`, `admin/ct-binsec`, `sh/subshell.sh ct-qemu-aarch64 -- admin/ct-qemu --target aarch64-unknown-linux-gnu pbkdf2`, and `just ci` on Linux AArch64 (`azure-arm`).

## Hosts

- linux - Lean proof checking, `admin/ctgrind`, `admin/ct-binsec`, and `admin/ct-qemu` run on Linux
- aarch64 - `mid::pbkdf2_vg` and its VG assembly tests/traces run only on AArch64 (`azure-arm`)

## Related

- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - later refactors `pbkdf2::Secret<H>` to be monomorphic; landing this small fix first keeps `Secret::verify` allocation-free before and after
- [Explicit additive std, alloc, and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - depends on removing `alloc::vec!` from `mid/pbkdf2_vg.rs` for allocator-free `#![no_std]` AArch64 linking
