# [L] Share the bitsliced AES lane implementation and proofs across portable and armv7

## Goal

The portable backend (32-bit and 64-bit) and armv7 without NEON run the same plain-Rust `u32` lane bitsliced AES source as x86_64 ([kixel-ai/rind#2514](https://github.com/kixel-ai/rind/pull/2514)), proven in Lean via Aeneas for key setup, single-block encryption and decryption, CTR (including partial final blocks), and CBC encryption and decryption on armv7, 32-bit portable (`Mcu`), and 64-bit portable (`Portable`). The old `aes_nohw.c` port (`rind/src/low/generic/aes_nohw.rs`) and its armv7-only proofs (`proofs/Rind/Armv7/AesNohw*.lean` for the old layout) are deleted, armv7 AES-GCM's existing `?` rows stay green, and ctgrind/ct-vartime checks continue to cover every target.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`):

- ✅ Move both the portable backend and armv7 without NEON onto x86_64's `u32` lane source, prove key setup, both block directions, CTR, and CBC on 32-bit and 64-bit targets, and delete the old `aes_nohw.c` port and its armv7-only proofs (rejected: sharing on 32-bit targets only; closing the issue and proving the old code).
- ✅ Accept bulk AES running about 1.66x slower on 64-bit CPUs whose builds do not vectorize, such as `riscv64gc`: no published row in `docs/benchmarks.md` covers them, and `docs/platforms.md` prefers ChaCha20-Poly1305 there (rejected: keeping and separately proving the 64-bit word layout). Still measure a real scalar 64-bit target below.
- Note on x86_64: [kixel-ai/rind#2514](https://github.com/kixel-ai/rind/pull/2514) has an open maintainer question on whether plain Rust is x86_64's final form or whether [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) later replaces x86_64's SSE2 tier with assembly. If assembly is chosen for x86_64, x86_64 stops sharing the source while portable (32-bit and 64-bit) and armv7 without NEON still share this lane implementation and its Lean proofs and still drop the old port.

### Shared Rust implementation

- Move the plain-Rust `u32` lane implementation from `rind/src/low/x86_64/aes_nohw.rs` into `rind/src/low/generic/aes_nohw.rs` (replacing the `aes_nohw.c` port) and wire `rind/src/low/portable/aes.rs` (which `low/arm/aes.rs` uses when NEON is absent) and `rind/src/low/x86_64/` onto it.
- Keep `Schedule` stored in `portable::aes::{AesKey, AesDecKey}` (`Clone`, `Zeroable`, zeroised on `Drop`) while x86_64's `NohwKey` keeps rebuilding `Schedule` per call so `x86_64::AesKey` stays small. Storing `Schedule` (488 bytes on 64-bit, 484 bytes on 32-bit, against 968 and 484 bytes today) avoids the single-block rebuild slowdown (0.92x of today's 64-bit time stored vs 1.11–1.18x rebuilt in x86_64 proxy timings).
- Add partial final-block CTR glue for `Schedule::ctr32(&ivec, inout: &mut [u8])`, which `rind/src/low/portable/aes_ctr.rs` and `rind/src/mid/portable/aes_gcm.rs` call with arbitrary byte lengths (#2514's `ctr32` takes whole 16-byte blocks).
- Run `aes_nohw`'s unit tests (FIPS 197 vectors, arbitrary lengths, mode cross-checks) against the portable and armv7 paths as well, and update `ALGORITHMS.md`, `admin/upstream-licenses.toml`, `admin/sources.toml`, and `admin/test-scope.toml` for the removed `aes_nohw.c` port.

### Benchmarks

- Triage proxies (AES-128 on x86_64, rustc 1.98.1, `opt-level = 3`, against today's 64-bit port): one block stored took 0.92x vectorized / 0.94x scalar (1.11–1.18x / 1.25x rebuilt); key setup with round keys took 0.90x / 0.94x; 72-block CTR took 0.55x vectorized / 1.66x scalar (without vectorization, 4 lanes matched 1 at 4.88 vs 4.91 µs; against the old 32-bit CTR, lanes took 0.97x scalar). Published rows cover only the `portable` column on x86_64 (`--cfg rind_portable`).
- Measure before locking target lane counts (`1` vs `4`, since `AesNohwLanes.lean` is generic in `N`): armv7 without NEON, a real scalar 64-bit target (such as `riscv64gc`), the published `portable` rows (`--cfg rind_portable`), and short AES-GCM and partial-block CTR. Confirm no published row regresses past `AGENTS.md`'s 3% budget.

### Lean proofs and constant time

- Proofs transfer as shared Lean proof source specialized and kernel-replayed per Aeneas target (`Armv7.Aes`, `Portable.Aes`, `Mcu.Aes`), following `admin/prove`'s existing extraction and `sed` specialization pattern. Keep current armv7 and portable proof evidence until the replacement is proven on each target.
- Reuse `proofs/Rind/X86_64/AesNohwKey.lean`'s `KeyIs.schedule` (which already separates `NohwKey` from `ScheduleIs`), `AesNohwLanes.lean` (generic in `N : Usize`), and the block/CTR/CBC modules. Discharge `AesNohwCtr.lean`'s `8 * c.val.length ≤ Usize.max` bound on 32-bit targets from the input slice length (each 8-block chunk is 128 bytes), and prove the new partial-block CTR glue.
- Prove key setup, `encrypt_block`, `decrypt_block`, `ctr32`, `cbc_encrypt`, and `cbc_decrypt` on `Armv7`, `Mcu`, and `Portable`, leaving public API, dispatch, key wrap, QUIC, and one-shot GCM composition to [aes-portable](/quest/m3/verified/aes-portable.md) and [aes-modes-cells](/quest/m3/verified-armv7/aes-modes-cells.md).
- Move `proofs/Rind/Armv7/AesGcm.lean` (which imports `AesNohwCtr` and uses `Keyed`) and `proofs/Rind/Armv7/AesWitnesses.lean` onto the new lane module in the same PR so armv7's AES-GCM `?` rows stay green. Delete the old armv7-only `AesNohw*.lean` proofs, update `benchmarks/verified.toml`'s armv7 AES-GCM description, `admin/lean-reviewed`, and `proofs/docs/aes.md`, and refresh `benchmarks/lean-proofs.json` [as its rules say](/CONTRIBUTING.md#benchmark-proof-marks).
- These Lean proofs cover functional correctness only. Keep `admin/ctgrind` and `admin/ct-vartime` checking key setup, block ops, CTR, CBC, and GCM across x86_64, armv7, and portable targets.

## Waiting

- kixel-ai/rind: [kixel-ai/rind#2514](https://github.com/kixel-ai/rind/pull/2514) lands the plain-Rust `u32` lane implementation (`rind/src/low/x86_64/aes_nohw.rs`) and its Lean proofs (`proofs/Rind/X86_64/AesNohw*.lean`) on `main`. Check with `gh pr view 2514 --repo kixel-ai/rind --json state,mergedAt` (waiting on the PR rather than `## Required` on `x86-aes-gcm.md` because #2514 is a slice that leaves `x86-aes-gcm.md` open).

## Closes

- [#2531](https://github.com/kixel-ai/rind/issues/2531)

## Related

- [Replace x86_64 Rust AES, AES-GCM, GHASH, and bitsliced SSE2 intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - introduces the x86_64 lane source in #2514; may later replace x86_64's copy with assembly
- [armv7's AES block, AES-CTR, and AES-CBC rows earn the ✓](/quest/m3/verified-armv7/aes-modes-cells.md) - connects the shared armv7 lane proofs into `AesModes.lean` and `verified.toml`
- [Prove the portable backend's AES and one-shot AES-GCM](/quest/m3/verified/aes-portable.md) - composes the shared 32-bit and 64-bit portable lane proofs through the public APIs
