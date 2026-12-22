# [L] Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly

## Goal

`rind/src/low/aarch64/{aes,aes_cbc,aes_ctr,aes_gcm,ghash}.rs` and the `uint8x16_t` key wrappers in `aes128_gcm_*.rs`, `aes256_gcm_*.rs`, and `aes_gcm_vg.rs` use no `core::arch` SIMD intrinsics or `uint8x16_t` struct fields: every SIMD AES/GHASH kernel runs assembly checked by `admin/prove bytes` with Lean functional and leakage proofs on the `ArmPilot`/Sail-grounded AArch64 ISA layer, Aeneas translates the Rust wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/Aarch64/AesGcmModel.lean` is deleted from `admin/lean_foundations.py` within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`s2n-bignum`, `aws-lc`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- Replace `uint8x16_t` round-key and GHASH-table fields across `aes.rs`, `aes_cbc.rs`, `aes_ctr.rs`, `aes_gcm.rs`, `ghash.rs`, `aes{128,256}_gcm_{enc,dec}*.rs`, and `aes_gcm_vg.rs` with aligned `[u8; 16]` / `[u64; 2]` arrays so Aeneas translates the key/dispatch wrappers without `Neon.lean` types.
- Reuse audited `s2n-bignum` (`aes128_gcm_*`, `aes256_gcm_*`) and `aws-lc` (`ghash_neon_armv8`, `aes_gcm/{enc,dec}192`) assembly wherever it meets the 3% speed budget, and replace the remaining crypto-extension AES key schedule, CBC, CTR, PMULL GHASH (`one_block`, `eight_blocks`, `short`, `Aggregate`), and NEON fallback wrappers with minimal `global_asm!` routines (Linux + Apple symbol conventions).
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean using instruction forms covered by `ArmPilot` Sail refinement, and verify with `admin/prove bytes`, `admin/prove lean`, `admin/ctgrind`, `admin/ct-qemu`, and `admin/ct-vartime`.
- Delete `proofs/Rind/Aarch64/AesGcmModel.lean` and remove it from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks on Apple silicon and Neoverse across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection to confirm no >3% regression.

The first ABI slice stores AES-128/192/256 encryption and decryption schedules as aligned byte arrays and PMULL tables as aligned pairs of 64-bit words. CBC, CTR, short AES-GCM, stitched AES-GCM and the VG AES-192 context consume the arrays. The intrinsic kernels still use vectors internally.

The second slice replaces single-block crypto-extension encryption and decryption for all three key sizes. It uses one `naked_asm!` macro in place of separate `global_asm!` sources so both platforms share typed signatures and the ABI harness. `admin/prove lean RindIsa.Rust` checks all six programs against the release ELF objects and `admin/prove bytes` checks the Apple build. `Rind.Aarch64.AesBlock` proves their stores and leakage traces on RindIsa. The ISA remains unaudited.

The third slice converts crypto-extension encryption schedules in place to the FIPS 197 equivalent inverse schedules for AES-128/192/256. The three fixed-size assembly kernels load every key before writing, reverse the key order and apply AESIMC only to the interior keys. `Rind.Aarch64.AesBlock` proves their memory updates and leakage on RindIsa. The Aeneas bindings quote the macro and use those same reversed `eqInvRoundKeys`.

The fourth slice replaces crypto-extension AES-128 forward key expansion. The fixed-size assembly kernel writes all eleven round keys directly to the output. `Rind.Aarch64.AesBlock` proves the stores against Vale’s FIPS 197 `keyToRoundKeys` and proves the leakage trace depends only on the two pointers. Paired Neoverse V3 measurements against the preceding slice showed +0.07% for GCM key setup and +1.64% for CBC decryption key setup. Across AES-KW/KWP wrap and unwrap at 16 and 32 bytes the largest slowdown was 2.27% on 16-byte KW unwrap.

Slice 4 decision (`quest advise`): keep `aes128_expand` as a trusted, quote-checked `#[inline(never)]` wrapper around `MaybeUninit`. Aeneas translates its callers. `aesBlock.expand_correct` proves the kernel initializes all 176 bytes before `assume_init`. The inline zero-initialized array generated six zero stores and an extra schedule copy, slowing CBC setup by 5.63% and 16-byte KW unwrap by 3.24%. Reordering still cost 6.22% on CBC setup. Returning the schedule through AAPCS64 x8 would require extending the ABI trampoline, which passes x0–x7.

The fifth slice replaces AES-192 and AES-256 forward expansion with fixed-size assembly using the same quote-checked wrappers. `Rind.Aarch64.AesBlock` proves both kernels write all 208 and 240 bytes, respectively, from Vale’s `keyToRoundKeys` and proves pointer-only leakage. The three expansions share the four-word prefix update. Paired Neoverse V3 measurements against Slice 4 showed −2.89% and −2.39% for AES-192 and AES-256 CBC decryption key setup and −3.62% and −3.48% for GCM key setup.

The sixth slice replaces the crypto-extension CTR by-eight kernels with three fixed-size assembly programs, one per key size, each looping over every 128-byte chunk of a call. `Rind.Aarch64.AesCtr8` proves on RindIsa, with a loop invariant over the chunks, that each program XORs every block with the cipher of its counter block and preserves x30. `Rind.Aarch64.AesBlock` proves its traces depend only on the pointers and the chunk count, and `Rind.Aarch64.AesCtr8Sail` lifts both to paired Sail runs through `proven_loaded`. The Aeneas bindings bind the safe wrappers to exactly those stores, which retires the CTR hand model. Paired measurements against Slice 5 across the published AES-128, AES-192 and AES-256 CTR rows at 32 B, 1200 B, 1350 B and 16 KiB changed by −1.35% to −6.46% on Neoverse V3. On Apple M5 Pro they changed by −0.66% to −5.63% at 1200 B, 1350 B and 16 KiB except AES-128 16 KiB (+1.89%), and by +1.21% to +4.78% at 32 B.

Decided 2026-12-21 (maintainer, `/quest-yolo`): ✅ approve a speed-budget exception for Apple M5 Pro AES-256-CTR at 32 B, +3.54% (+2.34% to +4.78%, within noise) and then +4.78% (+3.71% to +6.25%, 2.0× noise) in a rerun, about 0.5–0.8 ns a call, and prove the loop kernel, which keeps the bulk gains on both hosts (rejected: tuning the 32 B path further, where two targeted attempts changed nothing measurable; reverting to the per-chunk kernel with an exception for Apple AES-128 16 KiB at +3.6%, which gives up Neoverse's 4.7–6.5% and Apple's 1.8–5.6% gains).

Slice 7 replaces AES-128/192/256 CBC encryption and decryption on the crypto extension with six fixed-size `naked_asm!` routines. `Rind.Aarch64.AesCbc` proves their exact in-place stores, register preservation and pointer/count-only leakage on RindIsa. The encryption loop carries the chain before its final key XOR. Decryption preserves the last input ciphertext across eight-block groups and the scalar tail. `cbcApply_asm` in `AesModesLow.lean` relates the Aeneas bindings to every stored block, and the low-level mode proofs identify the shared recurrence with SP 800-38A over Vale’s AES and FIPS 197’s equivalent inverse cipher. `AesCbcSail` and `AesCbcDecSail` lift both directions through RET with `proven_loaded`. ArmPilot Sail now refines AESD and AESIMC.

The ABI/path test passes on the tuned caller-saved decrypt schedule. Paired `swole bench 45fc34aff` measurements on Neoverse-V3 covered all 24 AES-128/192/256 CBC encrypt/decrypt rows at 32 B, 1200 B, 1350 B and 16 KiB. Encryption changed by 0.00% to +2.87%, and decryption changed by −0.18% to −2.22%, so every row stayed within the 3% budget. These are wall-clock measurements with rusage and the reported intervals.

Slice 7 decision (`quest advise`, AFK coordinator ruling):

- AFK: continue implementation with the new proof design and do not land unproven assembly. Keep CBC decrypt in `RindIsa` until AESD/AESIMC Sail grounding lands.
- AFK: retain the fixed-size assembly tail because the assigned scope requires six proved CBC kernels and the 32 B measurements do not show a tail regression.

Decided 2026-12-21 (maintainer, https://github.com/kixel-ai/rind/pull/2471#issuecomment-7927327586): ✅ write new PMULL GHASH assembly over the existing 12-entry table with ArmPilot/Sail functional and leakage proofs, and leave short AES-GCM and deleting `AesGcmModel.lean` to Slice 10 (rejected: routing PMULL through aws-lc's NEON routine, whose one-entry table gives wrong tags; splitting the assembly into a prerequisite).

Slice 9 replaces PMULL GHASH key setup and `Ghash::add`'s block loops with two `naked_asm!` routines in `ghash_pmull.rs`. They keep the 12-entry table s2n-bignum's stitched kernels also read. The hash is now sixteen network-order bytes on either table, so Aeneas translates one `Ghash::add` for both. `Rind.Aarch64.GhashPmullAsm` proves the table is `htable8` of the twisted key, the update is SP 800-38D's GHASH for any block count, and both traces depend only on pointers and the block count. `GhashPmullSail` lifts both through RET with `proven_loaded`. Ten NEON models no Rust calls any more are gone from `Neon.lean`. On Neoverse V3 the published AES-GCM seal and open rows changed by −1.7% to +0.5%, and the key setup rows slowed by 0.5% to 1.4%. On Apple M5 Pro key setup got 0.6% to 1.4% faster, the seal and open rows at 32 B, 1200 B and 16 KiB changed by −0.7% to +1.0%, and at 1350 B they slowed by 1.3% to 3.0%: AES-128 sealing measured +2.67%, +2.85% and +2.99% in three runs, with intervals up to +3.11%, about 4 ns a call. The AAD, the partial block and the length block are separate calls that pass the hash through memory, which is the likely cause but unmeasured. Slice 10 can try hashing the last two together.

### Remaining work

- Slice 10: replace the short AES-GCM path's intrinsics (`short`, `Aggregate`, `mul!` and `reduce!`). Register its emitted bytes and prove it against the grounded ISA.
- Remove `AesGcmModel.lean` and its registrations once all its callers are covered.
- Complete the proof and constant-time checks above and paired Apple and Neoverse measurements across the remaining paths. Neoverse measurements cover single-block QUIC header protection and AES key wrap and unwrap. The inverse schedule slice also covers CBC decryption setup for all three key sizes and AES-KW/KWP unwrap for 16- and 32-byte inputs. Apple measurements cover CTR and GHASH, and remain open for the single-block, key-schedule and CBC slices.

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds the AArch64 Lean ISA semantics for `✓`
- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - coordinates the short-message aarch64 AES-GCM hot path
