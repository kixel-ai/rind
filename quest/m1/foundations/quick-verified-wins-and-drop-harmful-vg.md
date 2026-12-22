# [S] Unblock x86_64 SHA-3 verified marks and drop unbenchmarked aarch64 AES-192 VG path

## Goal

Land two zero-tradeoff proof and speed cleanups ahead of broader ISA grounding: (1) decouple the accidental `VG.Mem` import leak from `proofs/Rind/X86_64/DigestDispatch.lean:187-194` so all 6 `sha3-*` rows on every `x86_64` host (+24 cells) earn `✓` with zero ISA/spec work; and (2) drop `vg_aes_gcm_{encrypt,decrypt}_prepared_aes` (`rind/src/low/aarch64/aes_gcm_vg.rs`), an unbenchmarked AES-192-only VG path whose `long_aes192` check slows published aarch64 AES-128/256 short messages by 1–4 ns (+1–10%) and pulls `Rind.Aarch64.VgAesGcm` into aarch64 AES-GCM proofs.

Non-goals: dropping `vg_hmac_sha{384,512}_init_avx512` (which beats non-VG on Granite Rapids; left to [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs.md)'s remaining AVX-512 FP16 measurement), splitting `p384_generate` out of `p384-ecdh` (since `p384-ecdh` benchmarks `PrivateKey::generate + public_key + agree` and runs VG's `vg_ec_p384_public_key`), or grounding remaining VG ISA models.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ ship these two verified, zero-tradeoff cleanups immediately in `m1/foundations`.

1. **x86_64 SHA-3 (+24 `✓` cells across 4 hosts):**
   - `sha3Family_fips202` is already `null` (audited) in `benchmarks/lean-proofs.json`, but `proofs/Rind/X86_64/DigestDispatch.lean:187-194` pulls `HmacStates` (`FunsExternal.lean:3, 152-168`) and transitively `VerifiedGarbage.TCB.Mem` through an unused `.SHA512` branch.
   - Isolate the SHA-3 dispatch theorem/module from `HmacStates`/`VG.Mem`, replay `Rind.X86_64.DigestDispatch` on Linux, and promote `x86_64` `sha3-256/*` and `sha3-512/*` to `✓` in `benchmarks/verified.toml` and `benchmarks/lean-proofs.json`.
2. **Drop `vg_aes_gcm_{encrypt,decrypt}_prepared_aes` (`rind/src/low/aarch64/aes_gcm_vg.rs`):**
   - Covers only unbenchmarked AES-192 on `!HaveSha3`, violates `AGENTS.md`'s rule against unproven fast paths for unbenchmarked key sizes, and its `long_aes192` check (`aarch64/aes_gcm.rs:31, 49, 64-68`) adds 1–4 ns (+1–10%) to every short AES-128/256 call (`ALGORITHMS.md:1915`).
   - Remove `aarch64/aes_gcm_vg.rs`, its VG `.byte` files, `long_aes192` dispatch checks, and `Rind.Aarch64.VgAesGcm` proof/ledger references; confirm paired `swole` improves or preserves short aarch64 AES-128/256-GCM latency.
3. **Verify:** run `just ci`, `admin/ledger check`, `admin/prove bytes`, scoped `admin/prove lean` on Linux, and `admin/bench-report render`.

## Hosts

- linux - `admin/prove lean` and `admin/prove bytes` run on Linux

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - broader VG routine audit and module pruning (including AVX-512 FP16 HMAC measurement)
- [Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) - touches `rind/src/low/aarch64/aes_gcm.rs`
