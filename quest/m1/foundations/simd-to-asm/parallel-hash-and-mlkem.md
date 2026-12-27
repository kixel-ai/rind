# [L] Replace x86_64 and aarch64 multi-way Keccak, 8x ML-KEM sampler, and SHA-1 intrinsics with assembly

## Goal

`rind/src/low/{x86_64,aarch64}/sha1.rs`, `rind/src/low/x86_64/{sha3_keccak8_f1600,mlkem_sample_poly_ntt_8x,sha_tail}.rs`, and the `__m128i` store/tail glue in `rind/src/low/x86_64/sha256.rs` use no `core::arch` SIMD intrinsics: every multi-way Keccak, 8x ML-KEM sampler, and SHA-1 SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs (where secret-handling), and the `sha3_keccak8_f1600` / `mlkem_sample_poly_ntt_8x` hand-model entries in `proofs/Rind/X86_64/FunsExternal.lean` are deleted within `AGENTS.md`'s 20% threshold.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`aws-lc`, `s2n-bignum`, `mlkem-native`) within `AGENTS.md`'s speed budget (3% then, 20% since [kixel-ai/rind#2601](https://github.com/kixel-ai/rind/pull/2601)), write minimal new `global_asm!` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- **Multi-way Keccak & 8x ML-KEM sampler (`sha3_keccak8_f1600.rs`, `mlkem_sample_poly_ntt_8x.rs`):** adopt `mlkem-native` / `s2n-bignum` assembly where it meets that budget (or replace the AVX-512 intrinsic kernels with `global_asm!` routines), retiring the raw-pointer `set_row` / `shared` / `row` / `load` / `store` / `store_low` hand-models in `proofs/Rind/X86_64/FunsExternal.lean` and proving the assembly against `SymCrypt`'s FIPS 202 / FIPS 203 specs.
- **SHA-256 tail & SHA-1 (`x86_64/sha_tail.rs`, `x86_64/sha256.rs`, `{x86_64,aarch64}/sha1.rs`):** replace `sha_tail.rs` and `sha256.rs`'s `__m128i` tail/store intrinsics with plain byte-array Rust (or fold into the SHA-NI `global_asm!` finish block), and replace `low/{x86_64,aarch64}/sha1.rs` SHA-NI/AVX2/ARMv8-crypto intrinsics with `aws-lc`'s SHA-1 assembly (`sha1_block_data_order_hw`, `sha1_block_data_order_avx2`) so [sha1](/quest/m3/verified/sha1.md) proves assembly rather than modeling SHA-1 intrinsics in `Simd.lean`/`Neon.lean`.
- Verify emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), `admin/prove lean --changed`, `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-vartime`, and paired `swole` benchmarks across ML-KEM, ML-DSA, SHA-3, SHA-256, and SHA-1.

## Related

- [SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend](/quest/m3/verified/sha1.md) - proves the replaced SHA-1 assembly routines without needing `Simd.lean`/`Neon.lean`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `CallDesc` for remaining assembly bindings
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses

### Progress

- On x86_64, SHA-1 reuses SHA-256's proven padding helper, removing
  `sha_tail.rs`. SHA-256 returns its two SHA-NI outputs as a byte array.
  The HOL Light binding checks their order.
- AArch64 SHA-1 and x86_64 AVX2 SHA-1 now use aws-lc assembly.
- The x86_64 eight-way Keccak runs assembly: the rounds and the lane
  transposes. Plain Rust packs and pads the words. Each block reads and writes plain `u64` arrays and is
  proven over RindIsa with pointer-only leakage. `Keccak8Avx512`, the
  `set_row` and sampler `store` models, and the `Simd.lean` models only they
  used are gone. On azure-x64, the largest paired slowdown was 2.77% on
  AVX-512 (ML-KEM-512 encapsulation). ML-KEM-512 key generation on AVX-512 had
  a +2.53% median over five runs, which the maintainer accepted.
- `mlkem_sample_poly_ntt_8x` is deleted rather than rewritten. ML-KEM-1024
  squeezes its matrix over rind's eight-way Keccak-f assembly and rejects with
  s2n-bignum's `mlkem_rej_uniform_vartime`, which already ran on AVX-512 CPUs
  without VBMI2. The `load` and `store_low` models, the seven `Simd.lean`
  models only the sampler used, and the `Probes8x` hypothesis are gone.
  Paired ML-KEM-1024 key generation and encapsulation took 5–7% longer on
  fedora (Zen 5) and 8–11% on azure-x64 (Granite Rapids), within `AGENTS.md`'s
  20%; decapsulation reuses its matrix and did not move.

- x86_64 SHA-1 SHA-NI compression (`sha1_compress_blocks_shaext`) and
  register-padded finish (`sha1_compress_padded_shaext` / `finish_padded`)
  now run fixed-register `asm!` blocks following `sha256.rs` (AT&T syntax,
  `nostack`, no RIP-relative relocations inside `asm!`, passing the 16-byte
  aligned `BYTE_REVERSE` mask through `rcx`), removing all
  `core::arch::x86_64` SIMD intrinsics and `#[target_feature]` helpers from
  `rind/src/low/x86_64/sha1.rs`. Paired `swole bench` against `upstream/main`
  on Zen 5 measured −1.44% on 32B (23.62 ns → 23.27 ns), −0.04% on 64B
  (50.11 ns → 50.03 ns), and −0.08% to +0.00% across 1200B, 1350B, 8KB, and
  16KB. FIPS 180-4 SHA-1 assembly correctness proofs stay with cold-tier
  [sha1](/quest/m3/verified/sha1.md) rather than pulling `m3` proofs into
  `m1`.
