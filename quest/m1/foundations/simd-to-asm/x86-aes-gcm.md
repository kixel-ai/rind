# [XL] Replace x86_64 Rust AES, AES-GCM, and GHASH intrinsics with assembly

## Goal

`rind/src/low/x86_64/{aes,aes_gcm,ghash}.rs` and the wrappers in `rind/src/low/x86_64/aes_gcm_{avx,vaes,vg}.rs` use no `core::arch` SIMD intrinsics: every SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs, Aeneas translates the Rust key/dispatch wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/X86_64/{AesGcmModel,GhashModel,VaesInitBinding,VgAesGcmModel}.lean` are retired from `admin/lean_foundations.py` (with zero remaining `Simd.lean` or `AesGcmModel` imports) within `AGENTS.md`'s 20% threshold.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

Decided 2026-12-22 (maintainer, [PR #2514](https://github.com/kixel-ai/rind/pull/2514#issuecomment-7960896265)): ✅ plain Rust is the final form of AES on x86_64 without SSSE3, with constant time checked by `admin/ctgrind` on the release build, as for the portable backend (rejected: assembly with a leakage proof for this tier as later work).

Decided 2026-12-23 (maintainer, [PR #2601](https://github.com/kixel-ai/rind/pull/2601)): ✅ the speed budget is `AGENTS.md`'s, under 20% on the rows [docs/benchmarks.md](/docs/benchmarks.md) publishes, since formal verification comes first (replaces the 3% above).

- Audit each x86_64 SIMD AES/GHASH tier against upstream assembly (`Vale` AVX/MOVBE, `aws-lc` AES-NI/VAES/vpaes/GHASH, in-tree VG routines): adopt audited upstream routines wherever they stay within the speed budget, and write minimal `global_asm!` routines (SysV + Win64 ABI via `admin/parse-asm` / `rind-asm`) for the remaining AES-NI key expansion, single-block/CTR/by-8/short GCM, AVX-512 by-16 GCM, and PCLMULQDQ GHASH gaps.
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean on the shared x86_64 ISA layer (binding cleanly into `Kraken` grounding as it lands), and wire `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
- Isolate the atomic cache in `LazyVgKey` so Aeneas translates the rest of `aes_gcm_vg.rs`.
- Delete `proofs/Rind/X86_64/{AesGcmModel,GhashModel,VaesInitBinding,VgAesGcmModel}.lean` and remove them from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on all x86_64 tiers to confirm that no row [docs/benchmarks.md](/docs/benchmarks.md) publishes regresses by 20% or more.

### Progress

AES round keys and GHASH tables use aligned byte or word arrays. Aeneas
translates the VAES key setup and accessors, and `VaesKey.lean` proves them
directly. The two assembly calls and the table views used by the remaining
loop models are isolated in the quote-checked, unaudited
`VaesInitBinding.lean`.

Without SSSE3, `rind/src/low/generic/aes_nohw.rs` runs AES, CTR and CBC as
plain integer Rust over lanes that LLVM vectorizes to SSE2, with Lean functional
proofs and no intrinsics or hand model of its AES. That tier's AES is done.

Slice 2 decision (`quest advise`): split. [PR #2514](https://github.com/kixel-ai/rind/pull/2514)
lands that tier, retiring `AesNohwModel.lean` and `AesNohwCbcModel.lean`. The
other kernels stay in this quest.

[PR #2620](https://github.com/kixel-ai/rind/pull/2620) lands the PCLMULQDQ
GHASH slice. `ghash::hash_blocks` hashes on every tier with AES-NI and
`ghash::key_powers` makes the key's powers, two assembly blocks bound via the
`SysV` `CallDesc`. Aeneas translates `Ghash` and its tables, and one contract,
`Hashes` (`GhashDispatch.lean`), covers all six tables. `by8` now encrypts and
hashes in two passes, so without AVX opening takes up to 13% longer up to 1 MB
and 17 to 21% longer at 4 MB, while sealing in one call takes at most 7%
longer. Of `ghash.rs`, only the 512-bit loop and `load_partial`'s store still
use intrinsics, modelled in `GhashModel.lean`. The blocks have no Kraken
grounding, since Kraken has no PCLMULQDQ.

Slice 4 is the AES-NI kernels in `aes.rs` and `aes_gcm.rs`: key expansion, the
single block, and the CTR in `short` and `by8`, which take the AES state in
intrinsics. It retires `AesGcmModel.lean`'s `shortCtr`, `by8_loop` and
`Counter`. Have `by8` take turns between the two blocks in groups, as
`composed` does, if messages past L2 matter. The AVX-512 kernels
(`_cipher_avx512`, `by16`, `_mul_tail`), which only short and mid-length
messages and `Sealer` reach, come after it. Bind the kernels via `SysV`
`CallDesc`
([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md))
with `#check_spec_boundary` entry and output satisfiability witnesses
([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md))
rather than adding more bespoke `*Binding.lean` files. Drop `Rind/Lanes.lean`'s
`lane16` and `ofLanes16`, which nothing uses since slice 3 deleted the last
16-bit intrinsic models, with the next change that rebuilds that module's
importers. `AesGcmModel.lean` also models `composed`, the loop that takes turns
between CTR and GHASH on the SSSE3 and bitsliced tiers. Isolate the atomic
cache in `LazyVgKey` (coordinating with
[discharge-tls13-assumptions/aead](/quest/m1/foundations/discharge-tls13-assumptions/aead.md))
to retire `VgAesGcmModel.lean`.

Post-Slice-4 cleanup (after [PR #2946](https://github.com/kixel-ai/rind/pull/2946), [#3038](https://github.com/kixel-ai/rind/issues/3038)):

- Drop `aes_ctr::apply_by8` and its unused 128-byte padded tail path: in
  `rind/src/low/x86_64/aes_gcm.rs`, have `by8` call `key.ctr8(nonce, ctr, chunks)`
  directly instead of `aes_ctr::apply_by8` (either via an inherent
  `pub(super) fn ctr8` on `HwKey`—updating `hw_ctr8_spec`'s generated function
  name and dropping both `rind_backend = "x86_64"` `cfg`s in
  `rind/src/low/generic/ctr.rs`—or via `impl Ctr8 for HwKey` while dropping the
  x86_64 `cfg` only from `generic::ctr::by8`); delete `apply_by8`, its
  `apply_by8_spec` tail proof in `proofs/Rind/X86_64/AesCtrBridge.lean`, and the
  superseded `by8_tails` test, switch `proofs/Rind/X86_64/AesGcmBy8.lean` from
  `apply_by8_spec` to `hw_ctr8_spec`, and update the `apply_by8` mention in
  `benchmarks/x86-aes-gcm-short.md`. Confirm paired x86_64 benchmarks stay
  within `AGENTS.md`'s 20% budget on the rows `docs/benchmarks.md` publishes
  against the commit before the cleanup, using `benchmarks/x86-aes-gcm-short.md`
  as a short-input diagnostic.
- Switch `VaesKernel.tail` (`proofs/Rind/X86_64/AesGcmModel.lean`) and
  `VgKey.make` (`proofs/Rind/X86_64/Aes/FunsExternal.lean`) to the translated
  `encrypt_block` proven by `hw_encrypt_block`, updating downstream proofs
  (`proofs/Rind/X86_64/VaesCipher.lean`, `proofs/Rind/X86_64/VgAesGcm.lean`,
  `proofs/Rind/X86_64/VgAesGcmModel.lean`) and untangling
  `proofs/Rind/X86_64/AesGcmAvx512.lean` (`foldlM_aesenc` and
  `aesEncrypt_rounds`, which still detour through `encrypt_eq` /
  `aes_gcm.encrypt` / `_mm_aesenc_si128` / `_mm_aesenclast_si128`), then delete
  `encrypt_eq` (`proofs/Rind/X86_64/AesGcmBy8.lean`), `aesenc_eq` and
  `aesenclast_eq` (`proofs/Rind/X86_64/AesKey.lean`),
  `low.x86_64.aes_gcm.encrypt` (`AesGcmModel.lean`), `_mm_aesenc_si128` and
  `_mm_aesenclast_si128` (`proofs/Rind/X86_64/Simd.lean`), and their two test
  cases in `admin/simd-vectors.rs`.

## Closes

- [#3038](https://github.com/kixel-ai/rind/issues/3038)

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Prove x86_64 AES-CBC and CTR in Lean](/quest/m2/verified/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces `VaesInitBinding.lean` and supplies `SysV` `CallDesc` for remaining slices
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - coordinates `LazyVgKey` isolation
