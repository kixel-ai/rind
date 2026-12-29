# Prove x86_64 SHA-2 in Lean on Kraken

## Goal

Port Rind's x86_64 SHA-2 HOL Light proofs (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, `sha256_finish_shaext.ml`, `sha256_block_data_order_avx2.ml`, and `sha512_block_data_order_avx2.ml`) to Lean grounded on `AeneasVerif/kraken`, retiring their Rind-authored HOL Light axioms (which rest on unaudited fork x86 HOL model extensions and currently hold hot-tier TLS 1.3 x86_64 SHA-256, SHA-384, SHA-512, HMAC, HKDF, Ed25519, and RSA rows at `?`).

Non-goals: porting x86_64 AES-CBC/CTR HOL Light proofs (remains in [x86-aes](/quest/m2/verified/x86-aes.md)), or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

Promoted from `m3/verified/hol-light-to-lean/x86-sha2.md` to `m1/foundations/` on 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ prioritize hot-tier x86_64 SHA-2 HOL→Kraken ports in `m1` rather than parking them in `m3`, since they directly block TLS 1.3 x86_64 hashes/MACs/signatures from earning `✓` (rejected: leaving x86_64 SHA-2 HOL ports in `m3`).

Split on 2026-12-28 (`/quest-plan` parallel-unblocking audit) into three independently landable parallel `[M]` quests so AVX2 SHA-256 and AVX2 SHA-512 proceed concurrently alongside in-flight SHA-NI [PR #2639](https://github.com/kixel-ai/rind/pull/2639):

- [sha256-shani](/quest/m1/foundations/x86-sha2-kraken/sha256-shani.md) — SHA-NI SHA-256 (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, `sha256_finish_shaext.ml`, coordinating with PR `#2639`)
- [sha256-avx2](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) — AVX2 SHA-256 (`sha256_block_data_order_avx2.ml`)
- [sha512-avx2](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md) — AVX2 SHA-512 (`sha512_block_data_order_avx2.ml`)

Shared rules across all three children:
- Ground every instruction against `AeneasVerif/kraken` (adding any missing instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) rather than blocking on the whole corpus), bind wrappers via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses, and prove branch and address traces for each entry point.
- Whichever child lands last deletes the x86-only `#450` model extensions in `thirdparty/s2n-bignum` once no x86_64 SHA-2 HOL Light proof remains. Keep `x86/proofs/utils/sha{256,512}_spec.ml` while Armv7 HOL Light proofs still load them (until [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) lands).

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements in parallel
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `SysV` `CallDesc`
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses audited Kraken calls into one ABI axiom
