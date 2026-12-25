# [L] Prove x86_64 SHA-2 in Lean on Kraken

## Goal

Port Rind's x86_64 SHA-2 HOL Light proofs (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, `sha256_finish_shaext.ml`, `sha256_block_data_order_avx2.ml`, and `sha512_block_data_order_avx2.ml`) to Lean grounded on `AeneasVerif/kraken`, retiring their Rind-authored HOL Light axioms (which rest on unaudited fork x86 HOL model extensions and currently hold hot-tier TLS 1.3 x86_64 SHA-256, SHA-384, SHA-512, HMAC, HKDF, Ed25519, and RSA rows at `?`).

Non-goals: porting x86_64 AES-CBC/CTR HOL Light proofs (remains in [x86-aes](/quest/m3/verified/hol-light-to-lean/x86-aes.md)), or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

Promoted from `m3/verified/hol-light-to-lean/x86-sha2.md` to `m1/foundations/` on 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ prioritize hot-tier x86_64 SHA-2 HOL→Kraken ports in `m1` rather than parking them in `m3`, since they directly block TLS 1.3 x86_64 hashes/MACs/signatures from earning `✓` (rejected: leaving x86_64 SHA-2 HOL ports in `m3`).

- In-flight [PR #2639](https://github.com/kixel-ai/rind/pull/2639) ports the SHA-NI SHA-256 compression (`sha256_compress_blocks_shaext`) onto Kraken; this quest finishes that path (`sha256_finish_shaext`) plus `sha256_block_data_order_avx2.ml` and `sha512_block_data_order_avx2.ml` (coordinating with [PR #2682](https://github.com/kixel-ai/rind/pull/2682), [#2750](https://github.com/kixel-ai/rind/pull/2750), and [#2753](https://github.com/kixel-ai/rind/pull/2753)).
- Check the tables, padding paths, relocations, and block counts against the release build. Reuse the shared round proof in the compression and finish routes, and prove branch and address traces for each entry point.
- Ground every instruction against `AeneasVerif/kraken` (adding any missing instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) rather than blocking on the whole corpus), bind wrappers via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses, and route through the collapsed Kraken ABI rule ([retire-ct-compare-and-collapse-abi](/quest/m1/foundations/retire-ct-compare-and-collapse-abi.md)).
- Delete each retired `.ml` file, its `admin/hol-axioms-x86_64.toml` entry, its generated axiom, and (once no x86_64 HOL Light proof needs them) the x86-only `#450` model extensions in `thirdparty/s2n-bignum`. Do not delete `x86/proofs/utils/sha256_spec.ml` or `sha512_spec.ml` while Armv7 HOL Light proofs (`proofs/hol-light/armv7/sha256_armv4.ml:47`, `sha512_armv4.ml:38`) still load them—gate their deletion on all HOL Light consumers, or split and update Armv7's specs first.
- Validate with `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements in parallel
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `SysV` `CallDesc`
- [Retire ct_compare_bytes axioms and collapse per-family ABI axioms to one per audited ISA](/quest/m1/foundations/retire-ct-compare-and-collapse-abi.md) - collapses audited Kraken calls into one ABI axiom
- [rind's x86_64 and aarch64 HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean/README.md) - retains remaining non-TLS x86_64 AES HOL Light ports
