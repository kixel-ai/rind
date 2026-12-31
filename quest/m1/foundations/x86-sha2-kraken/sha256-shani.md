# [M] Prove x86_64 SHA-NI SHA-256 in Lean on Kraken

## Goal

Port Rind's x86_64 SHA-NI SHA-256 HOL Light proofs (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, and `sha256_finish_shaext.ml`) to Lean grounded on `AeneasVerif/kraken`, bind the wrappers via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses, and retire those `.ml` files and their generated HOL Light axioms from `admin/hol-axioms-x86_64.toml` and `proofs/allowed-axioms.jsonl`.

Non-goals: porting AVX2 SHA-256 or AVX2 SHA-512 (owned by [sha256-avx2](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) and [sha512-avx2](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md)) or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

- Coordinate with in-flight draft [PR #2639](https://github.com/kixel-ai/rind/pull/2639) (and stacked PRs [#2750](https://github.com/kixel-ai/rind/pull/2750) and [#2753](https://github.com/kixel-ai/rind/pull/2753)), checking tables, padding paths, relocations, and block counts against the release build.
- Reuse the shared round proof across `sha256_compress_blocks_shaext` and `sha256_finish_shaext`, and prove branch and address traces for both entry points.
- Ground every instruction against `AeneasVerif/kraken` (adding any needed instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) and bind via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses.
- Delete `sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, `sha256_finish_shaext.ml`, their `admin/hol-axioms-x86_64.toml` entries, and their generated axioms (removing the x86-only `#450` model extensions in `thirdparty/s2n-bignum` if the AVX2 children have already retired).
- Validate with `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove x86_64 AVX2 SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) - parallel AVX2 SHA-256 sibling
- [Prove x86_64 AVX2 SHA-512 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md) - parallel AVX2 SHA-512 sibling
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements
