# [M] Prove x86_64 AVX2 SHA-512 in Lean on Kraken

## Goal

Port Rind's x86_64 AVX2 SHA-512 HOL Light proof (`proofs/hol-light/x86_64/sha512_block_data_order_avx2.ml`) to Lean grounded on `AeneasVerif/kraken`, bind its wrapper via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses, and retire `sha512_block_data_order_avx2.ml` and its generated HOL Light axiom from `admin/hol-axioms-x86_64.toml` and `proofs/allowed-axioms.jsonl`.

Non-goals: porting SHA-NI SHA-256 or AVX2 SHA-256 (owned by [sha256-shani](/quest/m1/foundations/x86-sha2-kraken/sha256-shani.md) and [sha256-avx2](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md)) or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

- Check tables, relocations, and block counts for `sha512_block_data_order_avx2` against the release build, prove functional correctness against `Rind.Sha512` and branch/address leakage traces, and ground every instruction against `AeneasVerif/kraken` (adding any missing instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)).
- Bind via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses (never adding bespoke `*Binding.lean` files).
- Delete `proofs/hol-light/x86_64/sha512_block_data_order_avx2.ml`, its `admin/hol-axioms-x86_64.toml` entry, and its generated axiom (deleting `x86/proofs/utils/sha512_spec.ml` only once Armv7 HOL Light proofs no longer load it, and `#450` model extensions if no x86_64 SHA-2 HOL Light proof remains).
- Validate with `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove x86_64 SHA-NI SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-shani.md) - parallel SHA-NI SHA-256 sibling
- [Prove x86_64 AVX2 SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) - parallel AVX2 SHA-256 sibling
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements
