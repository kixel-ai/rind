# [M] Prove x86_64 AVX2 SHA-256 in Lean on Kraken

## Goal

Port Rind's x86_64 AVX2 SHA-256 HOL Light proof (`proofs/hol-light/x86_64/sha256_block_data_order_avx2.ml`) to Lean grounded on `AeneasVerif/kraken`, bind its wrapper via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses, and retire `sha256_block_data_order_avx2.ml` and its generated HOL Light axiom from `admin/hol-axioms-x86_64.toml` and `proofs/allowed-axioms.jsonl`.

Non-goals: porting SHA-NI SHA-256 or AVX2 SHA-512 (owned by [sha256-shani](/quest/m1/foundations/x86-sha2-kraken/sha256-shani.md) and [sha512-avx2](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md)) or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

Decided 2026-12-31 (maintainer, `/quest-back`): ✅ wait for `AeneasVerif/kraken` to model the instructions this routine needs. The pinned `2d43729d7` lacks four instruction families the routine uses at 60 of its 1,224 instructions: `ANDN r32` (40), `VPSHUFD ymm, ymm, imm8` (8), `VPALIGNR ymm, ymm, ymm, imm8` (8), and `VINSERTI128 ymm, ymm, m128, imm8` (4). Kraken `main` has only `ANDN`, on Lean 4.37, so using it also means moving Rind's Lean toolchain and Aeneas pin.

- Check tables, relocations, and block counts for `sha256_block_data_order_avx2` against the release build, prove functional correctness against `Rind.Sha256` and branch/address leakage traces, and ground every instruction against `AeneasVerif/kraken` (adding any missing instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)).
- Bind via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses (never adding bespoke `*Binding.lean` files).
- Delete `proofs/hol-light/x86_64/sha256_block_data_order_avx2.ml`, its `admin/hol-axioms-x86_64.toml` entry, and its generated axiom (deleting `x86/proofs/utils/sha256_spec.ml` once no HOL Light proof loads it, and `#450` model extensions if no x86_64 SHA-2 HOL Light proof remains).
- Validate with `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Waiting

- AeneasVerif/kraken: `main` models `VPSHUFD`, `VPALIGNR`, and `VINSERTI128`. Check that `gh api repos/AeneasVerif/kraken/contents/Kraken/X64/Parser/Syntax.lean --jq .content | base64 -d | grep -oE '"(vpshufd|vpalignr|vinserti128)"' | sort -u` prints every name (none on 2026-12-31), then that the constructors take the operand forms above.

## Related

- [Prove x86_64 SHA-NI SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-shani.md) - parallel SHA-NI SHA-256 sibling
- [Prove x86_64 AVX2 SHA-512 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md) - parallel AVX2 SHA-512 sibling
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements
