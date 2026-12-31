# [M] Prove x86_64 SHA-NI SHA-256 in Lean on Kraken

## Goal

Port Rind's x86_64 SHA-NI SHA-256 HOL Light proofs (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, and `sha256_finish_shaext.ml`) to Lean grounded on `AeneasVerif/kraken`, bind the wrappers via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses, and retire those `.ml` files and their generated HOL Light axioms from `admin/hol-axioms-x86_64.toml` and `proofs/allowed-axioms.jsonl`.

Non-goals: porting AVX2 SHA-256 or AVX2 SHA-512 (owned by [sha256-avx2](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) and [sha512-avx2](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md)) or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

- Port the block proof from draft [PR #2639](https://github.com/kixel-ai/rind/pull/2639), and supersede it. It proves only `sha256_compress_blocks_shaext`, and its head still binds the call over `RindIsa`, which the maintainer [declined](https://github.com/kixel-ai/rind/pull/2639#issuecomment-8034017543). [`7fb75a24f`](https://github.com/kixel-ai/rind/commit/7fb75a24fd9855fbe70a81bd123407fb3b2c5299), later than that head, moves the call to Kraken. Check tables, padding paths, relocations, and block counts against the release build.
- State both blocks over one memory-taking `asm!` rule in `Rind.X86_64.Kraken.Call`. `main`'s `Block` takes registers alone and keeps every vector register, and `allowed` admits no SIMD. [PR #3259](https://github.com/kixel-ai/rind/pull/3259) adds a `MemoryBlock` for buffers, which still lacks vector clobbers and the SIMD forms. The maintainer [accepted](https://github.com/kixel-ai/rind/pull/2639#issuecomment-8040645968) both for the compression block as at `7fb75a24f`. Extend `MemoryBlock` rather than add a second rule; `sha256_finish_shaext` also needs `punpckl`, and its version of the rule needs a new acceptance.
- Reuse the shared round proof across `sha256_compress_blocks_shaext` and `sha256_finish_shaext`, and prove branch and address traces for both entry points.
- Ground every instruction against `AeneasVerif/kraken` (adding any needed instruction refinement alongside [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md)) and bind via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses.
- Delete `sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, `sha256_finish_shaext.ml`, their `admin/hol-axioms-x86_64.toml` entries, and their generated axioms (removing the x86-only `#450` model extensions in `thirdparty/s2n-bignum` if the AVX2 children have already retired).
- Validate with `admin/prove bytes`, `just prove lean --changed`, `admin/ledger check`, and `just ci`.

### Kraken coverage

Checked 2026-12-31 against the pin, `2d43729d7`: Kraken's parser reads 111 of the 119 distinct instructions in the two blocks and rejects 8, all one form.

| Block | Instructions | Missing form | Sites |
|---|---|---|---|
| `sha256_compress_blocks_shaext` | 172 | none | 0 |
| `sha256_finish_shaext` (`finish_padded`) | 211 | legacy SSE2 `movq %r64, %xmm` (`66 REX.W 0F 6E /r`) | 12 |

The 12 sites move `r8` (1), `r10` (4), and `r11` (7) into vector registers to build the padded lanes. The pin's `vmovIn` is the VEX form, which clears the bits above 127 and needs AVX, so it cannot stand in. The SHA instructions, `pshufb`, `palignr`, `pblendw`, `pshufd`, and `punpcklqdq` already refine Kraken in `Rind.X86_64.Ground`.

`sha256_finish_shaext`'s one `jns` is in Kraken but not in `RindIsa`'s `Cond`. Either add the condition with its refinement, or test the block count for -1 with `cmp` and `jne`, which are covered.

## Waiting

- Maintainer: how should `sha256_finish_shaext` get off the missing `movq`? Until it does, every x86_64 SHA-256 row keeps a HOL Light axiom, even once the compression block is ported.
  - Pass the padded lanes through memory (Recommended) - Rust writes them to a 16-byte-aligned buffer and the block loads them with `movdqu`, which the pin covers, so nothing waits on a toolchain. `sha256.rs` records 7.7% slower for a one-block hash through memory, inside the 20% that `AGENTS.md` allows a proven path; measure it again first.
  - Wait for the Kraken pin to move - keeps the code and its speed, but waits for Lean, Aeneas, and Mathlib to move together, and for a new approved commit in `PINNED_UPSTREAM`.
  - Port only the compression block now - retires one of the two axioms, but no row changes its mark.
- AeneasVerif/kraken: only if the pin is to move, the pin reaching [`68bff87f0`](https://github.com/AeneasVerif/kraken/commit/68bff87f0fcfdd74c477ebdba977df21add6408d) ([kraken#395](https://github.com/AeneasVerif/kraken/pull/395)), which adds the form as `movToAvx`. It is 98 commits past the pin and on Lean 4.37, while `proofs/lean-toolchain` is on 4.36; check that `proofs/lakefile.toml` pins an Aeneas and a Kraken on one Lean at or past that commit.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove x86_64 AVX2 SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) - parallel AVX2 SHA-256 sibling
- [Prove x86_64 AVX2 SHA-512 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md) - parallel AVX2 SHA-512 sibling
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements
