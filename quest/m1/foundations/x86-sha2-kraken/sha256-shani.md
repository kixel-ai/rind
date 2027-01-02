# [M] Prove x86_64 SHA-NI SHA-256 in Lean on Kraken

## Goal

Port Rind's x86_64 SHA-NI SHA-256 HOL Light proofs (`sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml`, and `sha256_finish_shaext.ml`) to Lean grounded on `AeneasVerif/kraken`, bind the wrappers via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses, and retire those `.ml` files and their generated HOL Light axioms from `admin/hol-axioms-x86_64.toml` and `proofs/allowed-axioms.jsonl`.

Non-goals: porting AVX2 SHA-256 or AVX2 SHA-512 (owned by [sha256-avx2](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) and [sha512-avx2](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md)) or dropping empirical CT harnesses while `X86_OBSERVER` remains unaudited.

## Plan

- Port the block proof from draft [PR #2639](https://github.com/kixel-ai/rind/pull/2639), and supersede it. It proves only `sha256_compress_blocks_shaext`, and its head still binds the call over `RindIsa`, which the maintainer [declined](https://github.com/kixel-ai/rind/pull/2639#issuecomment-8034017543). [`7fb75a24f`](https://github.com/kixel-ai/rind/commit/7fb75a24fd9855fbe70a81bd123407fb3b2c5299), later than that head, moves the call to Kraken. Check tables, padding paths, relocations, and block counts against the release build.
- State both blocks over `MemoryBlock` in `Rind.X86_64.Kraken.Call`, which [PR #3259](https://github.com/kixel-ai/rind/pull/3259) added for buffers. It still keeps every vector register, and `allowed` admits no SIMD. The maintainer [accepted](https://github.com/kixel-ai/rind/pull/2639#issuecomment-8040645968) both for the compression block as at `7fb75a24f`. Extend `MemoryBlock` rather than add a second rule; `sha256_finish_shaext` also needs `punpckl` if its lanes stay in registers, and its version of the rule needs a new acceptance.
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

### Padded lanes through memory

The maintainer [picked](https://github.com/kixel-ai/rind/pull/3269#issuecomment-8270100922) memory for the padded lanes on the 7.7% that `sha256.rs` records. Measured on 2026-12-31, it misses the 20% that `AGENTS.md` allows on published rows. Each cell is `swole bench` paired with `main` at `a11da538e`:

| Row | Whole lanes in place, the rest through memory: Xeon 6973P-C | Same: Core Ultra 7 270K Plus | VEX `vmovq`: Xeon | VEX `vmovq`: Core Ultra |
|---|---|---|---|---|
| `sha256/rind/32B` | +48.5%, +48.1% | +3.5% | +0.2%, -0.1% | -0.1% |
| `hmac-sha256/rind/reused-key/32B` | +24.6%, +25.1% | -0.6% | +0.5%, +0.2% | 0.0% |
| `hmac-sha256/rind/32B` | +13.7%, +12.6% | +1.4% | -0.5%, +0.4% | -0.1% |
| `hkdf-sha256/extract-expand/rind` | +7.9%, +7.0% | +2.5% | +0.5%, -0.2% | 0.0% |
| `hkdf-sha256/expand/rind` | +5.5%, +6.1% | +1.3% | +0.2%, 0.0% | 0.0% |
| `sha256/rind/64B` | +0.7%, -0.1% | -1.5% | +0.3%, +0.3% | -0.5% |

Three other layouts through memory did no better on the Xeon's `sha256/rind/32B`:

- The whole padded block in a buffer, with one loop over the message and then the buffer: +56.1%.
- The same, with each lane ORed in: +53.5%.
- No finish block, only `sha256_compress_padded` over the compression block: +60.3%, and +77.9% on the Core Ultra's `hkdf-sha256/expand/rind`.

The likely cause is store forwarding. Rust stores a lane from general registers as two 8-byte words, and the Xeon cannot forward those to one 16-byte load, so a hash waits for the one before it to commit its stores. The pin has no legacy move from a general register to a vector one, so no layout avoids this.

The VEX form is `vmovq %r64, %xmm` in place of each of the 12 `movq`, with nothing else changed. The pin has it as `vmovIn`, and `Rind.X86_64.Kraken.Vex` already refines it. It needs AVX, which a few CPUs with the SHA extensions lack, such as Goldmont and Tremont.

## Waiting

- Maintainer: memory costs 48% on `sha256/rind/32B` and 25% on `hmac-sha256/rind/reused-key/32B` on the Xeon 6973P-C, past the 20% allowed. How should `sha256_finish_shaext` get off the missing `movq` instead?
  - Use VEX `vmovq` where the CPU has AVX, and `sha256_compress_padded` elsewhere (Recommended) - no measured cost, no toolchain bump, and the instruction already refines Kraken; only CPUs with the SHA extensions but no AVX get slower, and no published row measures one
  - Keep memory with an exception past 20% - runs the same code on every CPU, but slows the shortest hashes by about half on Intel servers
  - Wait for the Kraken pin to move - keeps the code and its speed, but needs [`68bff87f0`](https://github.com/AeneasVerif/kraken/commit/68bff87f0fcfdd74c477ebdba977df21add6408d) ([kraken#395](https://github.com/AeneasVerif/kraken/pull/395)), 98 commits past the pin and on Lean 4.37, so Lean, Aeneas, and Mathlib must move together
- Maintainer: may `proofs/allowed-axioms.jsonl` gain one calling rule, `sysv_x86_64_call.sha256shaext`, as the two HOL Light axioms leave it? Each kind of call that runs on Kraken states its rule as an axiom, and none of today's covers a block that changes vector registers.
  - Yes (Recommended) - two axioms about SHA-256 become one about how Rust enters an `asm!` block, stated as `sysv_x86_64_call.mixadd` is
  - No, fold the blocks into one shared rule first - adds no name, but changes the mixed additions' rule too, and needs its own quest

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove x86_64 AVX2 SHA-256 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha256-avx2.md) - parallel AVX2 SHA-256 sibling
- [Prove x86_64 AVX2 SHA-512 in Lean on Kraken](/quest/m1/foundations/x86-sha2-kraken/sha512-avx2.md) - parallel AVX2 SHA-512 sibling
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - shares Kraken instruction refinements
