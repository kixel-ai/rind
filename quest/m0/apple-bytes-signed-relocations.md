# [S] Apple byte checks read Mach-O's signed relocations, so prove's keys job passes again

## Goal

`admin/apple-bytes check` reads every relocation the Apple build of a proven x86_64 routine carries, the `X86_64_RELOC_SIGNED_1`, `_2`, and `_4` forms included, and `prove`'s `keys` job (`admin/prove bytes`) passes on main again.

## Plan

- Since [kixel-ai/rind#1192](https://github.com/kixel-ai/rind/pull/1192) listed `gcm_init_vpclmulqdq_avx512` in `RindIsa/Proven.lean`, every `prove` run on main fails `keys` with `admin/apple-bytes: no reading of an x86_64 X86_64_RELOC_SIGNED_1 relocation`, first in [run 46346955293](https://github.com/kixel-ai/rind/actions/runs/46346955293) at `a5610278`. That routine reads a static RIP-relatively in an instruction that ends with an immediate byte, which Mach-O records as `X86_64_RELOC_SIGNED_1` where ELF records `R_X86_64_PC32` with the byte in its addend (found in `x86_64-apple-darwin`'s release build at 16 codegen units; `rsaz_amm52x40_x2_ifma256` has more, but nothing proven reads them).
- `effective` reads only `X86_64_RELOC_SIGNED` and `X86_64_RELOC_BRANCH` on Apple and stops at any other type, which `admin/apple-bytes-test` pins with an `X86_64_RELOC_SIGNED_4` case. Read the `_N` forms' offset into the target, where the CPU's `rip` is N bytes past the field's end, check it against the static each such operand reaches in a built object, and give the test one case per form.
- llvm-objdump writes such a record's target as `sym-1`, a decimal offset that `relocations`' `[+-]0x` pattern does not take off the name. A local probe that took it off and read the `_N` forms as plain `X86_64_RELOC_SIGNED` got through the x86_64 builds and judged `gcm_init_vpclmulqdq_avx512` "padding only" different; that reading may be the difference, so settle the reading before judging the routine.
- Until then `keys` hides `admin/prove bytes`' own result and the Apple comparison of every routine.
