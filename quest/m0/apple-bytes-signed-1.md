# [S] The Apple byte check reads Mach-O's X86_64_RELOC_SIGNED_1 relocations

## Goal

`admin/prove bytes`, and with it `prove`'s `keys` job on main and on every dispatch, passes again. It currently stops with `admin/apple-bytes: no reading of an x86_64 X86_64_RELOC_SIGNED_1 relocation`. `admin/apple-bytes` reads Mach-O's `X86_64_RELOC_SIGNED_1`, `_2`, and `_4` relocations, which a RIP-relative operand followed by a 1-, 2-, or 4-byte immediate takes, and it checks each one's effective offset into its target, as it already does for `X86_64_RELOC_SIGNED`.

## Plan

- Found by [kixel-ai/rind#1265](https://github.com/kixel-ai/rind/pull/1265)'s `prove` dispatch. Main's `keys` passed at `f0968b98` and has failed since `a5610278` ([kixel-ai/rind#1192](https://github.com/kixel-ai/rind/pull/1192), BoringSSL's AVX-512 AES-GCM key setup, which changed `rind/src/low/x86_64/aes_gcm_vaes.rs`), for example in [run 46346955293](https://github.com/kixel-ai/rind/actions/runs/46346955293). Main's failing `keys` also skips the HOL Light jobs whose keys it would have looked up.
- `effective` in `admin/apple-bytes` knows only `X86_64_RELOC_SIGNED` and `X86_64_RELOC_BRANCH` for Mach-O. A `SIGNED_n` field holds the displacement less the `n` immediate bytes that follow it, which the CPU adds back, so the offset reached is the field plus `n`. Confirm that against `ld64`'s `x86_64` relocation handling, and against a reference that `objdump --reloc` shows, before writing it.
- In `admin/apple-bytes-test`, `test_an_x86_64_relocation_type_it_cannot_read_stops_the_check` uses `X86_64_RELOC_SIGNED_4` as its unreadable type: give it a type that stays unread, such as `X86_64_RELOC_GOT`, and add a `SIGNED_1` case beside `test_an_x86_64_displacement_is_zeroed_and_the_offset_it_reaches_compared` with an instruction that has an imm8 after its displacement.
