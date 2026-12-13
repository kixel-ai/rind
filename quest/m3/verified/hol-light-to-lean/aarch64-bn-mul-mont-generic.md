# [L] Prove AArch64 generic Montgomery multiplication in Lean

## Goal

Prove the generic path for widths that are not multiples of four. Preserve its Montgomery result, return and `8k + 72` byte stack frame. Prove constant time with the pointers, width and stack pointer public.

## Plan

Extract the ISA-independent word arithmetic the x86_64 proofs already use. Add the whole program once in `RindIsa/AArch64/BnMulMont.lean` and register it in `Proven.lean` for Linux and Apple byte checks. The Apple copy has its own `__TEXT,__text_bn_mont` section.
