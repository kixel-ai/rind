# x86_64 ISA audit boundary

Run `admin/prove lean Rind.X86_64.Kraken` in the prove shell. On Linux
x86_64, [the encoding check](X86_64.lean) walks the straight-line
instructions in the VG and AVX-IFMA program lists used by `vg-print` and the
RindIsa programs used by `vg-cosim`. Counts include repeated instructions
and callees. Branches, call sites and layout are outside this count.

[translate](../../Rind/X86_64/Kraken/Translate.lean) handles position-independent
instructions and [translateLoad](../../Rind/X86_64/Kraken/Symbol.lean) handles
aligned RIP-relative MOVDQA and VMOVDQA symbol loads. Each returns a Kraken
AST and a Lean witness for that AST. The check compares
each distinct encoding with GNU objdump and Kraken's AT&T parser. This is a
differential test of the encoder. The existing object and assembly checks
in `admin/prove vg`, `admin/prove lean` and `admin/apple-bytes` still apply.

## Functional refinement

[Matches](../../Rind/X86_64/Kraken/Memory.lean) relates registers, defined
flags and mapped bytes. Every permitted access must be mapped and must
fit before the address space wraps. Given a successful model step, every
Kraken outcome must match the result. Undefined flags can vary independently.
[Path](../../Rind/X86_64/Kraken/Path.lean) uses Kraken's instruction spans,
labels and step relation. [Stack](../../Rind/X86_64/Kraken/Stack.lean)
instantiates the model's unknowns with the public return address and with
zero masks for bytes the machine leaves alone on release. These choices,
frame bounds and mappings are premises to establish at each call.

Kraken applies VEX.256 and EVEX.512 operations to the whole register, and
VG applies them to each 128-bit lane. [Wide](../../Rind/X86_64/Kraken/Wide.lean)
splits Kraken's packed, byte-shuffle and ternary-logic results at lane
boundaries. With it, the unmasked register forms of VPADDD, VPSHUFB and
VPTERNLOGD on registers 0–15 have witnesses at every width, as do ordinary
VMOVDQU32 loads and stores. Kraken witnesses cover unmasked VMOVDQA64
register copies and VMOVDQU64 loads and stores on `ymm0`–`ymm31` (EVEX.256)
and `zmm0`–`zmm31` (EVEX.512). [Evex](../../Rind/X86_64/Kraken/Evex.lean)
joins VG's four 128-bit lanes in register order, with lane 0 in the low
bits. The 512-bit copy proof covers both VG's full register set (`E5Op`)
and its low sixteen registers (`ZOp`).

Legacy MOVUPS loads and stores use Kraken's `movups` instruction. Its
unaligned 128-bit memory effects and preservation of the upper register bits
agree with MOVDQU. The observer records the address of each access. This
does not cover XORPS or establish a witness for the whole CBC loop.

VMOVQ from a general-purpose register or an XMM register copies the low
64 bits and clears bits 64–511, even when the source and destination are
the same XMM register. VG's `EOp` writes a zero-extended YMM value and
Kraken writes an XMM value. `Related.setQ` proves both writes agree on
the full register. The encoder uses VEX when all vector operands are in
registers 0–15 and EVEX otherwise.

For unmasked EVEX.512 VINSERTI64X4, `quad_insert` proves that immediate
bit 0 selects the two 128-bit lanes replaced by the YMM source or the
32-byte memory read. The other half comes from the first ZMM source.
Both proofs cover all 32 registers, including aliased operands. The
observer records only the read address for the memory form and nothing
for the register form.

[Moves](../../Rind/X86_64/Kraken/Moves.lean) covers aligned legacy MOVDQA
and VEX.128/VEX.256 VMOVDQA loads and stores, plus VEX.128 VMOVD stores.
Both legacy load constructors
(`.movdqaLoad` and `.xload .movdqa`) preserve the upper lanes. VEX loads clear
them. Misaligned accesses fail in the source model, so the successful-step
proof excludes Kraken's alignment fault.

For RIP-relative `.sym` loads, the path and observer use the same memory
transfer proof as for base registers. Each binding must show that the end
of the instruction plus the sign-extended disp32 reaches the symbol plus
its addend. The encoder test uses the zero placeholder before relocation.
Table offsets determine absolute addresses only for a shared public base.

The corpus covers 800,294 of 969,457 instructions through 18,313 distinct
encodings, leaving 169,163 unproved. The covered count includes 165
loads conditional on the linked displacement. Including the operand matrix
and RIP-relative forms, objdump and Kraken's AT&T parser check 94,372 rows.
The matrix exercises base, displacement and indexed addressing for aligned
moves, MOVUPS loads and stores, VMOVD stores, and VMOVDQU64 at both widths, plus all 16 destinations
for each of the three RIP-relative symbol loads. For VINSERTI64X4 it checks
all 256 immediates, each destination aliasing either source, and base,
displacement and indexed memory operands. It checks every register pair for
both VG
forms of the 512-bit VMOVDQA64 copy and both VMOVQ register sources.

[Static](../../Rind/X86_64/Kraken/Static.lean) refines RindIsa's RIP-relative
`vmovdqa64` of a `ymm` from a static, for all 32 registers, to Kraken's
aligned `vmovdqa`, which is how Kraken's parser reads `vmovdqa64`. RindIsa
reads the static as a constant. Kraken reads memory and faults on a
misaligned address. The linked address, the static's 32 bytes in Kraken's
memory there and its alignment are premises. The encoding check covers the
32 encodings with a zero displacement. Path and the observer do not take
this form yet.

[Compare](../../Rind/X86_64/Kraken/Compare.lean) connects both inline
comparisons to their source contracts. The loop shares a header in the
emitted code. Its JE tests the complement of the source loop's continuation
bit after the first test. These functional proofs do not import the observer.

## Leakage and remaining assumptions

[Observer](Observer.lean) is unaudited. It reads the translated AST before
execution for conditional branches, prefetch addresses and POPCNT sources,
then follows Kraken's effects for memory accesses and undefined choices.
[Leakage](../../Rind/X86_64/Kraken/Leakage.lean) transports equal source
traces along bound paths with public code, entry and exit. The comparison
proofs also account for the branch inversion. Leakage claims stay at `?`.
A RET reveals its stack read address and the target it pops.
`ret_targets_observed` checks that two returns reading the same slot but
popping different targets are distinguished. Each bound path also has a
`Shape` that determines its machine trace, return targets included, from
the source trace. `Bound.call` returns to the call site's successor, and
`WellFormedLayout` makes instruction spans injective, so equal source
traces give equal targets without a premise in any binding.
A functional claim still needs the complete routine, specification, emitted
bytes and wrapper obligations grounded independently.

An instruction without a witness stays ungrounded. This includes unproved
scalar and SIMD forms and extensions such as opmasks, VPCOMPRESSW, IFMA,
VAES and vector carry-less multiply. The pinned Kraken and its `main` (as of
2026-12-17) have no opmask registers, no masked or mask-writing syntax
(AeneasVerif/kraken#323) and no VPBROADCASTQ, so `vpcmpq` into an
opmask, `vpblendmq` under one and `vpbroadcastq` from a general register
have no witness. The translator rejects these forms.
Their executable models remain in the VG and RindIsa source trees.
`admin/prove vg` exercises emitted forms on hardware or Intel SDE with
random inputs and [directed cases](../../verified-garbage/Cosim/X86_64.lean)
spanning integer boundaries, flag combinations, vector lane patterns and
zero, single-bit and full masks. These tests do not change any proof mark.
