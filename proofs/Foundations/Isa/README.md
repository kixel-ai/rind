# x86_64 ISA audit boundary

Run `admin/prove lean Rind.X86_64.Kraken` in the prove shell. On Linux
x86_64, [the encoding check](X86_64.lean) walks the straight-line
instructions in the VG and AVX-IFMA program lists used by `vg-print` and the
RindIsa programs used by `vg-cosim`. Counts include repeated instructions
and callees. Branches, call sites and layout are outside this count.

For each supported instruction, [translate](../../Rind/X86_64/Kraken/Translate.lean)
returns a Kraken AST and a Lean witness for that AST. The check compares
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
VMOVDQU32 loads and stores. Memory sources and forms that can name
registers 16–31 do not.

[Symbol](../../Rind/X86_64/Kraken/Symbol.lean) requires the actual linked
disp32 to reach the symbol from the end of the instruction. Table offsets
determine absolute addresses only for a shared public base.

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
VAES and vector carry-less multiply. The translator rejects these forms.
Their executable models remain in the VG and RindIsa source trees.
`admin/prove vg` exercises emitted forms on hardware or Intel SDE with
random inputs and [directed cases](../../verified-garbage/Cosim/X86_64.lean)
spanning integer boundaries, flag combinations, vector lane patterns and
zero, single-bit and full masks. These tests do not change any proof mark.
