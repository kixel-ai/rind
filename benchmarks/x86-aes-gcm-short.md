# Short AES-GCM on x86_64

The comparison is elapsed time per call to the public in-place API, including
dispatch and tag handling. A ratio below one is faster. It excludes record
framing and transport. Swole restores ciphertext before each open outside
the timed interval, so every timed open must authenticate. Its per-call
clock overhead is common to all open rows and dilutes their ratios.

## Choosing a kernel

The first SSE prototype packed up to 19 blocks, including the length block,
and hashed them together in groups of eight. It ran four counters through
64 bytes, eight through 128, then another eight as needed. For comparison
only, one binary sent VAES AVX2 opens there too. On AES-128 and AES-256
opens at 129 through 255 bytes its median time relative to Vale was 1.00
on Zen 3, 1.05 on Arrow Lake P-cores and 1.06 on E-cores. At 128 bytes
and a 13-byte AAD, AES-128 alone took 1.05 and 1.07 on the two Intel
cores. Keep Vale and its key table. No host here measured real pre-VAES
silicon.

The same prototype's seals had losses even below 128 bytes, especially
with block-aligned AAD on E-cores. Use a single reduction and a four-counter
limit. A cycles profile of a 64-byte AES-128 seal with a 13-byte AAD on
Arrow Lake core 4 sampled the baseline's separate length multiply and
reduction and the stores around that call. In the smaller kernel the
remaining hot loop multiplies each block by its power of H. Parallel
AES and one reduction still leave all six GHASH products and the API
overhead. Disassembly shows five independent XMM AESENCs per round.

## Results

The cutoff requires at least 5% less time at 32 and 64 bytes with a 13-byte
QUIC header and no slower row routed to the kernel. These are medians
and ranges across key sizes and those two lengths, relative to the old SSE
path. On VAES AVX2 only AES-192 opens reach it. The last column is median
key setup including drop in ns, AES-128 then AES-256. Key setup is unchanged.

| CPU (pinned logical CPU) | Seal | Open | Seal / aws-lc-rs | Open / aws-lc-rs | Key ns |
| --- | --- | --- | --- | --- | --- |
| 9950X (4) | 0.67 (0.59–0.72) | 0.73 (0.65–0.77) | 0.37 | 0.53 | 75.0 / 69.6 |
| 5900XT (4) | 0.67 (0.62–0.69) | 0.67 (0.67–0.67) | 0.39 | 0.45 | 100.6 / 98.4 |
| 270K Plus P (4) | 0.69 (0.67–0.70) | 0.72 (0.71–0.73) | 0.35 | 0.53 | 53.0 / 48.4 |
| 270K Plus E (14) | 0.65 (0.61–0.71) | 0.77 (0.76–0.78) | 0.29 | 0.46 | 64.3 / 66.2 |

Over all measured lengths through 64 bytes and all six AAD sizes, the
slowest ratio was 0.87 sealing and 0.90 opening on native tiers, 0.91
and 0.94 forcing Clmul, 0.89 and 0.92 forcing Avx (rounded up). No
benchmark failed. These ratios cover the complete AEAD call. A transport
spending a fraction f of its time on these calls saves at most f times
the fractional reduction, with the rest of its work unchanged.

Outside the cutoff, the existing code still pays for dispatch. Native
control rows above 64 bytes took 1.02–1.04 times baseline sealing and
0.99–1.00 opening in medians by core and size band. Sharing the parallel
AES rounds with the by-8 tail and generating eight counters for any
nonempty remainder made that worse. On the P-core some 129–255 byte
seals took 1.24 times baseline. Keep the serial tail. On Zen 5, AES-256
opens with empty AAD at 192, 224 and 240 bytes already took 1.10, 1.15
and 1.16 times aws-lc-rs in the baseline. Those sizes warrant a separate
test of the existing AVX-512 masked tail.

### Proven AES-NI kernels

The serial-tail recommendation above comes from the earlier prototype.
The [proven AES-NI path](https://github.com/kixel-ai/rind/pull/2946)
replaced both the intrinsic tail and the intrinsic short path with one Lean
program at widths of three, five and eight counters. Complete 128-byte
chunks go through `HwKey::ctr8`. `aes_ctr::xor_tail` covers a final
1–127 bytes in one pass, of three or five blocks up to 80 bytes and of eight
above. The short path runs the tag mask and up to four counters in one such
pass.

The first version ran five blocks for every short seal and took up to 1.48
times the intrinsic path's time at 32 bytes. Hardware counters on the E-core
showed no extra branch mispredicts. Back-end-bound slots rose from 110 to 297
per call and cycles from 89 to 130. These changes recover it:

- Mask and up to two message blocks use the three-block kernel.
- `ghash::one_store` writes the length block with one 16-byte store. Two
  8-byte stores cannot forward to the 16-byte load that GHASH makes, so
  the load waited for both to reach the cache.
- AES starts before the GHASH input is cleared and packed.
- The eight-block and single-block kernels were inlined. Out of line, as
  `asm!` blocks, the first took 1.24–1.30 times main's time for 128 B seals on
  the E-core and the second 1.25 times for a QUIC header mask on Zen 5. Both
  have since become [naked functions](#naked-aes-ni-kernels).
- The tail XORs its keystream where the bytes lie. Copying them to whole
  blocks and back stalled the 16-byte loads that followed, and a 65-byte
  seal took up to 1.63 times main's time.

These results compare 5982c44bb with main at e963500cc over all 133
published rows whose time AES-NI code can reach: AES-GCM at every QUIC and
TLS size and key size with its key setup, the sealer, AES-CTR, AES-CBC, QUIC
header protection, key wrap, HPKE and rustls. Build both with the CPU-disable
flag below. CLMUL denies AVX-512F, VAES and AVX on the same silicon, so it
exercises dispatch and is not a published result.

Each row is the median over five fresh process pairs of head/base, each the
ratio of 10th percentiles of 40 µs samples interleaved for a quarter of a
second, on the least busy core. Cells are ranges over the rows, seals and
opens and all three key sizes.

| Rows | Xeon 6973P-C | 270K Plus P | 270K Plus E | 5900XT | 9950X |
| --- | --- | --- | --- | --- | --- |
| Seal 32 B | 1.01–1.08 | 1.08–1.13 | 1.08–1.09 | 1.05–1.10 | 1.00–1.06 |
| Open 32 B | 1.02–1.05 | 1.00–1.03 | 1.00–1.08 | 0.99–1.09 | 1.05–1.07 |
| Seal QUIC 64 B | 1.06–1.16 | 1.12–1.13 | 1.11–1.12 | 1.07–1.09 | 1.09–1.14 |
| Open QUIC 64 B | 1.06–1.08 | 1.00–1.06 | 1.00–1.11 | 0.99–1.08 | 1.07–1.09 |
| QUIC 128 B | 0.99–1.11 | 1.00–1.10 | 0.99–1.09 | 0.99–1.07 | 0.93–1.06 |
| QUIC 256 and 512 B | 0.95–1.02 | 0.95–1.03 | 0.95–1.07 | 0.89–1.04 | 0.85–1.03 |
| 1200 and 1350 B | 0.97–1.06 | 0.97–1.02 | 0.99–1.03 | 0.99–1.01 | 0.93–1.04 |
| 16 KB | 1.00 | 1.00 | 1.00 | 0.99–1.00 | 0.98–1.00 |
| Key setup | 1.01–1.09 | 1.03–1.06 | 0.99–1.03 | 1.00 | 0.99–1.03 |
| rustls | 0.95–1.04 | 1.00–1.04 | 1.00–1.03 | 1.00–1.05 | 1.00–1.05 |
| QUIC header mask | 1.03–1.05 | 1.02–1.05 | 1.03–1.12 | 1.05–1.10 | 1.05 |
| AES-CTR and CBC | 0.99–1.05 | 0.98–1.11 | 0.93–1.00 | 0.91–1.03 | 0.96–1.10 |
| Slowest of all 133 | 1.16 | 1.13 | 1.12 | 1.11 | 1.14 |

AES-192's 128 B seal on the E-core took 1.16 in that run and 1.09 over 18
process pairs on six cores, which the table holds. With CLMUL forced the
slowest row took 1.18 on the Xeon, AES-192 at 16 KB, 1.14 on P and 1.13 on E.
The 32 B and QUIC 64 B seals take 0.32–0.43 times aws-lc-rs's time on the five
cores. The Xeon was shared with other builds.

Of the lengths this sweep adds, 65, 80, 96, 112, 127, 129, 160, 192 and
255 bytes under a 13-byte AAD, the benchmarks publish only 65, as the TLS
record of 64. Cells are median (range) of head/base over the three key sizes.

| Core and tier | Seal 65 | Seal 65–127 | Seal 129–255 | Open 65–127 | Open 129–255 |
| --- | --- | --- | --- | --- | --- |
| Xeon native | 1.04–1.09 | 1.05 (0.96–1.09) | 1.13 (1.00–1.20) | 0.99 (0.96–1.02) | 1.03 (1.00–1.06) |
| Xeon CLMUL | 1.02–1.09 | 1.06 (0.94–1.11) | 1.14 (1.01–1.21) | 0.98 (0.92–1.01) | 1.05 (0.97–1.08) |
| P native | 1.01–1.07 | 1.06 (0.95–1.15) | 1.13 (1.03–1.21) | 1.00 (1.00–1.11) | 1.00 (1.00–1.10) |
| P CLMUL | 1.03–1.07 | 1.06 (0.93–1.11) | 1.13 (1.02–1.21) | 1.00 (0.98–1.10) | 1.05 (1.00–1.07) |
| E native | 1.03–1.07 | 1.05 (0.94–1.12) | 1.11 (1.02–1.17) | 1.00 (0.93–1.02) | 1.00 (0.99–1.06) |
| E CLMUL | 1.02–1.08 | 1.08 (0.98–1.16) | 1.10 (1.02–1.17) | 0.92 (0.85–1.00) | 1.02 (0.86–1.10) |
| 5900XT native | 1.00–1.08 | 0.98 (0.87–1.08) | 1.07 (0.92–1.11) | 1.00 (0.91–1.00) | 1.00 (0.93–1.04) |
| 9950X native | 1.01–1.06 | 1.03 (0.96–1.06) | 1.09 (0.98–1.11) | 0.98 (0.93–1.02) | 1.01 (0.94–1.04) |

Each row takes five process pairs, and the E-core CLMUL seals at 65, 129 and
160 bytes 18.
Seals of 129 bytes, one past a whole chunk, are the slowest, at up to 1.21 on
P-cores and the Xeon. The base's intrinsic tail is an unproven fast path, and
the verification-first rule drops those for lengths the benchmarks do not
publish. Seals of 65 bytes take 0.54–0.73 times aws-lc-rs's time and of 129
bytes 0.56–0.97. The AES-CTR tail tests cover every length through 256 bytes
and counter wraparound.

### Naked AES-NI kernels

[rind#3263](https://github.com/kixel-ai/rind/pull/3263) moved `xor_ctr8` and
the three single-block encryptions from inlined `asm!` to naked `sysv64`
functions, so the release build holds one copy of each for the proof to name.
Key wrap calls a second entry of each encryption that takes the block in two
general registers.
Decryption stays inline: passing its block by pointer took 1.26 times as long
to unwrap a key. The change also deletes the unused intrinsic by-8 path.

The table compares it with 48138812f over the published rows AES-NI code can
reach. Each cell is the range over rows of the head/base ratio. The Xeon was
shared with other builds.

| Rows | Xeon 6973P-C | 270K Plus P | 270K Plus E |
| --- | --- | --- | --- |
| AES-GCM, every size | 0.95–1.05 | 0.98–1.05 | 0.96–1.07 |
| QUIC header mask, AES-128 | 1.10 (1.01–1.23) | 1.11–1.12 | 1.05–1.08 |
| QUIC header mask, AES-256 | 1.17 (0.93–1.31) | 1.01–1.03 | 1.00–1.01 |
| AES key wrap | 0.99–1.02 | 1.00–1.01 | 0.99–1.01 |
| AES key unwrap | 0.99–1.02 | 0.98–1.00 | 1.00–1.04 |
| AES-CTR | 0.98–1.01 | 0.99–1.01 | 0.99–1.01 |
| AES-CBC | 0.89–1.05 | 0.98–1.05 | 0.98–1.05 |
| Sealer | 0.98–1.02 | 0.99–1.01 | 0.99–1.01 |
| HPKE | 0.98–0.99 | 0.99 | 0.99 |
| rustls | 0.92–1.04 | 0.98–1.00 | 0.98–1.00 |

GitHub's hosted runners gave the rows most exposed to the change on Zen. Mask
cells are the median and range of 49 or more runs over at least seven machines:

| Rows | Zen 3 EPYC 7763 | Zen 5 EPYC 9V45 |
| --- | --- | --- |
| AES-GCM, AES-128 and AES-256 | 0.99–1.01 | 0.98–1.01 |
| QUIC header mask, AES-128 | 1.09 (1.07–1.11) | 1.18 (1.06–1.39) |
| QUIC header mask, AES-256 | 1.07 (1.06–1.08) | 1.09 (0.98–1.27) |
| AES key wrap | 1.00 (0.99–1.01) | 1.00 (0.99–1.01) |

A header mask takes 1.5 ns on a P-core and about 5 ns on the Xeon, so code
layout moves it as much as the change does. The Xeon cells are the median and
range of 25 runs. A control that put the base's AES code back into the changed
crate took 1.10 and 1.15 times base there, and a repeatable 1.23 and 0.95 on
P-cores. On Zen 5 it took 1.03–1.07 and 1.07, so most of the AES-128 mask's
cost there is the call itself, about 0.5 ns. The same control took 0.99–1.01
on key wrap.

These layouts were rejected:

- The mask's Rust wrapper out of line, so that each mask made two nested
  calls, took 1.22–1.60 times base for AES-128 on the Xeon.
- `#[inline(never)]` functions holding `asm!` took the same time as naked ones
  on all three cores.
- Key wrap builds each block from two 8-byte halves. Passed by pointer, the
  kernel's 16-byte load could not forward from two stores, and wrapping took
  1.24–1.39 times base on the Xeon. Writing the block with one store took
  1.08–1.15 on the Intel cores and up to 1.21 on Zen 3.
- Loading the block as two halves in the kernel instead took key wrap to
  0.99–1.04 on the 270K Plus, 1.04–1.10 on the Xeon and 1.09–1.19 on Zen 3,
  but took the Xeon's header masks to 1.21 and 1.30.
- Passing every block as two words took 1.24 times base for a header mask on
  P-cores, so only key wrap does. Neither aligning the kernels nor AESENC with
  a memory operand helped.

### The header mask in a register

A header mask needs five bytes of the block. Its AES-128 and AES-256 kernels now
take the sample by pointer as before, but return the block's first eight bytes
in RAX instead of writing all 16 to the stack for Rust to load again. Nothing
else calls them. The cells are ranges over five `swole bench` runs on a Zen 5
laptop, each the ratio of new to old time of the public call. aws-lc-rs took
4.5 ns and 6.2 ns there.

| Compared with | AES-128 | AES-256 |
| --- | --- | --- |
| Before the change, 2.8 ns and 2.8 ns | 0.85–0.86 | 0.91–0.93 |
| Before rind#3263 | 1.09 | 0.90–0.92 |
| Before rind#2946 | 0.80–0.81 | 0.80–0.82 |

On that laptop rind#2946 had made the AES-128 mask faster, and rind#3263 took
back most of that. What is left of rind#3263's cost is one cycle of twelve.
On a Ryzen 5 7535HS (Zen 3+) the
change takes 0.79 to 0.81 of the time with AES-128 and 0.74 to 0.80 with AES-256.

On a Core Ultra 7 270K Plus (Arrow Lake), shared with other work, the cells are
the median and range of five runs on a P-core and three on an E-core, against
the code just before the change:

| Mask | P-core | E-core |
| --- | --- | --- |
| AES-128 | 0.863 (0.852–0.869), 1.69 to 1.46 ns | 0.499 (0.494–0.501), 4.72 to 2.35 ns |
| AES-256 | 0.920 (0.916–0.926), 2.14 to 1.97 ns | 0.629 (0.627–0.630), 4.76 to 2.99 ns |

The mask with ChaCha20, whose code did not change, took 1.000 on both. aws-lc-rs
took 3.82 ns and 5.96 ns on the P-core. The Xeon 6973P-C was not timed, nor was
the code before rind#2946 on Arrow Lake.

## VAES from 65 through 255 bytes

The table gives the median and range of elapsed time relative to the
original dispatch across the sweep below. Each ratio divides the two
medians of nine alternating trials. The last column compares the same
candidate to aws-lc-rs, seal then open. On Arrow Lake the open columns
isolate AES-128 and AES-256, where the baseline is Vale. AES-192 opens
use by-8 there. No benchmark process failed.

| CPU | Candidate | Seal | Open | vs aws-lc-rs |
| --- | --- | --- | --- | --- |
| 270K Plus P | update | 0.94 (0.55–1.38) | 1.12 (0.78–1.42) | 0.56 / 0.74 |
| 270K Plus P | fused | 1.11 (0.69–1.80) | 1.30 (1.10–1.85) | 0.65 / 0.86 |
| 270K Plus E | update | 1.13 (0.82–1.47) | 1.25 (1.12–1.42) | 0.65 / 0.74 |
| 270K Plus E | fused | 1.26 (1.10–1.62) | 1.41 (1.19–1.57) | 0.76 / 0.82 |
| 9950X | update | 0.79 (0.64–1.07) | 0.82 (0.64–1.07) | 0.68 / 0.78 |
| 9950X | fused | 0.95 (0.69–1.35) | 0.95 (0.76–1.21) | 0.87 / 0.91 |
| 6973P-C | update | 0.73 (0.52–1.00) | 0.80 (0.64–1.04) | 0.63 / 0.80 |
| 6973P-C | fused | 1.09 (0.80–1.50) | 1.02 (0.86–1.34) | 0.93 / 1.00 |

The update candidate sent these lengths to the existing VAES kernels,
including the AVX2 partial-block handling. On Arrow Lake P-cores the
median seal ratio was 0.78 (0.55–1.00) for whole blocks but 1.00 (0.85–1.38)
for partial ones. On E-cores the corresponding ratios were 0.98
(0.82–1.15) and 1.17 (0.90–1.47). The two core types share dispatch,
so even a whole-block-only switch would regress some E-core seals.
Keep Vale and its powers for AES-128 and AES-256 opens. Neither replacement
beat it across the range on both Arrow Lake core types.

The fused prototype encrypted the mask alongside eight YMM pairs of
counters. It packed padded AAD, ciphertext and lengths, reducing each
group of up to eight blocks with YMM VPCLMULQDQ or up to sixteen with
the existing AVX-512 `_mul_tail`. A cycles profile on P-core 4 of
AES-128 open at 129 bytes with 13 bytes of AAD sampled 49% in the
fused function, including the VAES rounds and stack stores, 10% in
memmove and 20% in the clock. This includes Swole's input restoration
and timing overhead. Generating all sixteen counters and packing the
inputs did not pay off. No fused code or extra key storage ships.

AES-192 opens took 1.00 (0.84–1.24) and 1.13 (0.95–1.26) times
by-8 on P- and E-cores respectively with the update candidate, and
1.16 (1.01–1.60) and 1.24 (1.17–1.41) times with fusion.

For the AVX-512 control, lower only the `_cipher_avx512` guard in
`cipher` to 65. This isolates the masked tail from the separate VAES
thresholds. On desktop Zen 5, update and fused seals took 1.17
(0.96–1.60) and 1.35 (0.80–2.45) times the masked tail, and opens
1.05 (0.83–1.26) and 1.20 (0.94–1.71) times. On Granite Rapids, update and fused seals
took 1.00 (0.77–1.42) and 1.46 (1.02–2.82) times the masked tail,
and opens 0.97 (0.87–1.08) and 1.22 (0.97–1.68) times. The update
kernel's 0.73 median seal ratio against by-8 disappears against the
masked tail, and some opens also regress. A blanket 65-byte update
threshold would give up those wins. Keep the crossover
with the [masked-tail work](https://github.com/kixel-ai/rind/pull/1951).

Use the reproduction below with `65 <= n + d < 256`, AAD lengths 0, 13
and 32, and 105 rows. Build native binaries without the CPU-disable
flag. Pin to CPU 4 on each machine and 14 for Arrow Lake E-cores.
For the update candidate set both VAES-AVX2 cutoffs (Vale open and
VAES minimum) to 65 and return `len >= 65` from the first branch of
`use_avx512_kernel`. For fusion bypass Vale from 65 and use the packed
path described above before `cipher` for these lengths with AAD through
32 bytes. Use the exploratory trial counts below, adding the masked
control to the AVX-512 comparison.

## Zen 3 and Arrow Lake recheck

Keep the 256-byte VAES-AVX2 handoff. Grouped fusion won every Zen 3 row,
but each proposed switch slowed some calls on Arrow Lake, including calls
that still used by-8.
The comparison required a win on all three cores, so it did not test
a Zen 3-only dispatch.

This sweep left Vale and AVX-512 untouched. Each CPU ran the same 315
AES-128/192/256 seals and 105 AES-192 opens. The update build lowered
only the `VaesAvx2` guard in `cipher` to 65, keeping the partial tail.
The new fusion prototype paired sixteen counters in eight YMM registers,
encrypted the mask alongside them and packed up to 19 blocks as above.
It used three VPCLMULQDQ products per pair, XORed the lanes and reused the
XMM reduction once per group of up to eight blocks. It read
the existing eight powers of H.

Times below are median (range) across rows relative to by-8. The final
column gives median time relative to aws-lc-rs for base, update and fusion.

| CPU (logical CPU) | Operation | Update | Fusion | vs aws-lc-rs |
| --- | --- | --- | --- | --- |
| 5900XT (4) | Seal | 1.02 (0.78–1.30) | 0.63 (0.55–0.82) | 0.60 / 0.60 / 0.38 |
| 5900XT (4) | Open | 0.91 (0.80–1.09) | 0.75 (0.68–0.85) | 0.64 / 0.58 / 0.47 |
| 270K Plus P (4) | Seal | 0.93 (0.68–1.13) | 0.83 (0.66–1.17) | 0.58 / 0.53 / 0.48 |
| 270K Plus P (4) | Open | 1.02 (0.85–1.22) | 0.92 (0.87–1.12) | 0.72 / 0.73 / 0.68 |
| 270K Plus E (14) | Seal | 1.12 (0.79–1.43) | 0.81 (0.73–1.14) | 0.61 / 0.64 / 0.49 |
| 270K Plus E (14) | Open | 1.13 (0.94–1.25) | 1.00 (0.94–1.23) | 0.65 / 0.73 / 0.68 |

For AES-192 opens from 129 through 255 bytes, fusion took 0.73 (0.68–0.80)
on Zen 3, 0.90 (0.87–0.94) on P and 0.99 (0.94–1.06) on E. On E the
update took 1.12 (0.99–1.18) over the same rows. Both lost with 32 bytes
of AAD, fusion at 223 bytes and update at 209.

Zen 3 update seals took 0.89 (0.78–1.02) on whole blocks and 1.05
(0.93–1.30) with a partial tail. The strongest shared result was fusion
in `seal` from 129 through 255 bytes with at most 32 bytes of AAD. On
those rows it took 0.59 (0.54–0.65) on Zen 3, 0.71 (0.60–0.94) on P and
0.78 (0.71–0.86) on E. At 128 bytes the two cores disagreed. Leaving that
size on by-8 slowed E-core seals, while routing it to fusion slowed P-core
seals. With the 145-byte cutoff in `tagged_from`, the compiler stopped
inlining `seal`. P-core cycles profiles of AES-192 with empty AAD found
77% of samples in fusion at 192 bytes and 15% in `seal` itself at 127
bytes. Forcing it inline reduced the loss at shorter lengths.

These are repeatable counterexamples for each seal-only switch. Sizes
are message and AAD bytes. Ranges span 11 fresh process sets per row.
The control is a second base process divided by the first.

| Switch | CPU | AES | Sizes | Switch / base | Control / base |
| --- | --- | --- | --- | --- | --- |
| Update whole blocks 128–192 | P | 192 | 111 / 13 | 1.045 (1.031–1.049) | 1.000 (0.995–1.002) |
| Fuse 145–255 in `tagged_from` | P | 192 | 111 / 13 | 1.094 (1.088–1.098) | 1.000 (0.995–1.002) |
| Same, inline `seal` | P | 192 | 111 / 13 | 1.037 (1.032–1.039) | 1.000 (0.995–1.002) |
| Fuse 145–255 in inline `seal` | E | 128 | 128 / 32 | 1.046 (1.038–1.052) | 1.001 (0.994–1.010) |
| Fuse 129–255 in inline `seal` | E | 128 | 128 / 32 | 1.047 (1.036–1.054) | 1.000 (0.983–1.008) |
| Fuse 128–255 in inline `seal` | P | 128 | 128 / 0 | 1.041 (1.038–1.042) | 1.001 (0.997–1.016) |

The [sweep scripts and prototypes](https://github.com/kixel-ai/rind/pull/2190#issuecomment-7790532542)
use the native build and 105 rows above. Reserve the pinned core including
its SMT sibling. Warm each process with 2,000 calls. Alternate base, update,
fusion and base's aws-lc-rs row with the reverse order for nine trials of
4,096 calls. Divide the median times within each process set, then take
the median ratio of three fresh sets per row. The 11-set checks also
rotated the starting process. All processes succeeded. Each build matched
aws-lc-rs ciphertexts and tags and opened the records back to the original
plaintext for all 315 key, size and AAD combinations.

## Reproduction

Run the same sweep on the base and candidate. Remove `GCM_ROWS as ROWS,`
from the imports in `rind-bench/benches/aes_gcm.rs` in both scratch
checkouts and add the output of

```python
lengths = sorted({n + d for n in range(0, 257, 16) for d in (-1, 0, 1)
                  if 0 < n + d < 256})
aads = (0, 5, 13, 16, 17, 32)
print(f"const ROWS: [Aead; {len(lengths) * len(aads)}] = [")
for aad in aads:
    for n in lengths:
        print(f'    Aead::new({n}, "m{n}a{aad}", &[0; {aad}]),')
print("];")
```

Build each once with
`quest gate nix develop --command env RUSTFLAGS="--cfg rind_cpu_disable" cargo build --profile bench -p rind-bench --bench aes_gcm`.
Use the two resulting executables on each host. Pin the parent and children
with `taskset -c 4` (also 14 for Arrow Lake E-cores). Test native, then
deny `avx512f` and `vaes` for Avx, also `avx` for Clmul, setting each
`RIND_CPU_DISABLE_<feature>=1`. aws-lc-rs always uses the native CPU.

These results used Swole 0.1.3's harness, which takes
`SWOLE_VERSION=0.1.3` where 0.2.0's takes `SWOLE_PROTOCOL=2`. Set that,
`SWOLE_TIME=1` and `SWOLE_BENCH` to
`rind-bench/benches/aes_gcm.rs::aes128_gcm::rind[m64a13]`, substituting
192 or 256, appending `_open` to `gcm` for opens, and replacing the
argument with `::key` for setup and drop. Start base and candidate plus
the candidate's `aws_lc_rs` row. Warm each with 2000 calls, then alternate
base/candidate/aws and aws/candidate/base. Write the call count on stdin
and read through `swole sample <nanoseconds>` before starting the next
sample. The exploratory sweep used nine trials of 4096 calls. For the
short cutoff use five fresh process triples with five trials of 2048
calls per triple. Take the median of paired ratios per row. Confirm
the Clmul and Avx selections with the feature checks in `sh/cpu-tiers.sh`.
