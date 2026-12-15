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
Zen 3 seals and AES-192 opens still need a measurement. Keep Vale and its powers. Neither replacement beat it
even on the two available core types across the range.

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

## Reproduction

Run the same sweep on the base and candidate. Replace `ROWS` in
`rind-bench/benches/aes_gcm.rs` in both scratch checkouts with the output of

```python
lengths = sorted({n + d for n in range(0, 257, 16) for d in (-1, 0, 1)
                  if 0 < n + d < 256})
print("const ROWS: [Aead; 282] = [")
for aad in (0, 5, 13, 16, 17, 32):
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

Use the pinned Swole 0.1.3 harness with `SWOLE_VERSION=0.1.3`,
`SWOLE_TIME=1` and `SWOLE_BENCH` set to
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
