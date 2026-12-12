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
