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
