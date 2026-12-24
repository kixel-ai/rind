# Selecting AES-GCM operations at key setup

Keep one AES-GCM dispatch table. Choosing a table per CPU tier and key
size helped short x86_64 seals, but each key cost more to set up and drop.
On the M5 Pro none of the three 32-byte QUIC seals moved beyond Swole's
noise threshold, and AES-128 opening a 256-byte QUIC packet took 12.6%
longer. The extra code remained even in a binary using only AES-128.

The prototype split the three expanders. Each selected seal and open from
the expanded AES key and GHASH table, sharing the software fallback.
The x86_64 choices were CLMUL, AVX, VAES AVX2 and AVX-512 split by Zen 5.
The Arm choices were PMULL with and without SHA-3. The eight-way AES-128
and AES-256 kernels still checked the buffer's end address on every call.
The prototype inlined dispatch into each entry and passed x86_64 round
keys directly to the shared short kernel.

## Paired time

Each cell gives the median and range of prototype/main time ratios across
rows. Less than one is faster. Short covers 32 bytes with 5 bytes of AAD
and 32, 64, 128 and 256 bytes with a 13-byte QUIC header. Long combines
1350 bytes and 16 KiB in both directions. Each group includes AES-128,
AES-192 and AES-256. Key measures construction and drop together.

| CPU | Short seal | Short open | Long | Key |
| --- | --- | --- | --- | --- |
| Ryzen 9 9950X | 0.937 (0.859–0.984) | 0.983 (0.943–1.002) | 0.997 (0.985–1.001) | 1.086 (1.077–1.094) |
| Core Ultra 7 270K Plus | 0.870 (0.850–0.992) | 0.982 (0.960–0.989) | 0.998 (0.988–1.000) | 1.104 (1.101–1.127) |
| Apple M5 Pro | 0.999 (0.973–1.031) | 1.012 (0.989–1.126) | 1.001 (0.992–1.011) | 1.073 (1.059–1.085) |

On the Intel CPU, a 32-byte AES-128 QUIC seal went from 12.38 to 10.52 ns
and from 68 to 65 retired user branches. Key setup and drop went from
52.17 to 58.76 ns. The x86_64 release expander copied 768 bytes from the
stack into the return slot after selection. Selecting after constructing
the whole enum or returning the tier through an output parameter still
left a copy in the disassembly. These timings cover the public AEAD call.
A transport saves only the fraction of its time spent in the affected
calls times their relative improvement, before charging for setup.

## Linked size

On x86_64 Linux, the four-primitive fixture linked ten specialized functions
for AES-128 alone, and the TLS provider linked twenty for AES-128 and AES-256.
They accounted for 13,568 and 27,497 bytes of text respectively.

| Release fixture | Main symbol bytes | Prototype | Increase |
| --- | ---: | ---: | ---: |
| rind | 906,512 | 920,410 | 13,898 (1.53%) |
| rustls with rind | 3,834,294 | 3,862,469 | 28,175 (0.73%) |

## Reproduction

Apply the experimental patch in [the PR](https://github.com/kixel-ai/rind/pull/1987)
to [the measured base](https://github.com/kixel-ai/rind/commit/5763e4dab2e7c828480988a1ee84e3e107f86632).
Use the pinned Swole in the dev shell. The run included aws-lc-rs as a
control. Swole restores ciphertext outside the timer and each open must
authenticate, including aws-lc-rs opening rind's output. All 90 rows per
host completed without errors, with at least eight pairs per row. On Linux,
Swole automatically leased logical CPU 15 on AMD and 7 on Intel. Check
its timing log for the CPU selected on a rerun. macOS scheduled freely.
Zen 3 was unavailable for this run.

```sh
quest gate nix run .#swole -- list -- -p rind-bench --bench aes_gcm > all
grep -E '^rind-bench/benches/aes_gcm[.]rs::aes(128|192|256)_gcm(_open)?::(rind|aws_lc_rs)(::key|\[(32B|quic-(32|64|128|256)B|1350B|16KB)\])$' all > names
quest gate nix run .#swole -- bench 5763e4dab2e7c828480988a1ee84e3e107f86632 \
  --benchmarks names --report report.json -- -p rind-bench --bench aes_gcm
```

Use each report entry's paired `change.value` before taking the median.

Build both revisions at the same path with
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 cargo build --release` in each
fixture under `admin/build-cost-fixtures`, adding `--features rind` for
rustls. Sum the hexadecimal size field of `nm --defined-only -S -C`
for every symbol containing `rind::` or `rind_rustls::`, including methods
whose names start with `<`. Counting just text symbols gives the same deltas.
