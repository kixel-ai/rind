# RSA key generation and SLH-DSA signing

## RSA key generation

The comparison covers the three sizes in `rsa_gen`. Each measurement includes one call to `KeyPair::generate` and the drop of the resulting key. Each call draws fresh prime candidates. On the Windows x86_64 host (Win32_Processor reports `Intel(R) Core(TM) Ultra 7 260K`), 64 keys per library and size gave the following quartiles in milliseconds. The release build alternated which library went first each round and cycled through the three sizes. Quartiles use linear interpolation between adjacent ordered observations.

| Bits | rind p25 / p50 / p75 | aws-lc-rs 1.19.0 p25 / p50 / p75 |
|---:|---:|---:|
| 2048 | 29 / 47 / 76 | 61 / 84 / 108 |
| 3072 | 133 / 242 / 368 | 194 / 270 / 390 |
| 4096 | 390 / 606 / 854 | 435 / 712 / 940 |

On the Linux runners, each cell below contains the median wall time in milliseconds for rind / aws-lc-rs. Tier names follow the [bench workflow](../.github/workflows/bench.yml). The native runners drew a Xeon 6975P-C and a Neoverse-N2. [Scoped run, December 2](https://github.com/kixel-ai/rind/actions/runs/46854340641).

| Tier | 2048 | 3072 | 4096 |
|---|---:|---:|---:|
| x86_64 native | 43 / 63 | 161 / 219 | 795 / 407 |
| x86_64 no ADX | 33 / 43 | 193 / 171 | 715 / 510 |
| x86_64 no AVX2 | 37 / 49 | 123 / 155 | 475 / 443 |
| x86_64 generic | 69 / 82 | 238 / 218 | 435 / 898 |
| aarch64 native | 43 / 113 | 185 / 592 | 541 / 835 |
| aarch64 no crypto | 40 / 127 | 287 / 259 | 438 / 821 |

RSA-4096 showed the largest apparent regression on native x86_64. The [November 28 run](https://github.com/kixel-ai/rind/actions/runs/46185734689) measured 492 / 544 ms on a different native CPU, an AMD EPYC 7763. The native Xeon result therefore lacks a same-model repeat. The no-ADX runs did draw the same Xeon model both times and reversed order, from 357 / 634 ms in November to 715 / 510 ms in December. Within the December no-ADX run, swole's user CPU time ranged from 175 to 1,671 ms for rind and 160 to 985 ms for aws-lc-rs. On aarch64 without the crypto extension the corresponding ranges were 52–1,251 and 428–1,832 ms. The isolated slower medians do not identify a repeatable key-generation regression to optimize. The armv7 and AVX-IFMA decisions in the [speed epic](../quest/m2/speed/README.md) still apply.

## SLH-DSA signing

On the same Windows host, each library signed the bench target's 30-byte message with fresh randomness and an empty context. One key per library and set was generated outside the timer. The table gives median milliseconds over seven signatures in alternating library order, using RustCrypto `slh-dsa` 0.2.0-rc.5. This shared host was unpinned for the library comparison. In a separate release build, timestamps around FORS and the XMSS loop apportioned their combined elapsed time over three signatures per set. XMSS includes WOTS+ chain generation and Merkle tree hashing.

| Set | SHA2 rind / RustCrypto (ms) | SHA2 XMSS share | SHAKE rind / RustCrypto (ms) | SHAKE XMSS share |
|---|---:|---:|---:|---:|
| 128s | 47.5 / 102.7 | 92% | 284.5 / 1,076.7 | 92% |
| 128f | 2.34 / 4.86 | 94% | 14.5 / 53.0 | 93% |
| 192s | 115.1 / 210.0 | 59% | 486.5 / 1,943.5 | 78% |
| 192f | 4.96 / 9.02 | 70% | 21.7 / 83.9 | 85% |
| 256s | 126.0 / 197.4 | 47% | 389.8 / 1,666.0 | 68% |
| 256f | 11.7 / 17.8 | 69% | 46.7 / 174.3 | 84% |

The six signing sets in the dispatched Linux benchmark gave the following median milliseconds for rind / RustCrypto. SHAKE-128s was the most expensive of those six on both CPUs. The Neoverse-N2 took 334 ms against 2,206 ms for RustCrypto, and the Xeon took 94 ms against 1,360 ms.

| Set | Xeon 6975P-C | Neoverse-N2 |
|---|---:|---:|
| SHA2-128s | 84.4 / 164.3 | 79.9 / 178.7 |
| SHA2-128f | 4.27 / 7.81 | 3.97 / 8.64 |
| SHA2-256f | 16.6 / 30.0 | 14.4 / 29.7 |
| SHAKE-128s | 94.4 / 1,359.7 | 334.3 / 2,206.3 |
| SHAKE-128f | 4.69 / 65.1 | 16.1 / 105.9 |
| SHAKE-256f | 15.8 / 213.2 | 54.1 / 349.9 |

The hypertree took the most time in eleven sets. SHA2-256s spent 53% in FORS. SHAKE-192s had the highest median signing latency and spent 78% of tree time in XMSS. Its WOTS+ leaves run 51 chains of 15 F steps apiece. Both XMSS and FORS call `Hasher::thash`, whose address and message preparation remained visible in the [earlier profile](https://github.com/kixel-ai/rind/pull/872). That profile measured all six SHAKE sets within 2% of SPHINCS+'s AVX2 C on Arrow Lake and faster with eight lanes on Zen 5.

An A/B tested constructing the SHAKE input descriptors for active lanes only. The existing code fills eight descriptors and repeats the last input for unused lanes. The experiment initialized the descriptor array with empty slices and filled it by zipping destinations, inputs and addresses. Both builds kept the four-way permutation and hashed the same number of lanes.

Each of 12 paired trials on logical CPU 0 timed three complete signatures per SHAKE set and build, alternating build order between trials. The first two timing columns are medians of the per-trial times. The last column is the median of the 12 paired ratios.

| SHAKE set | Existing (ms) | Active lanes only (ms) | Variant / existing |
|---|---:|---:|---:|
| 128s | 139.3 | 139.4 | 1.006 |
| 128f | 6.84 | 6.82 | 1.007 |
| 192s | 242.7 | 243.2 | 1.001 |
| 192f | 10.99 | 10.99 | 0.992 |
| 256s | 207.8 | 212.3 | 1.016 |
| 256f | 22.00 | 22.43 | 1.015 |

The descriptor change gave no consistent end-to-end improvement, including at 192s. The existing implementation stays.
