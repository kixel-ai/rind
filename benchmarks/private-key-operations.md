# RSA key generation

The [Windows samples](private-key-samples.csv) were collected on December 2, 2026 from rind [at the start of the experiment](https://github.com/kixel-ai/rind/commit/2e97ae9e1bb65e1c4456ca6cc5fdb9b8fe5b46ad). Times in the CSV are microseconds.

The comparison covers the three sizes in `rsa_gen`. Each measurement includes one call to `KeyPair::generate` and the drop of the resulting key. Each call draws fresh prime candidates. On the Windows x86_64 host (Win32_Processor reports `Intel(R) Core(TM) Ultra 7 260K`), 64 keys per library and size gave the following quartiles in milliseconds. The release build alternated which library went first each round and cycled through the three sizes. Quartiles use linear interpolation between adjacent ordered observations.

| Bits | rind p25 / p50 / p75 | aws-lc-rs 1.19.0 p25 / p50 / p75 |
|---:|---:|---:|
| 2048 | 29 / 47 / 76 | 61 / 84 / 108 |
| 3072 | 133 / 242 / 368 | 194 / 270 / 390 |
| 4096 | 390 / 606 / 854 | 434 / 712 / 939 |

On the Linux runners, each cell below contains the median wall time in milliseconds for rind / aws-lc-rs. The [CPU-tier legend](../docs/benchmarks.md#cpu-tiers) describes the features the workflow denies on its portable rows. The native runners drew a Xeon 6975P-C and a Neoverse-N2. [Scoped run, December 2](https://github.com/kixel-ai/rind/actions/runs/46854340641).

| Tier | 2048 | 3072 | 4096 |
|---|---:|---:|---:|
| x86_64 native | 43 / 63 | 161 / 219 | 795 / 407 |
| x86_64 no ADX | 33 / 43 | 193 / 171 | 715 / 510 |
| x86_64 no AVX2 | 37 / 49 | 123 / 155 | 475 / 443 |
| x86_64 generic | 69 / 82 | 238 / 218 | 435 / 898 |
| aarch64 native | 43 / 113 | 185 / 592 | 541 / 835 |
| aarch64 no crypto | 40 / 127 | 287 / 259 | 438 / 821 |

Native RSA-4096 showed the largest apparent gap on the Xeon. Earlier native runs on the **same model** timed the same two public generation calls. The November Criterion estimates used the older harness and are listed separately from the December swole medians.

| Native Xeon 6975P-C run | rind (ms) | aws-lc-rs (ms) |
|---|---:|---:|
| [November 13](https://github.com/kixel-ai/rind/actions/runs/43474938911) | 373 | 574 |
| [November 16, first](https://github.com/kixel-ai/rind/actions/runs/43879680732) | 368 | 521 |
| [November 16, second](https://github.com/kixel-ai/rind/actions/runs/43881992221) | 459 | 553 |
| [November 16, third](https://github.com/kixel-ai/rind/actions/runs/43881997679) | 460 | 531 |
| [November 21, Criterion](https://github.com/kixel-ai/rind/actions/runs/44941104585) | 459 | 389 |
| [December 2, swole](https://github.com/kixel-ai/rind/actions/runs/46854340641) | 795 | 407 |

We repeated the native row on the documentation-only head. GitHub assigned the five repeats to AMD CPUs. Median milliseconds for rind / aws-lc-rs were [257 / 384 on EPYC 9V45](https://github.com/kixel-ai/rind/actions/runs/46884010328/attempts/1), [312 / 693 on 9V74](https://github.com/kixel-ai/rind/actions/runs/46884010328/attempts/2), [306 / 502 on 9V45](https://github.com/kixel-ai/rind/actions/runs/46884010328/attempts/3), [697 / 468 on 7763](https://github.com/kixel-ai/rind/actions/runs/46884010328/attempts/4), and [366 / 977 on 9V74](https://github.com/kixel-ai/rind/actions/runs/46884010328/attempts/5). On the 7763 the [November 28 run](https://github.com/kixel-ai/rind/actions/runs/46185734689) measured 492 / 544 ms.

The two no-ADX runs drew the same Xeon model and reversed order, from 357 / 634 ms in November to 715 / 510 ms in December. Within the December no-ADX run, swole's user CPU time ranged from 175 to 1,671 ms for rind and 160 to 985 ms for aws-lc-rs. On aarch64 without the crypto extension the corresponding ranges were 52–1,251 and 428–1,832 ms. The five fresh native ratios span 0.37–1.49. They establish that the initial 1.95 ratio does not generalize across the native x86_64 tier. The five older Xeon ratios span 0.65–1.18, but none of the new repeats drew a native Xeon. The size of any current Xeon-specific gap remains uncertain. These measurements give no stable target for changing prime search. The armv7 and AVX-IFMA decisions in the [speed epic](../quest/m5/speed/README.md) still apply.
