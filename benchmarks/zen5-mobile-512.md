# 512-bit kernels on mobile Zen 5

On a Ryzen AI 9 HX 470, whose Zen 5 and Zen 5c cores run 512-bit instructions
on a 256-bit datapath, rind's 512-bit kernels beat or matched their 256-bit
tier at most sizes on both core types. Seven isolated AEAD sizes took 0.95 or
less of the shipped time on another tier, on both core types and in both
captures. No dispatch changes here.

There are two captures: the first on
[415777fb](https://github.com/kixel-ai/rind/commit/415777fb72cb4cdbd85e798b2983b4068874c807),
and the second, of the rows most likely to move, on
[a6c71a11](https://github.com/kixel-ai/rind/commit/a6c71a11c34fc3d95d621787d3da44ccbaa8d585),
after `main` changed AES-GCM, ChaCha20 and ML-KEM. The second decides a row
wherever it timed it.

## Rows that met the bar in either capture

A ratio is another tier's time over the shipped tier's within one round, so
below 1 the shipped tier loses. Each cell gives Zen 5, then Zen 5c: the median
of ten round ratios, five on each of two cores. The quest's bar for changing a
row is 0.95 or less on both core types.

| Row | Shipped | Faster tier | First capture | Second capture | Met the bar |
|---|---|---|---:|---:|---|
| AES-256-GCM open, 128 B | by-8 | Vale | 0.936 / 0.936 | 0.966 / 0.960 | first only |
| AES-128-GCM open, 192 B | by-8 | Vale | 0.913 / 0.914 | 0.938 / 0.935 | both |
| AES-256-GCM open, 192 B | by-8 | Vale | 0.880 / 0.880 | 0.902 / 0.900 | both |
| AES-128-GCM open, 352 B | VAES AVX-512 | by-16 | 0.950 / 0.953 | 0.949 / 0.949 | second only |
| AES-192-GCM seal, 384 B | by-16 | VAES AVX2 | 0.904 / 0.906 | 0.927 / 0.928 | both |
| AES-256-GCM seal, 384 B | VAES AVX-512 | VAES AVX2 | 0.919 / 0.920 | 0.927 / 0.929 | both |
| AES-128-GCM open, 448 B | VAES AVX-512 | by-16 | 0.943 / 0.943 | 0.938 / 0.936 | both |
| AES-192-GCM open, 448 B | VAES AVX-512 | by-16 | 0.952 / 0.956 | 0.934 / 0.939 | second only |
| AES-192-GCM seal, 640 B | by-16 | VAES AVX2 | 0.915 / 0.914 | 0.926 / 0.928 | both |
| ChaCha20-Poly1305 seal, 512 B | VG IFMA | AVX2 | 0.859 / 0.858 | 0.840 / 0.841 | both |

The first capture's ChaCha20-Poly1305 Zen 5c ratio is from one core (†, below).

The captures disagree on three rows, each near the bar. AES-256 opens at 128 B
missed it the second time. AES-128 opens at 352 B met it by 0.001, and miss it
at 0.951 on Zen 5c if the rounds with other work on the timed core or its
sibling are left out. AES-192 opens at 448 B met it only the second time.

Away from the bar, these moved with the code between the two commits:

- ML-KEM-768 decapsulation was close, at 0.954 / 0.967, and is now 1.221 /
  1.223, because the shipped kernel got faster.
- Bare ChaCha20 at 512 B went from 1.070 / 1.077 to 0.993 / 0.995, a tie. At
  128 B the AVX-512 kernel now runs, and AVX2 took 1.19 times as long.
- The two Zen 5 cores agree on ChaCha20 at 1350 B, which they did not before.

## Second capture

On rind [a6c71a11](https://github.com/kixel-ai/rind/commit/a6c71a11c34fc3d95d621787d3da44ccbaa8d585),
taken on 2026-12-24. Ratios and tiers read as in the first capture, except that
bare ChaCha20's tiers now differ from 65 B. No arm or CPU is discarded.

### AES-GCM against plain AVX-512

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 1.001 / 1.000 | 1.000 / 0.999 | 1.002 / 0.999 | 0.999 / 1.002 | 1.000 / 1.000 | 1.001 / 0.995 |
| 128 B | 0.993 / 1.003 | 0.998 / 0.998 | 0.999 / 1.001 | 0.999 / 0.998 | 1.002 / 1.001 | 1.004 / 0.995 |
| 192 B | 1.000 / 0.998 | 1.000 / 1.000 | 1.001 / 1.001 | 1.001 / 1.003 | 1.002 / 1.002 | 0.997 / 0.998 |
| 256 B | 0.977 / 0.974 | 0.968 / 0.975 | 1.036 / 1.034 | 1.002 / 0.999 | 1.004 / 0.999 | 1.000 / 1.003 |
| 288 B | 0.974 / 0.978 | 0.983 / 0.983 | 1.031 / 1.033 | 0.977 / 0.985 | 1.000 / 1.006 | 1.053 / 1.050 |
| 320 B | 0.976 / 0.972 | 0.994 / 0.994 | 1.045 / 1.049 | 0.983 / 0.986 | 1.001 / 1.007 | 1.051 / 1.055 |
| 352 B | 0.974 / 0.977 | 0.968 / 0.969 | 1.002 / 1.004 | **0.949 / 0.949** | 0.955 / 0.968 | 1.000 / 1.003 |
| 384 B | 0.982 / 0.978 | 0.984 / 0.985 | 1.011 / 1.017 | 0.955 / 0.965 | 0.966 / 0.970 | 1.006 / 1.006 |
| 448 B | 0.984 / 0.983 | 0.988 / 0.984 | 0.958 / 0.954 | **0.938 / 0.936** | **0.934 / 0.939** | 0.961 / 0.962 |
| 512 B | 1.081 / 1.092 | 1.108 / 1.107 | 1.146 / 1.142 | 0.997 / 0.998 | 0.981 / 0.990 | 1.020 / 1.018 |
| 640 B | 0.990 / 0.985 | 0.991 / 0.994 | 1.081 / 1.075 | 0.974 / 0.973 | 0.984 / 0.987 | 1.015 / 1.017 |
| 1200 B | 1.097 / 1.100 | 1.108 / 1.114 | 1.126 / 1.126 | 0.977 / 0.977 | 0.977 / 0.977 | 0.993 / 0.995 |
| 1350 B | 1.161 / 1.152 | 1.177 / 1.173 | 1.180 / 1.179 | 0.999 / 1.001 | 1.012 / 1.008 | 1.029 / 1.031 |
| 8 KB | 1.000 / 1.000 | 0.999 / 0.998 | 1.001 / 0.999 | 1.000 / 1.001 | 0.999 / 1.000 | 1.002 / 1.001 |
| 9 KB | 1.015 / 1.015 | 1.025 / 1.023 | 1.031 / 1.030 | 1.048 / 1.049 | 1.062 / 1.061 | 1.071 / 1.070 |
| 16 KB | 1.037 / 1.037 | 1.046 / 1.046 | 1.052 / 1.051 | 1.052 / 1.056 | 1.066 / 1.067 | 1.079 / 1.077 |

### AES-GCM against VAES AVX2

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 0.988 / 0.987 | 1.004 / 1.003 | 1.008 / 1.007 | 1.120 / 1.121 | 0.997 / 0.996 | 1.114 / 1.119 |
| 128 B | 0.993 / 0.993 | 0.990 / 0.989 | 0.997 / 1.001 | 0.997 / 0.991 | 0.993 / 0.999 | 0.966 / 0.960 |
| 192 B | 0.993 / 0.993 | 0.991 / 0.989 | 0.999 / 0.999 | **0.938 / 0.935** | 0.991 / 0.994 | **0.902 / 0.900** |
| 256 B | 1.145 / 1.143 | 1.099 / 1.110 | 1.148 / 1.151 | 1.125 / 1.128 | 1.096 / 1.086 | 1.045 / 1.049 |
| 288 B | 0.995 / 0.999 | 0.961 / 0.964 | 1.009 / 1.008 | 1.016 / 1.022 | 0.985 / 0.989 | 0.996 / 0.994 |
| 320 B | 1.008 / 1.004 | 0.981 / 0.988 | 1.025 / 1.027 | 1.027 / 1.035 | 0.994 / 1.008 | 1.009 / 1.008 |
| 352 B | 1.025 / 1.024 | 0.984 / 0.980 | 1.012 / 1.013 | 0.986 / 0.993 | 0.947 / 0.969 | 0.963 / 0.964 |
| 384 B | 0.973 / 0.977 | **0.927 / 0.928** | **0.927 / 0.929** | 1.007 / 1.012 | 0.972 / 0.968 | 0.979 / 0.979 |
| 448 B | 1.089 / 1.097 | 1.064 / 1.062 | 1.022 / 1.022 | 1.035 / 1.040 | 0.989 / 0.986 | 0.986 / 0.983 |
| 512 B | 1.202 / 1.206 | 1.166 / 1.168 | 1.196 / 1.194 | 1.153 / 1.150 | 1.083 / 1.094 | 1.083 / 1.083 |
| 640 B | 0.972 / 0.974 | **0.926 / 0.928** | 1.004 / 1.002 | 1.062 / 1.064 | 1.021 / 1.023 | 1.017 / 1.020 |
| 1200 B | 1.138 / 1.139 | 1.125 / 1.126 | 1.136 / 1.136 | 1.141 / 1.140 | 1.074 / 1.078 | 1.052 / 1.058 |
| 1350 B | 1.270 / 1.269 | 1.232 / 1.235 | 1.235 / 1.234 | 1.196 / 1.194 | 1.132 / 1.132 | 1.102 / 1.106 |
| 8 KB | 1.334 / 1.334 | 1.287 / 1.285 | 1.287 / 1.285 | 1.331 / 1.331 | 1.224 / 1.223 | 1.184 / 1.183 |
| 9 KB | 1.362 / 1.355 | 1.327 / 1.329 | 1.326 / 1.329 | 1.399 / 1.399 | 1.304 / 1.304 | 1.267 / 1.267 |
| 16 KB | 1.392 / 1.392 | 1.357 / 1.360 | 1.360 / 1.360 | 1.418 / 1.421 | 1.320 / 1.324 | 1.284 / 1.281 |

### AES-GCM shipped times

In ns per call, Zen 5 / Zen 5c.

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 22.5 / 34.7 | 22.6 / 34.8 | 22.7 / 35.2 | 40.9 / 62.9 | 42.0 / 65.3 | 44.0 / 68.2 |
| 128 B | 38.2 / 58.4 | 39.6 / 61.4 | 41.1 / 63.4 | 58.6 / 91.4 | 61.1 / 95.0 | 64.6 / 101.2 |
| 192 B | 52.2 / 79.2 | 55.3 / 84.6 | 58.2 / 88.9 | 69.8 / 107.2 | 74.4 / 113.8 | 80.7 / 122.3 |
| 256 B | 37.7 / 58.4 | 40.8 / 63.3 | 40.5 / 62.8 | 57.2 / 88.6 | 59.3 / 92.3 | 62.8 / 97.4 |
| 288 B | 52.7 / 80.2 | 56.5 / 87.3 | 60.6 / 88.7 | 73.4 / 106.8 | 74.9 / 110.2 | 76.1 / 112.6 |
| 320 B | 54.8 / 80.9 | 59.1 / 86.7 | 60.1 / 87.3 | 71.9 / 105.8 | 74.4 / 109.4 | 76.1 / 111.7 |
| 352 B | 56.0 / 83.9 | 61.7 / 92.2 | 63.6 / 94.9 | 76.4 / 113.7 | 79.5 / 117.9 | 81.0 / 120.0 |
| 384 B | 54.1 / 83.1 | 58.5 / 90.4 | 60.7 / 94.0 | 72.4 / 112.3 | 75.8 / 117.4 | 76.7 / 119.8 |
| 448 B | 55.4 / 85.7 | 60.0 / 93.3 | 66.3 / 102.5 | 76.4 / 118.6 | 79.9 / 124.7 | 82.7 / 128.5 |
| 512 B | 50.9 / 77.9 | 54.9 / 83.8 | 56.5 / 85.8 | 72.5 / 110.4 | 77.0 / 117.7 | 79.6 / 121.4 |
| 640 B | 71.0 / 110.2 | 77.7 / 120.5 | 75.9 / 117.6 | 85.1 / 132.1 | 89.3 / 137.9 | 92.3 / 142.3 |
| 1200 B | 99.8 / 152.4 | 108.4 / 164.1 | 114.8 / 173.7 | 117.8 / 179.3 | 125.8 / 191.2 | 132.0 / 200.5 |
| 1350 B | 107.9 / 164.7 | 118.3 / 179.0 | 125.7 / 191.1 | 128.3 / 193.0 | 134.1 / 204.6 | 144.1 / 214.5 |
| 8 KB | 461.3 / 679.6 | 489.4 / 739.8 | 526.5 / 799.2 | 468.9 / 709.9 | 512.6 / 770.2 | 550.7 / 832.2 |
| 9 KB | 492.3 / 749.4 | 528.2 / 807.5 | 560.5 / 866.0 | 500.4 / 753.0 | 537.7 / 806.5 | 582.1 / 868.8 |
| 16 KB | 865.6 / 1275 | 899.0 / 1375 | 987.8 / 1483 | 862.6 / 1277 | 928.6 / 1377 | 988.1 / 1483 |

### ChaCha20-Poly1305 and ChaCha20 against AVX2

| Size | Seal ns | Seal ratio | Open ns | Open ratio | ChaCha20 ns | ChaCha20 ratio |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 148.7 / 230.5 | 1.000 / 1.000 | 164.5 / 254.8 | 1.001 / 0.999 | 63.0 / 98.0 | 1.000 / 1.000 |
| 128 B | 165.5 / 258.5 | 0.999 / 0.999 | 180.7 / 283.0 | 1.000 / 1.000 | 114.4 / 179.1 | 1.190 / 1.187 |
| 192 B | 180.4 / 277.7 | 1.000 / 1.000 | 199.0 / 302.3 | 0.999 / 0.999 | – | – |
| 256 B | 191.5 / 297.5 | 0.999 / 0.999 | 207.5 / 322.4 | 1.000 / 1.000 | 121.0 / 188.3 | 1.158 / 1.157 |
| 288 B | 207.6 / 306.9 | 0.999 / 1.000 | 225.0 / 332.2 | 0.999 / 1.000 | – | – |
| 320 B | 216.1 / 316.4 | 0.999 / 0.999 | 231.5 / 340.8 | 0.996 / 1.001 | – | – |
| 352 B | 241.5 / 360.5 | 0.998 / 0.998 | 251.8 / 384.9 | 1.153 / 1.150 | – | – |
| 384 B | 242.2 / 371.9 | 0.989 / 0.991 | 252.1 / 395.0 | 1.129 / 1.121 | – | – |
| 448 B | 243.4 / 378.3 | 1.026 / 1.023 | 264.5 / 407.9 | 1.100 / 1.100 | – | – |
| 512 B | 318.2 / 484.2 | **0.840 / 0.841** | 274.9 / 415.8 | 1.140 / 1.139 | 138.3 / 215.2 | 0.993 / 0.995 |
| 640 B | 324.4 / 505.3 | 0.953 / 0.953 | 339.1 / 540.5 | 1.234 / 1.208 | – | – |
| 1200 B | 492.0 / 749.2 | 1.019 / 1.018 | 502.7 / 770.5 | 1.143 / 1.148 | 319.4 / 499.3 | 1.374 / 1.374 |
| 1350 B | 532.3 / 807.8 | 1.041 / 1.040 | 549.9 / 831.2 | 1.096 / 1.093 | 338.6 / 527.9 | 1.333 / 1.335 |
| 8 KB | 2077 / 3147 | 1.239 / 1.243 | 2071 / 3169 | 1.247 / 1.243 | 1169 / 1819 | 1.753 / 1.753 |
| 9 KB | 2288 / 3498 | 1.250 / 1.251 | 2328 / 3518 | 1.251 / 1.253 | 1313 / 2043 | 1.756 / 1.753 |
| 16 KB | 3980 / 5938 | 1.282 / 1.283 | 3973 / 5949 | 1.287 / 1.286 | 2328 / 3615 | 1.756 / 1.756 |

### Other rows

| Row | Zen 5 | Zen 5c | Zen 5 ratio | Zen 5c ratio | First capture |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 key generation | 4.45 µs | 6.97 µs | 1.308 (1.298–1.337) | 1.297 (1.292–1.311) | 1.172 / 1.141 |
| ML-KEM-768 decapsulation | 3.73 µs | 5.80 µs | 1.221 (1.211–1.229) | 1.223 (1.087–1.231) | 0.954 / 0.967 |
| ML-KEM-1024 encapsulation | 7.53 µs | 11.85 µs | 1.292 (1.247–1.316) | 1.267 (1.240–1.296) | 1.233 / 1.231 |
| SLH-DSA-SHAKE-128f sign | 4.58 ms | 7.07 ms | 1.733 (1.724–1.750) | 1.727 (1.720–1.735) | 2.158 / 2.159 |
| SLH-DSA-SHAKE-128f verify | 371.74 µs | 569.57 µs | 1.520 (1.452–1.583) | 1.535 (1.467–1.561) | 1.817 / 1.768 |
| RSA-2048 PKCS#1 sign | 151.60 µs | 229.50 µs | 2.169 (2.146–2.212) | 2.153 (2.077–2.186) | 2.171 / 2.145 |
| RSA-2048 PKCS#1 verify | 5.36 µs | 8.50 µs | 1.524 (1.516–1.534) | 1.461 (1.435–1.470) | 1.511 / 1.453 |
| Argon2id, 16 MiB, t=1, p=1 | 3.02 ms | 4.58 ms | 1.174 (1.046–1.261) | 1.123 (1.072–1.140) | 1.317 / 1.252 |

ML-KEM-768 encapsulation, ML-KEM-1024 key generation, the other SLH-DSA and RSA
sizes and Argon2id at 64 MiB were timed only in the first capture.

## First capture

**Bold** marks 0.95 or less on both core types.

### Rows at or below 0.95 on both core types

The parentheses give the full range of the round ratios.

| Row | Shipped | Faster tier | Zen 5 | Zen 5c |
|---|---|---|---:|---:|
| AES-256-GCM open, 128 B | by-8, 128-bit | Vale, 128-bit | 0.936 (0.932–0.942) | 0.936 (0.915–0.938) |
| ChaCha20-Poly1305 seal, 512 B | VG IFMA | AVX2 | 0.859 (0.807–0.864) | 0.858 (0.841–0.861) |
| AES-128-GCM open, 192 B | by-8, 128-bit | Vale, 128-bit | 0.913 (0.908–0.926) | 0.914 (0.877–0.920) |
| AES-256-GCM open, 192 B | by-8, 128-bit | Vale, 128-bit | 0.880 (0.867–0.888) | 0.880 (0.872–0.885) |
| AES-192-GCM seal, 384 B | by-16, 512-bit | VAES AVX2 | 0.904 (0.897–0.910) | 0.906 (0.896–0.924) |
| AES-256-GCM seal, 384 B | VAES AVX-512 | VAES AVX2 | 0.919 (0.859–1.071) | 0.920 (0.907–0.923) |
| AES-128-GCM open, 448 B | VAES AVX-512 | by-16, 512-bit | 0.943 (0.939–0.951) | 0.943 (0.923–0.955) |
| AES-192-GCM seal, 640 B | by-16, 512-bit | VAES AVX2 | 0.915 (0.906–0.925) | 0.914 (0.906–0.918) |

The ChaCha20-Poly1305 row's Zen 5c ratio is from CPU 10 alone (†, below).
In one round on CPU 2 the AES-256-GCM 384 B seal went the other way, at 1.071.
Leaving out the rounds with more than 0.1 CPU busy on the SMT sibling or more
than 0.2 CPU of other work on the timed one moved no row across the bar.

### AES-GCM against plain AVX-512

The other tier is AVX-512 without the Zen 5 tuning
(`RIND_CPU_DISABLE_family1ah`): by-16 below 2 KB and BoringSSL's 512-bit VAES
kernel from there. Below 256 B, and at 8 KB, both tiers run the same code, so
those rows show the noise: 0.993 to 1.013.

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 0.999 / 1.000 | 1.001 / 1.001 | 1.000 / 0.999 | 0.993 / 1.000 | 1.013 / 1.005 | 1.000 / 1.004 |
| 128 B | 1.000 / 0.998 | 1.001 / 0.998 | 0.999 / 1.002 | 1.001 / 1.002 | 1.000 / 1.001 | 0.998 / 1.002 |
| 192 B | 1.000 / 0.999 | 1.000 / 1.000 | 0.999 / 1.000 | 1.000 / 1.000 | 1.002 / 0.998 | 1.003 / 1.000 |
| 256 B | 0.989 / 0.984 | 1.031 / 1.031 | 1.086 / 1.087 | 0.995 / 0.993 | 0.999 / 1.000 | 1.025 / 1.032 |
| 288 B | 0.984 / 0.985 | 1.032 / 1.035 | 1.063 / 1.060 | 0.967 / 0.979 | 1.018 / 1.022 | 1.071 / 1.070 |
| 320 B | 0.989 / 0.990 | 1.048 / 1.043 | 1.076 / 1.076 | 0.974 / 0.981 | 1.018 / 1.025 | 1.072 / 1.067 |
| 352 B | 0.985 / 0.987 | 1.011 / 1.019 | 1.034 / 1.035 | 0.950 / 0.953 | 0.979 / 0.978 | 1.018 / 1.020 |
| 384 B | 0.986 / 0.979 | 0.996 / 0.990 | 1.040 / 1.043 | 0.964 / 0.960 | 0.986 / 0.987 | 1.020 / 1.021 |
| 448 B | 0.991 / 0.993 | 0.988 / 1.000 | 0.985 / 0.988 | **0.943 / 0.943** | 0.952 / 0.956 | 0.975 / 0.975 |
| 512 B | 1.052 / 1.053 | 1.145 / 1.139 | 1.179 / 1.174 | 0.998 / 1.002 | 1.006 / 1.004 | 1.028 / 1.033 |
| 640 B | 0.990 / 0.988 | 0.995 / 0.995 | 1.089 / 1.091 | 0.974 / 0.977 | 0.997 / 0.997 | 1.031 / 1.031 |
| 1200 B | 1.073 / 1.073 | 1.119 / 1.119 | 1.127 / 1.129 | 0.983 / 0.983 | 0.986 / 0.989 | 1.005 / 1.007 |
| 1350 B | 1.132 / 1.130 | 1.184 / 1.181 | 1.189 / 1.191 | 1.006 / 1.002 | 1.016 / 1.015 | 1.035 / 1.034 |
| 8 KB | 1.000 / 1.000 | 0.999 / 1.000 | 1.000 / 1.001 | 1.001 / 1.000 | 1.001 / 1.000 | 1.001 / 1.000 |
| 9 KB | 1.012 / 1.012 | 1.011 / 1.019 | 1.026 / 1.015 | 1.045 / 1.056 | 1.050 / 1.067 | 1.065 / 1.067 |
| 16 KB | 1.031 / 1.037 | 1.042 / 1.044 | 1.051 / 1.050 | 1.056 / 1.056 | 1.068 / 1.067 | 1.080 / 1.081 |

### AES-GCM against VAES AVX2

The other tier is `RIND_CPU_DISABLE_avx512f`. It runs BoringSSL's 256-bit
kernel from 256 B. Below that, AES-128 and AES-256 opens run Vale's AVX
kernel, and the rest run the same kernels as the shipped tier.

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 0.981 / 0.982 | 0.979 / 0.977 | 1.011 / 1.011 | 1.030 / 1.063 | 0.995 / 1.001 | 1.064 / 1.062 |
| 128 B | 0.989 / 0.988 | 0.988 / 0.986 | 0.992 / 0.995 | 0.964 / 0.961 | 0.987 / 0.987 | **0.936 / 0.936** |
| 192 B | 1.000 / 0.997 | 0.998 / 0.999 | 0.997 / 1.000 | **0.913 / 0.914** | 0.987 / 0.985 | **0.880 / 0.880** |
| 256 B | 1.210 / 1.206 | 1.144 / 1.141 | 1.152 / 1.152 | 1.106 / 1.109 | 1.075 / 1.077 | 1.048 / 1.054 |
| 288 B | 1.038 / 1.040 | 1.005 / 1.006 | 1.005 / 1.006 | 1.008 / 1.014 | 1.007 / 1.005 | 0.994 / 0.997 |
| 320 B | 1.053 / 1.056 | 1.024 / 1.025 | 1.026 / 1.028 | 1.021 / 1.028 | 1.015 / 1.017 | 1.006 / 1.008 |
| 352 B | 1.045 / 1.049 | 1.005 / 1.004 | 1.006 / 1.006 | 0.980 / 0.984 | 0.968 / 0.966 | 0.961 / 0.965 |
| 384 B | 0.986 / 0.981 | **0.904 / 0.906** | **0.919 / 0.920** | 0.998 / 0.999 | 0.990 / 0.988 | 0.977 / 0.981 |
| 448 B | 1.126 / 1.133 | 1.059 / 1.063 | 1.026 / 1.028 | 1.029 / 1.034 | 1.003 / 1.004 | 0.985 / 0.987 |
| 512 B | 1.187 / 1.188 | 1.182 / 1.184 | 1.182 / 1.182 | 1.136 / 1.132 | 1.101 / 1.097 | 1.080 / 1.082 |
| 640 B | 0.992 / 0.989 | **0.915 / 0.914** | 0.988 / 0.987 | 1.052 / 1.052 | 1.028 / 1.028 | 1.018 / 1.015 |
| 1200 B | 1.146 / 1.148 | 1.141 / 1.138 | 1.143 / 1.146 | 1.129 / 1.133 | 1.081 / 1.081 | 1.057 / 1.058 |
| 1350 B | 1.262 / 1.260 | 1.244 / 1.245 | 1.236 / 1.238 | 1.188 / 1.187 | 1.130 / 1.131 | 1.105 / 1.104 |
| 8 KB | 1.332 / 1.332 | 1.287 / 1.289 | 1.292 / 1.289 | 1.328 / 1.328 | 1.225 / 1.226 | 1.182 / 1.182 |
| 9 KB | 1.357 / 1.350 | 1.314 / 1.322 | 1.322 / 1.312 | 1.396 / 1.405 | 1.302 / 1.312 | 1.269 / 1.264 |
| 16 KB | 1.386 / 1.389 | 1.357 / 1.356 | 1.360 / 1.358 | 1.428 / 1.424 | 1.320 / 1.321 | 1.287 / 1.287 |

### AES-GCM shipped times

In ns per call, Zen 5 / Zen 5c.

| Size | 128 seal | 192 seal | 256 seal | 128 open | 192 open | 256 open |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 21.3 / 32.1 | 21.8 / 32.9 | 21.0 / 31.9 | 42.4 / 63.9 | 42.3 / 65.0 | 45.2 / 69.3 |
| 128 B | 37.5 / 56.3 | 39.1 / 58.0 | 41.1 / 60.7 | 61.6 / 93.1 | 65.7 / 96.5 | 67.8 / 102.4 |
| 192 B | 51.5 / 75.9 | 55.2 / 79.6 | 58.0 / 84.6 | 74.4 / 108.9 | 78.2 / 114.4 | 82.8 / 122.9 |
| 256 B | 34.6 / 52.2 | 37.5 / 56.7 | 39.2 / 58.8 | 59.9 / 90.9 | 61.9 / 94.7 | 65.1 / 99.0 |
| 288 B | 51.5 / 73.7 | 54.1 / 80.5 | 58.2 / 84.7 | 72.9 / 108.5 | 73.2 / 109.8 | 75.8 / 113.0 |
| 320 B | 49.4 / 73.0 | 53.4 / 79.3 | 54.9 / 83.4 | 70.2 / 107.7 | 70.7 / 109.2 | 73.3 / 112.7 |
| 352 B | 50.1 / 76.9 | 55.2 / 85.2 | 58.7 / 90.6 | 74.1 / 115.3 | 75.6 / 117.9 | 78.2 / 121.7 |
| 384 B | 49.7 / 77.5 | 56.4 / 87.2 | 58.0 / 89.9 | 73.6 / 114.3 | 75.2 / 116.7 | 78.1 / 121.0 |
| 448 B | 53.0 / 80.0 | 59.4 / 89.6 | 64.6 / 98.3 | 77.9 / 121.5 | 80.1 / 124.6 | 83.8 / 130.2 |
| 512 B | 50.1 / 75.5 | 51.9 / 78.5 | 54.7 / 82.8 | 75.4 / 112.8 | 78.0 / 117.4 | 81.9 / 122.8 |
| 640 B | 67.3 / 104.5 | 75.5 / 117.0 | 74.0 / 114.6 | 86.6 / 134.2 | 89.1 / 138.3 | 93.1 / 144.6 |
| 1200 B | 99.9 / 149.3 | 107.3 / 159.6 | 115.6 / 170.5 | 123.1 / 181.5 | 130.0 / 191.2 | 134.1 / 201.5 |
| 1350 B | 109.1 / 163.1 | 116.2 / 174.0 | 125.0 / 186.3 | 131.1 / 195.0 | 135.5 / 204.6 | 144.5 / 216.2 |
| 8 KB | 451.0 / 676.5 | 492.1 / 733.1 | 535.2 / 794.1 | 479.2 / 711.6 | 517.0 / 770.1 | 556.0 / 833.1 |
| 9 KB | 502.7 / 747.8 | 539.6 / 805.0 | 580.9 / 876.2 | 508.3 / 749.8 | 547.0 / 803.6 | 586.4 / 872.7 |
| 16 KB | 864.0 / 1271 | 927.7 / 1374 | 1001 / 1482 | 868.6 / 1281 | 926.7 / 1375 | 999.4 / 1472 |

### ChaCha20-Poly1305 and ChaCha20 against AVX2

Times are the shipped tier's, in ns per call. The AEAD's other tier is
`RIND_CPU_DISABLE_avx512ifma`, and below 321 B both run the AVX2 code. The
bare cipher's is `RIND_CPU_DISABLE_avx512vl`, and both run the same code below
256 B.

| Size | Seal ns | Seal ratio | Open ns | Open ratio | ChaCha20 ns | ChaCha20 ratio |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 147.1 / 227.9 | 1.002 / 1.001 | 169.7 / 259.6 | 1.002 / 1.007 | 62.9 / 98.1 | 1.000 / 1.000 |
| 128 B | 166.9 / 256.1 | 0.999 / 0.998 | 186.5 / 288.4 | 1.000 / 0.998 | 137.9 / 212.9 | 1.000 / 1.000 |
| 192 B | 185.4 / 275.0 | 1.000 / 1.000 | 203.0 / 306.2 | 1.000 / 1.003 | – | – |
| 256 B | 192.6 / 294.6 | 0.999 / 1.000 | 214.3 / 327.2 | 0.999 / 0.999 | 120.3 / 187.7 | 1.161 / 1.161 |
| 288 B | 207.0 / 303.8 | 1.000 / 1.000 | 223.3 / 336.2 | 1.000 / 1.001 | – | – |
| 320 B | 207.8 / 313.4 | 1.000 / 0.999 | 222.8 / 345.6 | 0.998 / 0.999 | – | – |
| 352 B | 222.0 / 347.0 | 1.029 / 1.028 | 240.8 / 376.5 | 1.194 / 1.194 | – | – |
| 384 B | 229.2 / 357.8 | 1.025 / 1.021 | 254.2 / 385.4 | 1.169 / 1.169 | – | – |
| 448 B | 242.7 / 368.5 | 1.036 / 1.045 | 256.0 / 400.7 | 1.147 / 1.141 | – | – |
| 512 B | 316.3 / 470.5 † | **0.859 / 0.858** † | 296.8 / 447.7 † | 1.075 / 1.076 † | 129.9 / 200.0 | 1.070 / 1.077 |
| 640 B | 315.6 / 491.6 | 0.976 / 0.974 | 331.4 / 515.4 | 1.275 / 1.275 | – | – |
| 1200 B | 504.5 / 746.0 | 0.981 / 0.977 | 507.6 / 770.1 | 1.159 / 1.153 | 398.0 / 611.5 | 1.284 / 1.283 |
| 1350 B | 526.2 / 788.8 | 1.048 / 1.047 | 548.4 / 823.3 | 1.116 / 1.106 | 416.4 / 515.1 | 1.168 / 1.393 ‡ |
| 8 KB | 2083 / 3096 | 1.260 / 1.259 | 2091 / 3119 | 1.269 / 1.266 | 1150 / 1761 | 1.806 / 1.806 |
| 9 KB | 2278 / 3433 | 1.269 / 1.268 | 2338 / 3451 | 1.274 / 1.280 | 1286 / 1980 | 1.808 / 1.807 |
| 16 KB | 3909 / 5811 | 1.305 / 1.305 | 3970 / 5838 | 1.310 / 1.312 | 2285 / 3501 | 1.811 / 1.812 |

† Zen 5c is CPU 10 alone. On CPU 11 a slow first call left the shipped arm
timing one or two calls a sample, so that arm is discarded. With it, the seal's
ratio would read 0.823 and the open's 1.058.

‡ The two Zen 5 cores disagree: 1.399 on CPU 2 and 0.938 on CPU 3, where the
shipped kernel took 491 ns in every round, against 342 ns on CPU 2. The
control, VG's own crate, took 326 ns on CPU 3. The
cause is unknown, so the Zen 5 half of this row decides nothing.

### Other rows

The shipped tier's time, then the other tier's ratio with its range. The other
tier is ADX/BMI2 for RSA (`RIND_CPU_DISABLE_avx512ifma`) and AVX2 for the rest
(`RIND_CPU_DISABLE_avx512f`).

| Row | Zen 5 | Zen 5c | Zen 5 ratio | Zen 5c ratio | Dispatch |
|---|---:|---:|---:|---:|---|
| ML-KEM-768 key generation | 5.06 µs | 7.95 µs | 1.172 (1.169–1.174) | 1.141 (1.113–1.177) | keep, one gate with decapsulation |
| ML-KEM-1024 key generation | 7.81 µs | 11.89 µs | 1.238 (1.225–1.249) | 1.239 (1.202–1.270) | keep |
| ML-KEM-768 encapsulation | 4.52 µs | 6.50 µs | 1.184 (1.026–1.250) | 1.246 (1.122–1.392) | keep |
| ML-KEM-1024 encapsulation | 8.08 µs | 12.27 µs | 1.233 (1.217–1.267) | 1.231 (1.190–1.273) | keep |
| ML-KEM-768 decapsulation | 4.72 µs | 7.08 µs | 0.954 (0.929–0.971) | 0.967 (0.961–0.974) | keep, over 0.95 and key generation loses |
| SLH-DSA-SHAKE-128s sign | 95.48 ms | 148.71 ms | 2.176 (2.164–2.199) | 2.164 (2.159–2.188) | keep |
| SLH-DSA-SHAKE-128s verify | 149.22 µs | 230.07 µs | 1.631 (1.525–1.752) | 1.633 (1.556–1.736) | keep |
| SLH-DSA-SHAKE-128f sign | 4.63 ms | 7.21 ms | 2.158 (2.147–2.197) | 2.159 (2.147–2.182) | keep |
| SLH-DSA-SHAKE-128f verify | 368.58 µs | 585.76 µs | 1.817 (1.739–1.902) | 1.768 (1.720–1.853) | keep |
| SLH-DSA-SHAKE-256f sign | 15.39 ms | 24.05 ms | 2.080 (2.075–2.099) | 2.069 (2.062–2.103) | keep |
| SLH-DSA-SHAKE-256f verify | 546.94 µs | 851.01 µs | 1.810 (1.743–1.831) | 1.796 (1.756–1.887) | keep |
| RSA-2048 PKCS#1 sign | 146.86 µs | 229.49 µs | 2.171 (2.108–2.188) | 2.145 (2.128–2.162) | keep |
| RSA-2048 PKCS#1 verify | 5.24 µs | 8.56 µs | 1.511 (1.506–1.520) | 1.453 (1.436–1.461) | keep |
| RSA-3072 PKCS#1 sign | 444.80 µs | 703.57 µs | 2.444 (2.242–2.452) | 2.417 (2.403–2.428) | keep |
| RSA-3072 PKCS#1 verify | 10.74 µs | 17.60 µs | 1.846 (1.819–1.848) | 1.755 (1.740–1.764) | keep |
| RSA-4096 PKCS#1 sign | 917.02 µs | 1.46 ms | 2.249 (2.230–2.270) | 2.192 (2.157–2.204) | keep |
| RSA-4096 PKCS#1 verify | 18.39 µs | 30.38 µs | 1.858 (1.853–1.862) | 1.756 (1.739–1.779) | keep |
| Argon2id, 16 MiB, t=1, p=1 | 2.26 ms | 4.10 ms | 1.317 (1.208–1.398) | 1.252 (1.202–1.301) | keep |
| Argon2id, 64 MiB, t=3, p=4 | 50.32 ms | 67.33 ms | 1.033 (0.969–1.067) | 1.099 (1.045–1.138) | keep |

## Decisions

The quest changes a row's dispatch only if another tier takes 0.95 or less of
the shipped time at a caller-visible size on both core types.

| Row | Decision |
|---|---|
| AES-GCM, Zen 5 tuning against plain AVX-512 | Keep. AES-128 opens at 352 B and AES-128 and AES-192 opens at 448 B meet the bar and are left to the maintainer. Plain took up to 1.18 times as long elsewhere. |
| AES-GCM, against VAES AVX2 | Keep from 1200 B, where AVX2 took 1.05 to 1.42 times as long. AES-128 and AES-256 opens at 192 B, AES-192 and AES-256 seals at 384 B, and AES-192 seals at 640 B meet the bar and are left to the maintainer. |
| ChaCha20-Poly1305 seal | Keep. 512 B meets the bar and is left to the maintainer. 640 B misses it at 0.953, and AVX2 lost from 1200 B. |
| ChaCha20-Poly1305 open | Keep. AVX2 lost at every size from 352 B. |
| ChaCha20 | Keep. AVX2 lost at every size from 128 B but 512 B, a tie. |
| ML-KEM-768 key generation and decapsulation | Keep. AVX2 lost both. |
| ML-KEM-768 encapsulation, and the ML-KEM-1024 sampler | Keep. |
| 8-way Keccak in SLH-DSA | Keep. AVX2 took 1.52 to 1.73 times as long in the second capture. |
| RSA IFMA, signing and public operation | Keep. ADX took 1.45 to 2.44 times as long. |
| Argon2id | Keep. AVX2 won no row on both core types. |

## Load, frequency and noise

The reservation kept other work off the timed cores and their SMT siblings,
but not off the rest of the laptop, in either capture. In the first, CPU 2 ran
first, with a load average of
24 at the start and up to 37 during its pass. The other three passes ran at 4
to 9. The timed cores shared their L3 and the package's power limit with that
work.

| Capture, CPU | Core | Load average | MHz, median (range) | Control range, median | Widest control range |
|---|---|---:|---:|---:|---|
| First, 2 | Zen 5 | 8.0–36.6 | 4859 (4536–5237) | 2.1% | 20.7%, AES-192-GCM seal, 32 B |
| First, 3 | Zen 5 | 4.6–8.9 | 5158 (4319–5239) | 1.5% | 13.0%, AES-192-GCM seal, 192 B |
| First, 10 | Zen 5c | 4.4–8.2 | 3319 (2804–3326) | 1.4% | 23.6%, AES-256-GCM seal, 288 B |
| First, 11 | Zen 5c | 4.5–7.1 | 3319 (2890–3326) | 1.3% | 19.9%, AES-128-GCM seal, 128 B |
| Second, 2 | Zen 5 | 6.5–8.3 | 5168 (4595–5238) | 1.3% | 29.1%, AES-128-GCM seal, 640 B |
| Second, 3 | Zen 5 | 12.0–15.7 | 4955 (4471–5199) | 1.7% | 15.4%, AES-128-GCM seal, 32 B |
| Second, 10 | Zen 5c | 8.3–18.5 | 3320 (3044–3327) | 1.1% | 6.6%, AES-256-GCM seal, 32 B |
| Second, 11 | Zen 5c | 5.8–12.0 | 3319 (2783–3327) | 1.0% | 36.5%, AES-192-GCM seal, 448 B |

A control range is the highest minus the lowest of a row's five round medians,
over their median. In the first capture it passed 5% on 26 to 29 of about 154
rows on each CPU, and 10% on 3 to 6. In the second it passed 5% on 6 to 22 of
145, and 10% on up to 9. The shipped arm moved by up to 31.8% in the first
(AES-256-GCM seal, 288 B, CPU 10) and 35.3% in the second (AES-192-GCM open,
128 B, CPU 2). Within-round ratios moved less, since a round alternates its arms.
No round was discarded for a moving control.

Three weaknesses of the first capture:

- The number of calls in a sample was set from a single timing. Besides †, it
  left the ML-KEM key generation controls on all four CPUs and the 32 B
  AES-128-GCM open control on CPU 10 at one to three calls a sample. Those
  controls are left out of the table above. The second capture discards the
  first call and takes the least of three timings.
- CPU use is counted in 10 ms ticks and a typical round took 0.13 s, so one
  tick reads as about 0.07 CPU. Other work on the timed CPU had a median of
  0.10 CPU and a maximum of 0.55, which includes starting the harnesses.
- The timing script could run on the timed core's sibling, which was up to 0.85
  CPU busy in one round. The second capture kept it off that core, yet 22 of
  its 2,900 rounds still saw the sibling more than 0.3 CPU busy, and a few saw
  it fully busy. That work was not identified, and it slowed every arm of the
  AES-192-GCM seal at 448 B on CPU 11.

The TuneD profile was `throughput-performance` with the `performance` governor
and energy preference throughout. This laptop exposes no ACPI platform profile.

## Measurement

On 2026-12-23 and 2026-12-24 the laptop ran Linux 6.12.0-264.22.1.el10_3 on a Ryzen AI 9 HX
470: four Zen 5 cores and eight Zen 5c cores, each type with its own L3.
The harnesses are `rind-bench`'s, built by rustc 1.100.1 with
`RUSTFLAGS='--cfg rind_cpu_disable'` for every tier, with extra message sizes
added to the benchmark's row list and a 5-byte AAD throughout.

`admin/bench-report`'s reservation held two whole cores of each type, CPUs
2–3 with 14–15 and 10–11 with 22–23. Each pass pinned one logical CPU, in the
order 2, 10, 3, 11. For each row, five rounds each started a fresh process
for the shipped tier, every other tier and the control. After four warmup
samples a process, a round took 12 samples of about 2 ms from each, reversing
the order every sample. A round's time is the median of its samples.

The control is the aws-lc-rs row, or VG's direct call for bare ChaCha20 and
the RustCrypto crate for SLH-DSA and Argon2id.

On 2026-12-21, untimed GDB runs of every rind row and tier on CPUs 2 and 10,
408 launches each, checked which kernel each reached at the first commit. The
same check at the second covered every row it timed.
RSA signing reached `crt_vg` and never `crt_vg512`. The P-256 IFMA routines
use 512-bit registers only to clear them, so they were not timed.

## CPUID

| Leaf | Zen 5 (CPUs 2, 3) | Zen 5c (CPUs 10, 11) |
|---|---|---|
| 1, EAX | `0x00b20f40` (family 1Ah, model 24h) | the same |
| 8000_001A, EAX | `0x00000006` | the same |
| 8000_0026 level 0, EBX bits 31–28 | 0 | 1 |

Leaf 8000_001A holds AMD's performance-optimization bits. Bits 1 and 2 are set
here and bit 3 is clear. Whether the leaf tells the datapath width apart needs
the same reading from `fedora`'s Ryzen 9 9950X, which the repository does not
record. **That comparison is outstanding.** Until then, only the family 1Ah
model number is known to separate this part (24h) from the desktop's (44h).
