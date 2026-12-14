<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://rind.kixel.me/wordmark.svg">
    <img width="160" src="https://rind.kixel.me/wordmark-light.svg" alt="rind">
  </picture>
</p>

<p align="center">
  <strong>Optimized crypto. Proven in Lean.</strong><br>
  Rind pairs fast Rust cryptography with machine-checked proofs, from the API down to assembly.
</p>

<p align="center">
  <a href="https://rind.kixel.me">Website</a> ·
  <a href="https://rind.kixel.me/verified">Proofs by CPU</a> ·
  <a href="https://rind.kixel.me/#benchmarks">Benchmarks</a> ·
  <a href="#use-rind">Use Rind</a> ·
  <a href="https://docs.rs/rind/">API docs</a> ·
  <a href="https://crates.io/crates/rind">crates.io</a>
</p>

## What does Lean prove?

Flip one bit in a valid AES-GCM authentication tag. Rind rejects the message
and **zeros the plaintext** before returning. How do we know that happens
every time?

The [`aes_gcm_open` theorem][theorem] covers every input to Rind’s
`open_in_place` for AES-GCM under its stated assumptions.

| Input | What Rind does |
| --- | --- |
| Invalid length | Returns an error without panicking |
| Valid length, wrong tag | Returns an error and zeros the message buffer |
| Valid length, correct tag | Returns the exact plaintext specified by AES-GCM |

[Charon and Aeneas][proofs] translate Rind’s Rust into [Lean][lean].
Lean checks that the code matches the specification for **every input**
covered by the proof. We also check that the assembly we ship matches
the proven instructions byte for byte.

Here’s what the assembly proofs cover for specific x86-64 routines.

- **[Constant time][ct-proof]** · Changing the AES-GCM key leaves branches and memory addresses unchanged.
- **[Memory safety][bounds-proof]** · AES-GCM reads and writes only within the allowed memory regions.
- **[Zeroing][wipe-proof]** · ML-KEM-768 clears its scratch space and temporary registers before returning.

[Browse proofs by operation and CPU][coverage] · [Check the assumptions][trust] · [Run the proofs][proofs]

## Benchmarks

<!-- comparison: `admin/bench-report render` writes this table -->
Across TLS 1.3 primitives, Rind is **41% faster than aws-lc-rs** and **121% faster than OpenSSL**.

Geometric mean of throughput ratios across 204 matched cases on 6 CPUs. Only cases every library ran count toward the overall result.

Each row compares time to Rind on matching inputs. Lower is better.

| Algorithm | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| TLS 1.3 overall | 1.00× ◐ | 1.41× ◐ | 2.21× | 1.45× | 1.63× ◐ | 2.32× | 6.59× ◐ |
| **Record protection** | | | | | | | |
| AES-128-GCM | 1.00× ✓ | 1.63× | 1.92× | 1.62× | 1.90× | 3.09× | 14.38× |
| AES-256-GCM | 1.00× ✓ | 1.60× | 1.83× | 1.55× | 1.89× | 3.08× | 17.21× |
| ChaCha20-Poly1305 | 1.00× ✓ | 1.22× | 1.50× | 1.18× | 2.14× | 4.03× | 3.04× ✓ |
| **Key exchange** | | | | | | | |
| X25519 | 1.00× ✓ | 1.17× ◐ | 2.19× | 2.00× | 1.13× ◐ | 2.16× | 2.73× ✓ |
| X448 | 1.00× | - | 0.95× | - | - | 1.27× | - |
| ECDH P-256 | 1.00× ✓ | 1.17× | 1.96× | 1.27× | 1.25× | 5.83× | 6.83× ✓ |
| ECDH P-384 | 1.00× ✓ | 1.18× | 4.35× | 4.07× | 1.17× | 5.19× | - |
| ECDH P-521 | 1.00× ✓ | 1.08× | 3.32× | - | - | 2.63× | - |
| ML-KEM-768 | 1.00× ✓ | 1.85× | 3.95× | - | 1.38× | 8.95× | 2.98× |
| ML-KEM-1024 | 1.00× ✓ | 1.73× | - | - | - | - | 2.77× |
| ML-KEM-512 | 1.00× ✓ | 1.54× | - | - | - | - | 2.58× |
| **Signatures and certificates** | | | | | | | |
| Ed25519 | 1.00× ✓ | 1.33× ◐ | 3.75× | 2.32× | 1.25× ◐ | 1.93× | 4.59× ✓ |
| ECDSA P-256 | 1.00× ✓ | 1.42× | 1.99× | 1.50× | 1.39× | 5.79× | 16.71× ✓ |
| ECDSA P-384 | 1.00× ✓ | 1.69× | 5.32× | 6.04× | 1.52× | 5.29× | - |
| ECDSA P-521 | 1.00× ✓ | 1.59× | 4.17× | - | - | 2.27× | - |
| RSA-PSS | 1.00× ◐ | 1.29× | 1.66× | 1.58× | 1.90× | 5.11× | 23.81× ✓ |
| RSA PKCS#1 v1.5 | 1.00× ◐ | 1.30× | 1.67× | 1.59× | 1.93× | 4.76× | - |
| ECDSA key loading | 1.00× ✓ | 1.65× | 5.22× | 4.52× | - | 14.87× | - |
| RSA key loading | 1.00× ◐ | - | - | - | - | - | - |
| **Post-quantum signatures** | | | | | | | |
| ML-DSA-44 | 1.00× ✓ | 1.82× | 7.65× | - | - | 8.11× | 2.73× |
| ML-DSA-65 | 1.00× ✓ | 2.00× | 8.30× | - | - | 8.68× | 3.21× |
| ML-DSA-87 | 1.00× ✓ | 2.20× | 8.44× | - | - | 8.72× | 3.55× |
| SLH-DSA (draft) | 1.00× ✓ | - | 3.22× | - | - | 2.56× | - |
| **Hashes and key derivation** | | | | | | | |
| SHA-256 | 1.00× ✓ | 1.24× | 1.78× | 1.16× | 1.10× | 1.08× | 5.69× ✓ |
| SHA-512 | 1.00× ✓ | 1.26× ◐ | 1.43× | 1.24× | 1.69× | 1.18× | 1.70× ✓ |
| HMAC | 1.00× ✓ | 1.43× | 4.90× | 1.29× | 1.52× | 1.23× | 2.53× ◐ |
| HKDF | 1.00× ✓ | 1.70× | 7.21× | 1.36× | - | 1.18× | 3.00× ◐ |
| **Encrypted ClientHello and QUIC** | | | | | | | |
| HPKE for ECH | 1.00× | 1.65× | - | - | - | 2.56× | 6.81× |
| QUIC headers | 1.00× ✓ | 1.42× | - | 1.54× | - | - | - |
| **TLS 1.3 with rustls** | | | | | | | |
| X25519MLKEM768 | 1.00× | 1.54× | 3.03× | - | 1.30× | - | - |
| Handshakes | 1.00× | 1.45× | 2.80× | 1.63× | 1.36× | - | - |
| Resumption | 1.00× | 1.89× | 4.88× | 2.09× | 1.19× | - | - |
| Transfers | 1.00× | 1.22× | 1.31× | 1.25× | 1.59× | - | - |
| Records | 1.00× | 1.18× | 2.33× | 1.15× | 1.51× | - | - |
| **Other algorithms** | | | | | | | |
| XChaCha20-Poly1305 | 1.00× ✓ | 1.19× | - | - | 1.86× | 3.12× | 2.64× ◐ |
| SHA-3 | 1.00× ✓ | 1.05× | 1.30× | - | - | 1.19× | 1.12× |
| X-Wing | 1.00× ✓ | - | - | - | - | 5.07× | 3.68× |
| Blind RSA | 1.00× | - | - | - | - | 5.38× | - |
| OPRF / VOPRF | 1.00× ◐ | - | - | - | - | 2.64× | - |
| ECVRF | 1.00× ◐ | - | - | - | - | 3.00× | - |
| SPAKE2+ | 1.00× | - | - | - | - | 5.44× | - |
| Argon2id | 1.00× | - | 2.06× | - | - | 1.65× | - |
| Without a DIT guard | 1.00× ◐ | - | - | - | - | - | - |

✓ means fully proven, ? proven under an assumption, and ◐ partly proven.

Expand a CPU for median times. **Bold** marks the fastest time. A dash means no measurement.

<details>
<summary>AMD Ryzen 9 5900XT · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **24 ns** ✓ | 80 ns | 127 ns | 62 ns | 76 ns | 129 ns | 310 ns |
| AES-128-GCM seal, 1350 B | **176 ns** ✓ | 308 ns | 342 ns | 204 ns | 325 ns | 546 ns | 4.11 µs |
| AES-128-GCM seal, 16 KB | **1.42 µs** ✓ | 2.75 µs | 2.79 µs | 1.44 µs | 2.73 µs | 5.05 µs | 46.91 µs |
| AES-128-GCM open, 32 B | **52 ns** ✓ | 103 ns | 144 ns | 89 ns | 101 ns | 157 ns | 348 ns |
| AES-128-GCM open, 1350 B | **181 ns** ✓ | 327 ns | 360 ns | 213 ns | 344 ns | 575 ns | 4.15 µs |
| AES-128-GCM open, 16 KB | **1.42 µs** ✓ | 2.76 µs | 2.81 µs | 1.45 µs | 2.72 µs | 5.16 µs | 47.42 µs |
| AES-256-GCM seal, 32 B | **26 ns** ✓ | 85 ns | 132 ns | 62 ns | 80 ns | 159 ns | 437 ns |
| AES-256-GCM seal, 1350 B | **194 ns** ✓ | 333 ns | 366 ns | 225 ns | 365 ns | 627 ns | 6.95 µs |
| AES-256-GCM seal, 16 KB | **1.61 µs** ✓ | 2.95 µs | 2.99 µs | 1.63 µs | 3.18 µs | 5.29 µs | 80.23 µs |
| AES-256-GCM open, 32 B | **57 ns** ✓ | 107 ns | 145 ns | 90 ns | 104 ns | 190 ns | 476 ns |
| AES-256-GCM open, 1350 B | **198 ns** ✓ | 352 ns | 383 ns | 232 ns | 380 ns | 648 ns | 7.14 µs |
| AES-256-GCM open, 16 KB | **1.58 µs** ✓ | 2.97 µs | 3.02 µs | 1.61 µs | 3.13 µs | 5.36 µs | 82.10 µs |
| ChaCha20-Poly1305 seal, 32 B | **116 ns** ✓ | 133 ns | 279 ns | 120 ns | 234 ns | 1.28 µs | 225 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **563 ns** ✓ | 568 ns | 800 ns | 565 ns | 1.16 µs | 2.09 µs | 2.49 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | 4.91 µs ✓ | **4.89 µs** | 5.44 µs | 4.90 µs | 10.51 µs | 10.33 µs | 27.86 µs ✓ |
| X25519 | 25.38 µs ✓ | 25.69 µs ◐ | 51.20 µs | 47.78 µs | **25.21 µs** ◐ | 52.27 µs | 66.62 µs ✓ |
| X448 | **270.09 µs** | - | 288.12 µs | - | - | 351.66 µs | - |
| P-256 ECDH | **38.99 µs** ✓ | 43.83 µs | 73.41 µs | 44.69 µs | 44.78 µs | 281.89 µs | 262.16 µs ✓ |
| P-384 ECDH | **133.14 µs** ✓ | 155.71 µs | 484.50 µs | 605.47 µs | 145.98 µs | 842.87 µs | - |
| P-521 ECDH | **235.32 µs** ✓ | 251.12 µs | 415.74 µs | - | - | 590.29 µs | - |
| ML-KEM-768 key generation | **6.85 µs** ✓ | 9.76 µs | 27.70 µs | - | 9.14 µs | 62.03 µs | 18.40 µs |
| ML-KEM-768 encapsulate | **6.15 µs** ✓ | 10.00 µs | 29.31 µs | - | 10.89 µs | 72.12 µs | 16.19 µs |
| ML-KEM-768 decapsulate | **5.62 µs** ✓ | 11.97 µs | 23.83 µs | - | 7.78 µs | 93.72 µs | 16.94 µs |
| ML-KEM-1024 key generation | **11.10 µs** ✓ | 13.46 µs | - | - | - | - | 25.17 µs |
| ML-KEM-1024 encapsulate | **11.67 µs** ✓ | 14.10 µs | - | - | - | - | 21.92 µs |
| ML-KEM-1024 decapsulate | **7.45 µs** ✓ | 16.68 µs | - | - | - | - | 24.56 µs |
| ML-KEM-512 key generation | **4.78 µs** ✓ | 6.02 µs | - | - | - | - | 13.70 µs |
| ML-KEM-512 encapsulate | **5.33 µs** ✓ | 6.49 µs | - | - | - | - | 11.89 µs |
| ML-KEM-512 decapsulate | **4.66 µs** ✓ | 7.85 µs | - | - | - | - | 12.82 µs |
| Ed25519 sign | **6.05 µs** ✓ | 6.42 µs ◐ | 24.68 µs | 18.34 µs | 6.18 µs ◐ | 14.12 µs | 43.25 µs ✓ |
| Ed25519 verify | **21.11 µs** ✓ | 28.75 µs ◐ | 82.97 µs | 36.77 µs | 26.51 µs ◐ | 27.12 µs | 56.84 µs ✓ |
| P-256 ECDSA sign | **8.99 µs** ✓ | 12.77 µs | 17.76 µs | 13.65 µs | 11.20 µs | 69.53 µs | 261.94 µs ✓ |
| P-256 ECDSA verify | **33.35 µs** ✓ | 40.78 µs | - | 41.77 µs | 42.86 µs | 230.68 µs | 510.58 µs ✓ |
| P-256 ECDSA verify, DER signature | **33.36 µs** ✓ | 40.46 µs | 60.55 µs | 41.53 µs | - | 230.70 µs | - |
| P-384 ECDSA sign | **26.15 µs** ✓ | 68.54 µs | 161.58 µs | 328.76 µs | 42.59 µs | 206.47 µs | - |
| P-384 ECDSA verify | **120.68 µs** ✓ | 162.33 µs | - | 594.17 µs | 144.64 µs | 714.13 µs | - |
| P-384 ECDSA verify, DER signature | **120.84 µs** ✓ | 161.35 µs | 398.97 µs | 591.74 µs | - | 714.60 µs | - |
| P-521 ECDSA sign | **57.44 µs** ✓ | 133.80 µs | 199.90 µs | - | - | 144.61 µs | - |
| P-521 ECDSA verify | **202.90 µs** ✓ | 275.36 µs | - | - | - | 470.14 µs | - |
| P-521 ECDSA verify, DER signature | **202.69 µs** ✓ | 274.80 µs | 406.47 µs | - | - | 469.99 µs | - |
| RSA-2048 PSS sign | 460.42 µs ✓ | 457.05 µs | 462.26 µs | 454.52 µs | **440.23 µs** | 1.88 ms | 5.23 ms ✓ |
| RSA-2048 PSS verify | **11.79 µs** ✓ | 15.01 µs | 23.44 µs | 17.14 µs | 19.43 µs | 59.18 µs | 306.73 µs ✓ |
| RSA-2048 PKCS#1 sign | **424.06 µs** ✓ | 455.98 µs | 459.27 µs | 451.75 µs | 438.42 µs | 1.88 ms | - |
| RSA-2048 PKCS#1 verify | **11.40 µs** ✓ | 14.59 µs | 22.36 µs | 16.48 µs | 18.96 µs | 50.42 µs | - |
| P-256 ECDSA key load, PKCS#8 | **6.10 µs** ✓ | 8.16 µs | 36.96 µs | 9.36 µs | - | 126.73 µs | - |
| P-256 ECDSA key load, SEC 1 | **6.07 µs** ✓ | 8.11 µs | 9.97 µs | - | - | 126.56 µs | - |
| P-384 ECDSA key load, PKCS#8 | **20.75 µs** ✓ | 43.42 µs | 170.47 µs | 304.44 µs | - | 367.22 µs | - |
| P-384 ECDSA key load, SEC 1 | **20.73 µs** ✓ | 43.51 µs | 116.30 µs | - | - | 362.67 µs | - |
| RSA-2048 public key load, SPKI | 1.01 µs ✓ | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 9.75 µs ✓ | - | - | - | - | - | - |
| ML-DSA-44 key generation | **18.16 µs** ✓ | 21.07 µs | 80.59 µs | - | - | 170.05 µs | 26.08 µs |
| ML-DSA-44 sign | **38.52 µs** ✓ | 67.54 µs | 441.49 µs | - | - | 437.18 µs | 73.51 µs |
| ML-DSA-44 verify | **5.54 µs** ✓ | 19.50 µs | 91.50 µs | - | - | 79.81 µs | 30.04 µs |
| ML-DSA-44 load and verify | **16.87 µs** ✓ | 20.02 µs | 96.36 µs | - | - | 129.17 µs | 29.96 µs |
| ML-DSA-65 key generation | **30.08 µs** ✓ | 35.67 µs | 140.63 µs | - | - | 270.62 µs | 47.83 µs |
| ML-DSA-65 sign | **58.51 µs** ✓ | 98.20 µs | 701.98 µs | - | - | 938.80 µs | 116.71 µs |
| ML-DSA-65 verify | **6.53 µs** ✓ | 31.81 µs | 140.92 µs | - | - | 113.36 µs | 50.89 µs |
| ML-DSA-65 load and verify | **27.31 µs** ✓ | 32.00 µs | 147.27 µs | - | - | 198.80 µs | 50.91 µs |
| ML-DSA-87 key generation | **47.42 µs** ✓ | 55.34 µs | 201.24 µs | - | - | 419.86 µs | 77.69 µs |
| ML-DSA-87 sign | **59.25 µs** ✓ | 123.25 µs | 829.83 µs | - | - | 878.12 µs | 152.52 µs |
| ML-DSA-87 verify | **8.48 µs** ✓ | 49.72 µs | 219.92 µs | - | - | 166.55 µs | 83.57 µs |
| ML-DSA-87 load and verify | **42.62 µs** ✓ | 49.90 µs | 227.04 µs | - | - | 306.22 µs | 81.59 µs |
| SLH-DSA-SHA2-128s key generation | **8.11 ms** ✓ | - | 30.13 ms | - | - | 17.72 ms | - |
| SLH-DSA-SHA2-128s sign | **62.00 ms** ✓ | - | 228.26 ms | - | - | 137.75 ms | - |
| SLH-DSA-SHA2-128s verify | **65.80 µs** ✓ | - | 217.08 µs | - | - | 138.28 µs | - |
| SLH-DSA-SHA2-128f key generation | **126.91 µs** ✓ | - | 474.24 µs | - | - | 344.24 µs | - |
| SLH-DSA-SHA2-128f sign | **2.97 ms** ✓ | - | 10.84 ms | - | - | 6.64 ms | - |
| SLH-DSA-SHA2-128f verify | **186.49 µs** ✓ | - | 648.60 µs | - | - | 408.07 µs | - |
| SLH-DSA-SHAKE-128f key generation | **486.98 µs** ✓ | - | 1.24 ms | - | - | 1.45 ms | - |
| SLH-DSA-SHAKE-128f sign | **11.34 ms** ✓ | - | 28.84 ms | - | - | 33.93 ms | - |
| SLH-DSA-SHAKE-128f verify | **771.89 µs** ✓ | - | 1.73 ms | - | - | 2.04 ms | - |
| SHA-256, 64 B | **63 ns** ✓ | 101 ns | 246 ns | 87 ns | 67 ns | 71 ns | 374 ns ✓ |
| SHA-256, 1350 B | **606 ns** ✓ | 653 ns | 799 ns | 646 ns | 624 ns | 633 ns | 3.81 µs ✓ |
| SHA-256, 16 KB | **7.09 µs** ✓ | 7.15 µs | 7.28 µs | 7.13 µs | 7.10 µs | 7.12 µs | 44.36 µs ✓ |
| SHA-512, 64 B | **148 ns** ✓ | 226 ns | 338 ns | 207 ns | 191 ns | 195 ns | 254 ns ✓ |
| SHA-512, 1350 B | **1.31 µs** ✓ | 1.89 µs | 1.52 µs | 1.88 µs | 1.86 µs | 1.77 µs | 2.59 µs ✓ |
| SHA-512, 16 KB | **14.94 µs** ✓ | 21.54 µs | 15.49 µs | 21.49 µs | 21.47 µs | 20.08 µs | 29.82 µs ✓ |
| HMAC-SHA256, 64 B | **144 ns** ✓ | 280 ns | 2.66 µs | 231 ns | 189 ns | 188 ns | 881 ns ✓ |
| HMAC-SHA256, 1350 B | **695 ns** ✓ | 836 ns | 3.20 µs | 790 ns | 740 ns | 748 ns | 4.35 µs ✓ |
| HMAC-SHA384, 64 B | **531 ns** ✓ | 836 ns | 3.14 µs | 779 ns | 754 ns | 752 ns | 962 ns |
| HMAC-SHA384, 1350 B | **1.70 µs** ✓ | 2.49 µs | 4.29 µs | 2.43 µs | 2.41 µs | 2.32 µs | 3.26 µs |
| HMAC-SHA512, 64 B | **526 ns** ✓ | 844 ns | 3.08 µs | 791 ns | 733 ns | 769 ns | 945 ns |
| HMAC-SHA512, 1350 B | **1.70 µs** ✓ | 2.52 µs | 4.29 µs | 2.44 µs | 2.40 µs | 2.33 µs | 3.26 µs |
| HKDF-SHA256 extract and expand | **278 ns** ✓ | 395 ns | 2.92 µs | 428 ns | - | 339 ns | 1.46 µs ✓ |
| HKDF-SHA256 expand | **100 ns** ✓ | 190 ns | 2.16 µs | 151 ns | - | 120 ns | 741 ns ✓ |
| HKDF-SHA384 extract and expand | **1.11 µs** ✓ | 1.59 µs | 3.87 µs | 1.57 µs | - | 1.49 µs | 1.92 µs |
| HKDF-SHA384 expand | **320 ns** ✓ | 799 ns | 2.65 µs | 425 ns | - | 400 ns | 979 ns |
| HKDF-SHA512 extract and expand | **1.09 µs** ✓ | 1.57 µs | 3.82 µs | 1.57 µs | - | 1.48 µs | 1.96 µs |
| HKDF-SHA512 expand | **303 ns** ✓ | 784 ns | 2.60 µs | 425 ns | - | 389 ns | 993 ns |
| HPKE X25519 sender setup | **26.73 µs** | 28.75 µs | - | - | - | 67.28 µs | 77.90 µs |
| HPKE X25519 recipient setup | **21.01 µs** | 28.49 µs | - | - | - | 54.73 µs | 74.00 µs |
| HPKE AES-128-GCM seal, 1350 B | **198 ns** | 481 ns | - | - | - | 580 ns | 4.23 µs |
| HPKE AES-128-GCM open, 1350 B | **242 ns** | 517 ns | - | - | - | 652 ns | 4.34 µs |
| AES-128 header protection | **5 ns** ✓ | 8 ns | - | 9 ns | - | - | - |
| AES-256 header protection | **6 ns** ✓ | 10 ns | - | 11 ns | - | - | - |
| ChaCha20 header protection | 83 ns ✓ | 87 ns | - | **83 ns** | - | - | - |
| full handshake, X25519MLKEM768 | **218.72 µs** | 322.76 µs | 686.47 µs | - | 263.42 µs | - | - |
| full handshake, X25519 | **191.15 µs** | 278.53 µs | 585.21 µs | 304.72 µs | 227.04 µs | - | - |
| full handshake, P-256 | **219.21 µs** | 317.12 µs | 640.37 µs | 299.09 µs | 267.17 µs | - | - |
| full handshake, Ed25519 certificate | **164.44 µs** | 229.76 µs | 659.11 µs | 295.24 µs | 176.26 µs | - | - |
| full handshake, RSA-2048 certificate | **546.99 µs** | 652.82 µs | 932.59 µs | 673.66 µs | 584.05 µs | - | - |
| resumed handshake, X25519 | **76.82 µs** | 138.15 µs | 384.75 µs | 163.25 µs | 80.68 µs | - | - |
| 1 MB transfer, AES-128-GCM | **280.83 µs** | 451.03 µs | 489.89 µs | 285.31 µs | 448.80 µs | - | - |
| 1 MB transfer, AES-256-GCM | **298.77 µs** | 482.87 µs | 519.18 µs | 302.13 µs | 500.88 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **716.50 µs** | 721.82 µs | 834.34 µs | 717.69 µs | 1.47 ms | - | - |
| one record, AES-128-GCM, 64 B | **300 ns** | 401 ns | 942 ns | 345 ns | 396 ns | - | - |
| one record, AES-128-GCM, 256 B | **345 ns** | 492 ns | 1.02 µs | 396 ns | 434 ns | - | - |
| one record, AES-128-GCM, 1 KB | **529 ns** | 786 ns | 1.37 µs | 588 ns | 736 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | **432 ns** | 457 ns | 1.33 µs | 435 ns | 679 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **555 ns** | 582 ns | 1.57 µs | 563 ns | 1.14 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.12 µs** | 1.17 µs | 2.02 µs | 1.13 µs | 2.01 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **238 ns** ✓ | 266 ns | - | - | 361 ns | 1.40 µs | 348 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **685 ns** ✓ | 716 ns | - | - | 1.28 µs | 2.24 µs | 2.60 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **5.02 µs** ✓ | 5.06 µs | - | - | 10.60 µs | 10.59 µs | 27.64 µs ◐ |
| SHA3-256, 64 B | **250 ns** ✓ | 291 ns | 440 ns | - | - | 293 ns | 291 ns |
| SHA3-256, 1350 B | **2.24 µs** ✓ | 2.26 µs | 2.43 µs | - | - | 2.76 µs | 2.64 µs |
| SHA3-256, 16 KB | 26.69 µs ✓ | **26.54 µs** | 27.29 µs | - | - | 33.18 µs | 31.64 µs |
| SHA3-512, 64 B | **249 ns** ✓ | 291 ns | 444 ns | - | - | 296 ns | 288 ns |
| SHA3-512, 1350 B | **4.19 µs** ✓ | 4.22 µs | 4.36 µs | - | - | 5.20 µs | 5.15 µs |
| SHA3-512, 16 KB | 49.63 µs ✓ | 50.13 µs | **48.48 µs** | - | - | 62.16 µs | 61.95 µs |
| X-Wing key generation | **13.09 µs** ✓ | - | - | - | - | 76.17 µs | 53.85 µs |
| X-Wing encapsulate | **31.74 µs** ✓ | - | - | - | - | 124.94 µs | 83.97 µs |
| X-Wing decapsulate | **25.39 µs** ✓ | - | - | - | - | 206.25 µs | 102.24 µs |
| Blind RSA-2048 blind | **57.67 µs** | - | - | - | - | 429.80 µs | - |
| Blind RSA-2048 sign | **421.23 µs** | - | - | - | - | 1.88 ms | - |
| Blind RSA-2048 finalize | **11.81 µs** | - | - | - | - | 58.56 µs | - |
| Blind RSA-2048 verify | **11.47 µs** | - | - | - | - | 52.09 µs | - |
| OPRF ristretto255 blind | **30.75 µs** | - | - | - | - | 37.06 µs | - |
| OPRF ristretto255 evaluate | **22.94 µs** | - | - | - | - | 30.81 µs | - |
| OPRF ristretto255 finalize | **24.60 µs** | - | - | - | - | 41.03 µs | - |
| VOPRF P-384 blind | **139.61 µs** ✓ | - | - | - | - | 776.67 µs | - |
| VOPRF P-384 evaluate | **495.76 µs** ✓ | - | - | - | - | 3.39 ms | - |
| VOPRF P-384 finalize | **655.82 µs** ✓ | - | - | - | - | 4.73 ms | - |
| ECVRF edwards25519 prove | **68.59 µs** | - | - | - | - | 104.23 µs | - |
| ECVRF edwards25519 verify | **73.37 µs** ✓ | - | - | - | - | 114.80 µs | - |
| ECVRF P-256 prove | **89.79 µs** ✓ | - | - | - | - | 577.41 µs | - |
| ECVRF P-256 verify | **95.40 µs** ✓ | - | - | - | - | 741.65 µs | - |
| SPAKE2+ P-256 prover share | **24.31 µs** | - | - | - | - | 428.54 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **112.00 µs** | - | - | - | - | 1.08 ms | - |
| SPAKE2+ P-256 prover confirmation and key | **87.84 µs** | - | - | - | - | 647.48 µs | - |
| SPAKE2+ P-256 verifier key | **51 ns** | - | - | - | - | 68 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.96 ms** | - | 6.13 ms | - | - | 4.52 ms | - |
| Argon2id 64 MiB t=3 p=4 | **78.19 ms** | - | 131.39 ms | - | - | 107.66 ms | - |

</details>

<details>
<summary>Intel Core Ultra 7 270K Plus · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **12 ns** ✓ | 39 ns | 57 ns | 44 ns | 57 ns | 84 ns | 172 ns |
| AES-128-GCM seal, 1350 B | **93 ns** ✓ | 152 ns | 168 ns | 120 ns | 228 ns | 332 ns | 2.00 µs |
| AES-128-GCM seal, 16 KB | **777 ns** ✓ | 1.34 µs | 1.35 µs | 800 ns | 2.06 µs | 3.21 µs | 22.32 µs |
| AES-128-GCM open, 32 B | **31 ns** ✓ | 49 ns | 74 ns | 60 ns | 67 ns | 100 ns | 205 ns |
| AES-128-GCM open, 1350 B | **107 ns** ✓ | 158 ns | 171 ns | 128 ns | 191 ns | 356 ns | 2.04 µs |
| AES-128-GCM open, 16 KB | **777 ns** ✓ | 1.25 µs | 1.31 µs | 794 ns | 1.38 µs | 3.22 µs | 22.40 µs |
| AES-256-GCM seal, 32 B | **14 ns** ✓ | 42 ns | 60 ns | 45 ns | 59 ns | 97 ns | 228 ns |
| AES-256-GCM seal, 1350 B | **107 ns** ✓ | 177 ns | 190 ns | 140 ns | 266 ns | 375 ns | 2.88 µs |
| AES-256-GCM seal, 16 KB | **935 ns** ✓ | 1.58 µs | 1.61 µs | 961 ns | 2.46 µs | 3.40 µs | 33.16 µs |
| AES-256-GCM open, 32 B | **33 ns** ✓ | 53 ns | 75 ns | 60 ns | 70 ns | 116 ns | 269 ns |
| AES-256-GCM open, 1350 B | **115 ns** ✓ | 179 ns | 200 ns | 135 ns | 216 ns | 403 ns | 2.94 µs |
| AES-256-GCM open, 16 KB | **886 ns** ✓ | 1.54 µs | 1.59 µs | 901 ns | 1.70 µs | 3.42 µs | 33.09 µs |
| ChaCha20-Poly1305 seal, 32 B | **95 ns** ✓ | 101 ns | 180 ns | 97 ns | 187 ns | 1.08 µs | 160 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | 452 ns ✓ | 455 ns | 594 ns | **450 ns** | 916 ns | 1.70 µs | 1.78 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **4.09 µs** ✓ | 4.21 µs | 4.42 µs | 4.21 µs | 8.42 µs | 8.21 µs | 19.94 µs ✓ |
| X25519 | **16.59 µs** ✓ | 19.67 µs ◐ | 34.14 µs | 35.47 µs | 18.51 µs ◐ | 35.54 µs | 43.06 µs ✓ |
| X448 | 188.42 µs | - | **178.96 µs** | - | - | 228.48 µs | - |
| P-256 ECDH | **27.94 µs** ✓ | 32.52 µs | 53.16 µs | 34.19 µs | 33.55 µs | 126.55 µs | 172.75 µs ✓ |
| P-384 ECDH | **94.48 µs** ✓ | 111.83 µs | 266.59 µs | 371.40 µs | 112.80 µs | 429.87 µs | - |
| P-521 ECDH | **159.23 µs** ✓ | 172.83 µs | 278.65 µs | - | - | 400.37 µs | - |
| ML-KEM-768 key generation | **5.04 µs** ✓ | 8.40 µs | 20.23 µs | - | 7.58 µs | 40.55 µs | 15.19 µs |
| ML-KEM-768 encapsulate | **4.50 µs** ✓ | 8.74 µs | 19.22 µs | - | 9.17 µs | 42.11 µs | 13.21 µs |
| ML-KEM-768 decapsulate | **3.82 µs** ✓ | 8.94 µs | 16.43 µs | - | 6.71 µs | 54.65 µs | 13.79 µs |
| ML-KEM-1024 key generation | **8.34 µs** ✓ | 11.29 µs | - | - | - | - | 21.30 µs |
| ML-KEM-1024 encapsulate | **8.46 µs** ✓ | 11.89 µs | - | - | - | - | 18.02 µs |
| ML-KEM-1024 decapsulate | **5.09 µs** ✓ | 12.48 µs | - | - | - | - | 19.10 µs |
| ML-KEM-512 key generation | **3.45 µs** ✓ | 5.79 µs | - | - | - | - | 11.52 µs |
| ML-KEM-512 encapsulate | **3.86 µs** ✓ | 6.27 µs | - | - | - | - | 9.90 µs |
| ML-KEM-512 decapsulate | **3.24 µs** ✓ | 6.00 µs | - | - | - | - | 10.30 µs |
| Ed25519 sign | **4.31 µs** ✓ | 4.56 µs ◐ | 13.80 µs | 13.32 µs | 4.42 µs ◐ | 9.47 µs | 29.04 µs ✓ |
| Ed25519 verify | **13.78 µs** ✓ | 21.82 µs ◐ | 45.26 µs | 26.51 µs | 19.58 µs ◐ | 22.00 µs | 43.56 µs ✓ |
| P-256 ECDSA sign | **6.38 µs** ✓ | 12.53 µs | 14.41 µs | 12.35 µs | 8.88 µs | 31.73 µs | 111.32 µs ✓ |
| P-256 ECDSA verify | **24.65 µs** ✓ | 30.28 µs | - | 33.88 µs | 33.16 µs | 104.72 µs | 270.85 µs ✓ |
| P-256 ECDSA verify, DER signature | **24.64 µs** ✓ | 30.18 µs | 46.33 µs | 33.69 µs | - | 105.60 µs | - |
| P-384 ECDSA sign | **18.78 µs** ✓ | 47.02 µs | 90.58 µs | 201.20 µs | 32.60 µs | 98.87 µs | - |
| P-384 ECDSA verify | **89.11 µs** ✓ | 115.95 µs | - | 360.52 µs | 111.97 µs | 370.88 µs | - |
| P-384 ECDSA verify, DER signature | **89.33 µs** ✓ | 116.12 µs | 219.67 µs | 361.93 µs | - | 368.20 µs | - |
| P-521 ECDSA sign | **40.18 µs** ✓ | 90.59 µs | 130.64 µs | - | - | 88.01 µs | - |
| P-521 ECDSA verify | **146.31 µs** ✓ | 187.45 µs | - | - | - | 329.65 µs | - |
| P-521 ECDSA verify, DER signature | **148.81 µs** ✓ | 189.22 µs | 267.04 µs | - | - | 328.62 µs | - |
| RSA-2048 PSS sign | 347.11 µs ✓ | 347.93 µs | 392.89 µs | 344.42 µs | **344.03 µs** | 1.06 ms | 3.76 ms ✓ |
| RSA-2048 PSS verify | **8.79 µs** ✓ | 11.28 µs | 17.13 µs | 13.33 µs | 14.62 µs | 34.13 µs | 268.96 µs ✓ |
| RSA-2048 PKCS#1 sign | 344.89 µs ✓ | 346.34 µs | 386.99 µs | 343.25 µs | **342.48 µs** | 1.06 ms | - |
| RSA-2048 PKCS#1 verify | **8.53 µs** ✓ | 10.94 µs | 15.94 µs | 12.76 µs | 14.24 µs | 27.97 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.54 µs** ✓ | 5.80 µs | 22.20 µs | 6.90 µs | - | 56.58 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.55 µs** ✓ | 5.77 µs | 6.56 µs | - | - | 56.21 µs | - |
| P-384 ECDSA key load, PKCS#8 | **14.79 µs** ✓ | 28.92 µs | 94.09 µs | 186.06 µs | - | 184.37 µs | - |
| P-384 ECDSA key load, SEC 1 | **14.74 µs** ✓ | 28.88 µs | 64.47 µs | - | - | 183.14 µs | - |
| RSA-2048 public key load, SPKI | 727 ns ✓ | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 7.11 µs ✓ | - | - | - | - | - | - |
| ML-DSA-44 key generation | **13.20 µs** ✓ | 17.23 µs | 53.27 µs | - | - | 91.56 µs | 22.53 µs |
| ML-DSA-44 sign | **28.41 µs** ✓ | 49.68 µs | 291.62 µs | - | - | 281.65 µs | 58.67 µs |
| ML-DSA-44 verify | **3.92 µs** ✓ | 15.17 µs | 60.52 µs | - | - | 39.09 µs | 24.46 µs |
| ML-DSA-44 load and verify | **12.26 µs** ✓ | 15.36 µs | 63.57 µs | - | - | 68.39 µs | 24.45 µs |
| ML-DSA-65 key generation | **22.83 µs** ✓ | 28.17 µs | 95.20 µs | - | - | 149.48 µs | 41.73 µs |
| ML-DSA-65 sign | **42.98 µs** ✓ | 74.55 µs | 440.06 µs | - | - | 455.65 µs | 94.15 µs |
| ML-DSA-65 verify | **4.71 µs** ✓ | 25.21 µs | 91.77 µs | - | - | 53.64 µs | 41.89 µs |
| ML-DSA-65 load and verify | **20.30 µs** ✓ | 25.13 µs | 96.65 µs | - | - | 103.38 µs | 41.69 µs |
| ML-DSA-87 key generation | **35.58 µs** ✓ | 42.93 µs | 130.73 µs | - | - | 225.60 µs | 67.00 µs |
| ML-DSA-87 sign | **46.13 µs** ✓ | 94.07 µs | 471.90 µs | - | - | 493.74 µs | 123.79 µs |
| ML-DSA-87 verify | **6.21 µs** ✓ | 39.52 µs | 142.73 µs | - | - | 77.37 µs | 68.48 µs |
| ML-DSA-87 load and verify | **31.89 µs** ✓ | 39.42 µs | 148.96 µs | - | - | 161.05 µs | 68.30 µs |
| SLH-DSA-SHA2-128s key generation | **4.43 ms** ✓ | - | 18.16 ms | - | - | 12.77 ms | - |
| SLH-DSA-SHA2-128s sign | **34.15 ms** ✓ | - | 137.93 ms | - | - | 96.90 ms | - |
| SLH-DSA-SHA2-128s verify | **38.14 µs** ✓ | - | 141.68 µs | - | - | 102.18 µs | - |
| SLH-DSA-SHA2-128f key generation | **71.74 µs** ✓ | - | 284.51 µs | - | - | 200.60 µs | - |
| SLH-DSA-SHA2-128f sign | **1.64 ms** ✓ | - | 6.66 ms | - | - | 4.71 ms | - |
| SLH-DSA-SHA2-128f verify | **107.38 µs** ✓ | - | 408.87 µs | - | - | 284.02 µs | - |
| SLH-DSA-SHAKE-128f key generation | **280.79 µs** ✓ | - | 860.39 µs | - | - | 890.52 µs | - |
| SLH-DSA-SHAKE-128f sign | **6.51 ms** ✓ | - | 19.55 ms | - | - | 21.00 ms | - |
| SLH-DSA-SHAKE-128f verify | **452.45 µs** ✓ | - | 1.18 ms | - | - | 1.29 ms | - |
| SHA-256, 64 B | **27 ns** ✓ | 59 ns | 161 ns | 63 ns | 41 ns | 40 ns | 234 ns ✓ |
| SHA-256, 1350 B | **275 ns** ✓ | 312 ns | 415 ns | 305 ns | 297 ns | 297 ns | 2.57 µs ✓ |
| SHA-256, 16 KB | **3.25 µs** ✓ | 3.29 µs | 3.40 µs | 3.28 µs | 3.27 µs | 3.27 µs | 29.70 µs ✓ |
| SHA-512, 64 B | **113 ns** ✓ | 140 ns ✓ | 231 ns | 142 ns | 149 ns | 124 ns | 162 ns ✓ |
| SHA-512, 1350 B | **1.08 µs** ✓ | 1.27 µs ✓ | 1.19 µs | 1.26 µs | 1.51 µs | 1.25 µs | 1.66 µs ✓ |
| SHA-512, 16 KB | **12.47 µs** ✓ | 14.32 µs ✓ | 12.50 µs | 14.32 µs | 17.82 µs | 14.67 µs | 20.08 µs ✓ |
| HMAC-SHA256, 64 B | **75 ns** ✓ | 191 ns | 1.57 µs | 147 ns | 118 ns | 130 ns | 522 ns ✓ |
| HMAC-SHA256, 1350 B | **328 ns** ✓ | 439 ns | 1.81 µs | 403 ns | 372 ns | 383 ns | 2.60 µs ✓ |
| HMAC-SHA384, 64 B | **423 ns** ✓ | 542 ns | 1.92 µs | 537 ns | 573 ns | 473 ns | 603 ns |
| HMAC-SHA384, 1350 B | **1.39 µs** ✓ | 1.66 µs | 2.89 µs | 1.66 µs | 1.93 µs | 1.56 µs | 2.07 µs |
| HMAC-SHA512, 64 B | **415 ns** ✓ | 545 ns | 1.91 µs | 544 ns | 561 ns | 472 ns | 626 ns |
| HMAC-SHA512, 1350 B | **1.38 µs** ✓ | 1.67 µs | 2.86 µs | 1.66 µs | 1.91 µs | 1.57 µs | 2.10 µs |
| HKDF-SHA256 extract and expand | **161 ns** ✓ | 287 ns | 1.76 µs | 303 ns | - | 230 ns | 965 ns ✓ |
| HKDF-SHA256 expand | **45 ns** ✓ | 128 ns | 1.28 µs | 123 ns | - | 90 ns | 465 ns ✓ |
| HKDF-SHA384 extract and expand | **888 ns** ✓ | 1.05 µs | 2.46 µs | 1.09 µs | - | 964 ns | 1.30 µs |
| HKDF-SHA384 expand | **244 ns** ✓ | 504 ns | 1.62 µs | 299 ns | - | 256 ns | 648 ns |
| HKDF-SHA512 extract and expand | **871 ns** ✓ | 1.05 µs | 2.45 µs | 1.10 µs | - | 958 ns | 1.31 µs |
| HKDF-SHA512 expand | **235 ns** ✓ | 506 ns | 1.61 µs | 301 ns | - | 265 ns | 651 ns |
| HPKE X25519 sender setup | **17.54 µs** | 21.72 µs | - | - | - | 46.74 µs | 50.53 µs |
| HPKE X25519 recipient setup | **13.50 µs** | 20.17 µs | - | - | - | 37.03 µs | 48.23 µs |
| HPKE AES-128-GCM seal, 1350 B | **104 ns** | 254 ns | - | - | - | 360 ns | 2.06 µs |
| HPKE AES-128-GCM open, 1350 B | **146 ns** | 297 ns | - | - | - | 398 ns | 2.12 µs |
| AES-128 header protection | **2 ns** ✓ | 4 ns | - | 4 ns | - | - | - |
| AES-256 header protection | **2 ns** ✓ | 6 ns | - | 6 ns | - | - | - |
| ChaCha20 header protection | **60 ns** ✓ | 69 ns | - | 61 ns | - | - | - |
| full handshake, X25519MLKEM768 | **158.08 µs** | 241.00 µs | 444.30 µs | - | 192.29 µs | - | - |
| full handshake, X25519 | **130.03 µs** | 208.97 µs | 373.00 µs | 225.42 µs | 165.25 µs | - | - |
| full handshake, P-256 | **153.41 µs** | 233.32 µs | 407.53 µs | 223.51 µs | 196.27 µs | - | - |
| full handshake, Ed25519 certificate | **104.80 µs** | 172.07 µs | 380.41 µs | 214.64 µs | 127.30 µs | - | - |
| full handshake, RSA-2048 certificate | **427.61 µs** | 493.01 µs | 679.09 µs | 508.57 µs | 452.64 µs | - | - |
| resumed handshake, X25519 | **47.91 µs** | 104.79 µs | 233.98 µs | 113.45 µs | 55.45 µs | - | - |
| 1 MB transfer, AES-128-GCM | **169.13 µs** | 232.63 µs | 251.06 µs | 171.00 µs | 288.88 µs | - | - |
| 1 MB transfer, AES-256-GCM | **185.15 µs** | 267.69 µs | 293.04 µs | 186.97 µs | 336.53 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **590.03 µs** | 596.28 µs | 655.81 µs | 591.32 µs | 1.18 ms | - | - |
| one record, AES-128-GCM, 64 B | **156 ns** | 199 ns | 510 ns | 212 ns | 246 ns | - | - |
| one record, AES-128-GCM, 256 B | **204 ns** | 240 ns | 535 ns | 239 ns | 249 ns | - | - |
| one record, AES-128-GCM, 1 KB | **307 ns** | 399 ns | 677 ns | 335 ns | 432 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 320 ns | 331 ns | 791 ns | **316 ns** | 515 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | 441 ns | 449 ns | 964 ns | **437 ns** | 875 ns | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **846 ns** | 872 ns | 1.32 µs | 848 ns | 1.56 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **182 ns** ✓ | 195 ns | - | - | 264 ns | 1.18 µs | 247 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **541 ns** ✓ | 551 ns | - | - | 992 ns | 1.79 µs | 1.86 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **4.19 µs** ✓ | 4.29 µs | - | - | 8.53 µs | 8.21 µs | 19.95 µs ◐ |
| SHA3-256, 64 B | 183 ns ✓ | 191 ns | 313 ns | - | - | **176 ns** | 189 ns |
| SHA3-256, 1350 B | 1.60 µs ✓ | 1.60 µs | 1.74 µs | - | - | 1.62 µs | **1.59 µs** |
| SHA3-256, 16 KB | 19.00 µs ✓ | **18.95 µs** | 19.39 µs | - | - | 19.63 µs | 19.17 µs |
| SHA3-512, 64 B | **174 ns** ✓ | 192 ns | 312 ns | - | - | 179 ns | 176 ns |
| SHA3-512, 1350 B | **2.93 µs** ✓ | 2.97 µs | 3.12 µs | - | - | 3.07 µs | 3.07 µs |
| SHA3-512, 16 KB | **34.97 µs** ✓ | 35.05 µs | 35.68 µs | - | - | 36.76 µs | 36.31 µs |
| X-Wing key generation | **9.41 µs** ✓ | - | - | - | - | 50.09 µs | 37.17 µs |
| X-Wing encapsulate | **21.29 µs** ✓ | - | - | - | - | 77.96 µs | 57.53 µs |
| X-Wing decapsulate | **16.45 µs** ✓ | - | - | - | - | 130.00 µs | 73.31 µs |
| Blind RSA-2048 blind | **41.10 µs** | - | - | - | - | 243.57 µs | - |
| Blind RSA-2048 sign | **346.68 µs** | - | - | - | - | 1.06 ms | - |
| Blind RSA-2048 finalize | **8.94 µs** | - | - | - | - | 34.24 µs | - |
| Blind RSA-2048 verify | **8.77 µs** | - | - | - | - | 29.64 µs | - |
| OPRF ristretto255 blind | **27.45 µs** ✓ | - | - | - | - | 31.44 µs | - |
| OPRF ristretto255 evaluate | **21.55 µs** ✓ | - | - | - | - | 25.78 µs | - |
| OPRF ristretto255 finalize | **22.66 µs** ✓ | - | - | - | - | 34.25 µs | - |
| VOPRF P-384 blind | **104.09 µs** ✓ | - | - | - | - | 411.42 µs | - |
| VOPRF P-384 evaluate | **368.89 µs** ✓ | - | - | - | - | 1.74 ms | - |
| VOPRF P-384 finalize | **506.15 µs** ✓ | - | - | - | - | 2.43 ms | - |
| ECVRF edwards25519 prove | **60.79 µs** ✓ | - | - | - | - | 84.57 µs | - |
| ECVRF edwards25519 verify | **50.60 µs** ✓ | - | - | - | - | 95.75 µs | - |
| ECVRF P-256 prove | **66.45 µs** ✓ | - | - | - | - | 266.03 µs | - |
| ECVRF P-256 verify | **73.48 µs** ✓ | - | - | - | - | 345.19 µs | - |
| SPAKE2+ P-256 prover share | **17.76 µs** | - | - | - | - | 196.61 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **80.72 µs** | - | - | - | - | 492.79 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **62.72 µs** | - | - | - | - | 295.12 µs | - |
| SPAKE2+ P-256 verifier key | **36 ns** | - | - | - | - | 58 ns | - |
| Argon2id 16 MiB t=1 p=1 | **3.66 ms** | - | 7.89 ms | - | - | 4.94 ms | - |
| Argon2id 64 MiB t=3 p=4 | **63.88 ms** | - | 129.59 ms | - | - | 100.39 ms | - |

</details>

<details>
<summary>AMD Ryzen 9 9950X · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **20 ns** ✓ | 60 ns | 70 ns | 51 ns | 74 ns | 109 ns | 200 ns |
| AES-128-GCM seal, 1350 B | **77 ns** ✓ | 122 ns | 133 ns | 158 ns | 152 ns | 407 ns | 2.53 µs |
| AES-128-GCM seal, 16 KB | **475 ns** ✓ | 555 ns | 590 ns | 1.14 µs | 789 ns | 3.55 µs | 28.56 µs |
| AES-128-GCM open, 32 B | **38 ns** ✓ | 84 ns | 80 ns | 74 ns | 90 ns | 128 ns | 258 ns |
| AES-128-GCM open, 1350 B | **100 ns** ✓ | 135 ns | 157 ns | 171 ns | 171 ns | 424 ns | 2.60 µs |
| AES-128-GCM open, 16 KB | **480 ns** ✓ | 600 ns | 611 ns | 1.17 µs | 694 ns | 3.58 µs | 28.72 µs |
| AES-256-GCM seal, 32 B | **21 ns** ✓ | 58 ns | 74 ns | 51 ns | 77 ns | 133 ns | 284 ns |
| AES-256-GCM seal, 1350 B | **89 ns** ✓ | 135 ns | 149 ns | 175 ns | 170 ns | 457 ns | 3.53 µs |
| AES-256-GCM seal, 16 KB | **560 ns** ✓ | 647 ns | 656 ns | 1.28 µs | 973 ns | 3.69 µs | 39.76 µs |
| AES-256-GCM open, 32 B | **42 ns** ✓ | 77 ns | 82 ns | 74 ns | 94 ns | 157 ns | 325 ns |
| AES-256-GCM open, 1350 B | **103 ns** ✓ | 144 ns | 162 ns | 179 ns | 173 ns | 482 ns | 3.56 µs |
| AES-256-GCM open, 16 KB | **562 ns** ✓ | 659 ns | 679 ns | 1.21 µs | 736 ns | 3.72 µs | 39.74 µs |
| ChaCha20-Poly1305 seal, 32 B | **139 ns** ✓ | 144 ns | 285 ns | 141 ns | 296 ns | 1.02 µs | 154 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **415 ns** ✓ | 517 ns | 635 ns | 513 ns | 1.19 µs | 1.95 µs | 1.67 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | 2.85 µs ✓ | 4.71 µs | **2.70 µs** | 4.71 µs | 9.31 µs | 11.14 µs | 18.31 µs ✓ |
| X25519 | **11.68 µs** ✓ | 16.66 µs ◐ | 33.68 µs | 32.64 µs | 16.34 µs ◐ | 36.06 µs | 44.78 µs ✓ |
| X448 | 187.02 µs | - | **178.79 µs** | - | - | 233.16 µs | - |
| P-256 ECDH | **23.87 µs** ✓ | 28.23 µs | 47.39 µs | 29.88 µs | 33.18 µs | 139.98 µs | 178.00 µs ✓ |
| P-384 ECDH | **88.02 µs** ✓ | 104.98 µs | 330.24 µs | 387.77 µs | 103.26 µs | 468.27 µs | - |
| P-521 ECDH | **157.21 µs** ✓ | 169.54 µs | 255.75 µs | - | - | 405.12 µs | - |
| ML-KEM-768 key generation | 4.74 µs ✓ | 10.06 µs | 21.50 µs | - | **4.68 µs** | 40.79 µs | 13.32 µs |
| ML-KEM-768 encapsulate | **4.02 µs** ✓ | 10.27 µs | 21.25 µs | - | 4.86 µs | 42.46 µs | 11.49 µs |
| ML-KEM-768 decapsulate | 4.32 µs ✓ | 12.01 µs | 17.69 µs | - | **4.13 µs** | 55.14 µs | 12.09 µs |
| ML-KEM-1024 key generation | **6.00 µs** ✓ | 14.65 µs | - | - | - | - | 18.48 µs |
| ML-KEM-1024 encapsulate | **6.27 µs** ✓ | 15.43 µs | - | - | - | - | 16.17 µs |
| ML-KEM-1024 decapsulate | **5.26 µs** ✓ | 17.50 µs | - | - | - | - | 16.91 µs |
| ML-KEM-512 key generation | **3.31 µs** ✓ | 5.50 µs | - | - | - | - | 10.09 µs |
| ML-KEM-512 encapsulate | **3.59 µs** ✓ | 6.08 µs | - | - | - | - | 8.57 µs |
| ML-KEM-512 decapsulate | **3.22 µs** ✓ | 7.28 µs | - | - | - | - | 8.98 µs |
| Ed25519 sign | **2.52 µs** ✓ | 4.28 µs ◐ | 14.75 µs | 12.75 µs | 3.98 µs ◐ | 9.85 µs | 32.04 µs ✓ |
| Ed25519 verify | **11.74 µs** ✓ | 18.54 µs ◐ | 46.96 µs | 24.42 µs | 16.87 µs ◐ | 21.02 µs | 39.20 µs ✓ |
| P-256 ECDSA sign | **6.05 µs** ✓ | 8.98 µs | 11.62 µs | 9.25 µs | 8.04 µs | 37.68 µs | 133.93 µs ✓ |
| P-256 ECDSA verify | **19.33 µs** ✓ | 27.11 µs | - | 28.30 µs | 31.71 µs | 111.51 µs | 325.92 µs ✓ |
| P-256 ECDSA verify, DER signature | **19.36 µs** ✓ | 27.08 µs | 40.06 µs | 28.25 µs | - | 111.86 µs | - |
| P-384 ECDSA sign | **16.94 µs** ✓ | 46.58 µs | 108.92 µs | 209.17 µs | 29.88 µs | 118.69 µs | - |
| P-384 ECDSA verify | **83.12 µs** ✓ | 108.05 µs | - | 375.47 µs | 101.36 µs | 386.87 µs | - |
| P-384 ECDSA verify, DER signature | **82.73 µs** ✓ | 108.00 µs | 269.55 µs | 376.01 µs | - | 387.36 µs | - |
| P-521 ECDSA sign | **38.42 µs** ✓ | 90.60 µs | 125.63 µs | - | - | 93.71 µs | - |
| P-521 ECDSA verify | **151.14 µs** ✓ | 188.62 µs | - | - | - | 316.10 µs | - |
| P-521 ECDSA verify, DER signature | **151.03 µs** ✓ | 186.25 µs | 250.55 µs | - | - | 316.80 µs | - |
| RSA-2048 PSS sign | **108.62 µs** ✓ | 162.19 µs | 164.74 µs | 332.96 µs | 306.27 µs | 1.19 ms | 3.76 ms ✓ |
| RSA-2048 PSS verify | **5.41 µs** ✓ | 11.15 µs | 16.41 µs | 12.94 µs | 13.62 µs | 38.76 µs | 255.44 µs ✓ |
| RSA-2048 PKCS#1 sign | **108.25 µs** ✓ | 161.86 µs | 163.39 µs | 332.22 µs | 302.91 µs | 1.19 ms | - |
| RSA-2048 PKCS#1 verify | **5.11 µs** ✓ | 10.69 µs | 15.90 µs | 12.44 µs | 13.10 µs | 32.11 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.19 µs** ✓ | 5.53 µs | 22.57 µs | 5.98 µs | - | 66.87 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.17 µs** ✓ | 5.51 µs | 6.57 µs | - | - | 67.05 µs | - |
| P-384 ECDSA key load, PKCS#8 | **13.28 µs** ✓ | 29.25 µs | 113.80 µs | 194.07 µs | - | 206.23 µs | - |
| P-384 ECDSA key load, SEC 1 | **13.23 µs** ✓ | 29.08 µs | 79.04 µs | - | - | 206.12 µs | - |
| RSA-2048 public key load, SPKI | 627 ns ✓ | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 8.91 µs ✓ | - | - | - | - | - | - |
| ML-DSA-44 key generation | **9.47 µs** ✓ | 17.63 µs | 58.78 µs | - | - | 101.15 µs | 19.21 µs |
| ML-DSA-44 sign | **26.12 µs** ✓ | 56.83 µs | 321.89 µs | - | - | 312.49 µs | 52.99 µs |
| ML-DSA-44 verify | **3.95 µs** ✓ | 16.00 µs | 68.16 µs | - | - | 44.00 µs | 21.80 µs |
| ML-DSA-44 load and verify | **9.48 µs** ✓ | 16.26 µs | 71.67 µs | - | - | 76.77 µs | 21.77 µs |
| ML-DSA-65 key generation | **15.11 µs** ✓ | 30.05 µs | 106.79 µs | - | - | 167.31 µs | 35.29 µs |
| ML-DSA-65 sign | **36.32 µs** ✓ | 85.42 µs | 503.25 µs | - | - | 518.22 µs | 84.16 µs |
| ML-DSA-65 verify | **4.59 µs** ✓ | 26.26 µs | 105.01 µs | - | - | 61.58 µs | 37.15 µs |
| ML-DSA-65 load and verify | **13.92 µs** ✓ | 26.45 µs | 109.55 µs | - | - | 118.20 µs | 37.37 µs |
| ML-DSA-87 key generation | **22.72 µs** ✓ | 46.47 µs | 147.71 µs | - | - | 243.51 µs | 57.23 µs |
| ML-DSA-87 sign | **36.47 µs** ✓ | 109.26 µs | 538.74 µs | - | - | 552.33 µs | 111.33 µs |
| ML-DSA-87 verify | **6.04 µs** ✓ | 41.93 µs | 163.67 µs | - | - | 88.72 µs | 60.39 µs |
| ML-DSA-87 load and verify | **20.97 µs** ✓ | 41.73 µs | 168.57 µs | - | - | 184.22 µs | 59.92 µs |
| SLH-DSA-SHA2-128s key generation | **6.51 ms** ✓ | - | 22.47 ms | - | - | 14.78 ms | - |
| SLH-DSA-SHA2-128s sign | **49.44 ms** ✓ | - | 171.87 ms | - | - | 113.24 ms | - |
| SLH-DSA-SHA2-128s verify | **57.32 µs** ✓ | - | 176.10 µs | - | - | 114.18 µs | - |
| SLH-DSA-SHA2-128f key generation | **102.51 µs** ✓ | - | 351.81 µs | - | - | 231.52 µs | - |
| SLH-DSA-SHA2-128f sign | **2.39 ms** ✓ | - | 8.32 ms | - | - | 5.41 ms | - |
| SLH-DSA-SHA2-128f verify | **153.57 µs** ✓ | - | 489.71 µs | - | - | 325.57 µs | - |
| SLH-DSA-SHAKE-128f key generation | **113.12 µs** ✓ | - | 962.58 µs | - | - | 1.04 ms | - |
| SLH-DSA-SHAKE-128f sign | **2.68 ms** ✓ | - | 22.88 ms | - | - | 24.74 ms | - |
| SLH-DSA-SHAKE-128f verify | **267.34 µs** ✓ | - | 1.32 ms | - | - | 1.49 ms | - |
| SHA-256, 64 B | **42 ns** ✓ | 83 ns | 194 ns | 64 ns | 60 ns | 56 ns | 213 ns ✓ |
| SHA-256, 1350 B | **531 ns** ✓ | 561 ns | 672 ns | 551 ns | 540 ns | 540 ns | 2.26 µs ✓ |
| SHA-256, 16 KB | **6.14 µs** ✓ | 6.19 µs | 6.30 µs | 6.18 µs | 6.17 µs | 6.16 µs | 26.33 µs ✓ |
| SHA-512, 64 B | **103 ns** ✓ | 146 ns | 243 ns | 143 ns | 151 ns | 117 ns | 138 ns ✓ |
| SHA-512, 1350 B | **934 ns** ✓ | 1.29 µs | 1.09 µs | 1.29 µs | 1.49 µs | 1.10 µs | 1.45 µs ✓ |
| SHA-512, 16 KB | **10.71 µs** ✓ | 14.66 µs | 10.88 µs | 14.67 µs | 17.24 µs | 12.54 µs | 16.55 µs ✓ |
| HMAC-SHA256, 64 B | **118 ns** ✓ | 218 ns | 1.85 µs | 185 ns | 144 ns | 170 ns | 599 ns ✓ |
| HMAC-SHA256, 1350 B | **602 ns** ✓ | 720 ns | 2.32 µs | 669 ns | 629 ns | 653 ns | 2.93 µs ✓ |
| HMAC-SHA384, 64 B | **377 ns** ✓ | 580 ns | 2.15 µs | 538 ns | 590 ns | 443 ns | 600 ns |
| HMAC-SHA384, 1350 B | **1.21 µs** ✓ | 1.78 µs | 2.98 µs | 1.68 µs | 1.92 µs | 1.42 µs | 1.80 µs |
| HMAC-SHA512, 64 B | **377 ns** ✓ | 558 ns | 2.13 µs | 542 ns | 584 ns | 442 ns | 534 ns |
| HMAC-SHA512, 1350 B | **1.21 µs** ✓ | 1.70 µs | 2.96 µs | 1.68 µs | 1.90 µs | 1.42 µs | 1.80 µs |
| HKDF-SHA256 extract and expand | **251 ns** ✓ | 332 ns | 2.04 µs | 371 ns | - | 311 ns | 912 ns ✓ |
| HKDF-SHA256 expand | **80 ns** ✓ | 149 ns | 1.49 µs | 121 ns | - | 95 ns | 487 ns ✓ |
| HKDF-SHA384 extract and expand | **803 ns** ✓ | 1.08 µs | 2.66 µs | 1.12 µs | - | 893 ns | 1.09 µs |
| HKDF-SHA384 expand | **218 ns** ✓ | 524 ns | 1.83 µs | 298 ns | - | 234 ns | 606 ns |
| HKDF-SHA512 extract and expand | **788 ns** ✓ | 1.09 µs | 2.66 µs | 1.11 µs | - | 893 ns | 1.26 µs |
| HKDF-SHA512 expand | **211 ns** ✓ | 547 ns | 1.81 µs | 299 ns | - | 238 ns | 611 ns |
| HPKE X25519 sender setup | **12.91 µs** | 18.94 µs | - | - | - | 47.25 µs | 51.80 µs |
| HPKE X25519 recipient setup | **10.61 µs** | 18.70 µs | - | - | - | 37.53 µs | 49.23 µs |
| HPKE AES-128-GCM seal, 1350 B | **99 ns** | 254 ns | - | - | - | 428 ns | 2.60 µs |
| HPKE AES-128-GCM open, 1350 B | **127 ns** | 277 ns | - | - | - | 497 ns | 2.71 µs |
| AES-128 header protection | **3 ns** ✓ | 4 ns | - | 6 ns | - | - | - |
| AES-256 header protection | **3 ns** ✓ | 6 ns | - | 8 ns | - | - | - |
| ChaCha20 header protection | **55 ns** ✓ | 62 ns | - | 55 ns | - | - | - |
| full handshake, X25519MLKEM768 | **124.00 µs** | 215.36 µs | 431.02 µs | - | 179.29 µs | - | - |
| full handshake, X25519 | **105.37 µs** | 176.39 µs | 359.02 µs | 200.24 µs | 160.02 µs | - | - |
| full handshake, P-256 | **131.16 µs** | 199.75 µs | 384.79 µs | 193.17 µs | 192.79 µs | - | - |
| full handshake, Ed25519 certificate | **83.64 µs** | 144.85 µs | 389.62 µs | 192.60 µs | 114.13 µs | - | - |
| full handshake, RSA-2048 certificate | **166.99 µs** | 282.70 µs | 451.84 µs | 483.02 µs | 404.68 µs | - | - |
| resumed handshake, X25519 | **41.29 µs** | 88.33 µs | 242.72 µs | 107.15 µs | 55.58 µs | - | - |
| 1 MB transfer, AES-128-GCM | **112.55 µs** | 124.14 µs | 150.76 µs | 196.55 µs | 148.24 µs | - | - |
| 1 MB transfer, AES-256-GCM | **121.62 µs** | 134.77 µs | 156.29 µs | 207.60 µs | 158.92 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **415.27 µs** | 653.03 µs | 424.93 µs | 652.23 µs | 1.25 ms | - | - |
| one record, AES-128-GCM, 64 B | **204 ns** | 259 ns | 556 ns | 256 ns | 321 ns | - | - |
| one record, AES-128-GCM, 256 B | **247 ns** | 296 ns | 653 ns | 290 ns | 284 ns | - | - |
| one record, AES-128-GCM, 1 KB | **312 ns** | 414 ns | 744 ns | 418 ns | 379 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 417 ns | 434 ns | 1.21 µs | **417 ns** | 734 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **500 ns** | 513 ns | 1.27 µs | 509 ns | 1.33 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **952 ns** | 1.04 µs | 1.40 µs | 993 ns | 1.86 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **253 ns** ✓ | 261 ns | - | - | 476 ns | 1.14 µs | 264 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **567 ns** ✓ | 635 ns | - | - | 1.36 µs | 2.12 µs | 1.76 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **3.01 µs** ✓ | 4.83 µs | - | - | 9.42 µs | 11.41 µs | 18.41 µs ◐ |
| SHA3-256, 64 B | **196 ns** ✓ | 216 ns | 341 ns | - | - | 215 ns | 206 ns |
| SHA3-256, 1350 B | **1.76 µs** ✓ | 1.79 µs | 1.90 µs | - | - | 2.05 µs | 1.94 µs |
| SHA3-256, 16 KB | 20.96 µs ✓ | 21.19 µs | **20.95 µs** | - | - | 24.55 µs | 23.17 µs |
| SHA3-512, 64 B | **196 ns** ✓ | 219 ns | 340 ns | - | - | 215 ns | 219 ns |
| SHA3-512, 1350 B | **3.31 µs** ✓ | 3.34 µs | 3.44 µs | - | - | 3.84 µs | 3.84 µs |
| SHA3-512, 16 KB | 39.31 µs ✓ | 39.39 µs | **38.99 µs** | - | - | 45.91 µs | 45.78 µs |
| X-Wing key generation | **7.19 µs** ✓ | - | - | - | - | 50.22 µs | 35.99 µs |
| X-Wing encapsulate | **15.99 µs** ✓ | - | - | - | - | 78.97 µs | 57.44 µs |
| X-Wing decapsulate | **13.96 µs** ✓ | - | - | - | - | 128.96 µs | 70.71 µs |
| Blind RSA-2048 blind | **37.57 µs** | - | - | - | - | 250.13 µs | - |
| Blind RSA-2048 sign | **108.15 µs** | - | - | - | - | 1.19 ms | - |
| Blind RSA-2048 finalize | **5.91 µs** | - | - | - | - | 38.15 µs | - |
| Blind RSA-2048 verify | **5.29 µs** | - | - | - | - | 33.32 µs | - |
| OPRF ristretto255 blind | **24.81 µs** ✓ | - | - | - | - | 29.00 µs | - |
| OPRF ristretto255 evaluate | **19.33 µs** ✓ | - | - | - | - | 24.93 µs | - |
| OPRF ristretto255 finalize | **20.31 µs** ✓ | - | - | - | - | 31.46 µs | - |
| VOPRF P-384 blind | **94.00 µs** ✓ | - | - | - | - | 435.74 µs | - |
| VOPRF P-384 evaluate | **336.19 µs** ✓ | - | - | - | - | 1.86 ms | - |
| VOPRF P-384 finalize | **446.04 µs** ✓ | - | - | - | - | 2.63 ms | - |
| ECVRF edwards25519 prove | **54.54 µs** ✓ | - | - | - | - | 77.56 µs | - |
| ECVRF edwards25519 verify | **43.99 µs** ✓ | - | - | - | - | 87.53 µs | - |
| ECVRF P-256 prove | **59.31 µs** ✓ | - | - | - | - | 288.57 µs | - |
| ECVRF P-256 verify | **63.62 µs** ✓ | - | - | - | - | 369.28 µs | - |
| SPAKE2+ P-256 prover share | **16.79 µs** | - | - | - | - | 214.70 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **74.31 µs** | - | - | - | - | 535.87 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **57.15 µs** | - | - | - | - | 322.59 µs | - |
| SPAKE2+ P-256 verifier key | **41 ns** | - | - | - | - | 72 ns | - |
| Argon2id 16 MiB t=1 p=1 | **1.41 ms** | - | 4.42 ms | - | - | 3.47 ms | - |
| Argon2id 64 MiB t=3 p=4 | **36.76 ms** | - | 81.09 ms | - | - | 69.61 ms | - |

</details>

<details>
<summary>Apple M5 Pro · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **10 ns** ✓ | 50 ns | 58 ns | 31 ns | 69 ns | 28 ns | 45 ns |
| AES-128-GCM seal, 1350 B | **149 ns** ✓ | 164 ns | 205 ns | 177 ns | 198 ns | 196 ns | 603 ns |
| AES-128-GCM seal, 16 KB | **1.38 µs** ✓ | 1.42 µs | 1.91 µs | 1.77 µs | 1.49 µs | 2.12 µs | 6.82 µs |
| AES-128-GCM open, 32 B | **27 ns** ✓ | 62 ns | 74 ns | 53 ns | 86 ns | 32 ns | 58 ns |
| AES-128-GCM open, 1350 B | **158 ns** ✓ | 176 ns | 222 ns | 219 ns | 212 ns | 205 ns | 629 ns |
| AES-128-GCM open, 16 KB | **1.31 µs** ✓ | 1.34 µs | 1.92 µs | 1.88 µs | 1.48 µs | 2.13 µs | 6.86 µs |
| AES-256-GCM seal, 32 B | **11 ns** ✓ | 49 ns | 57 ns | 32 ns | 70 ns | 29 ns | 47 ns |
| AES-256-GCM seal, 1350 B | **171 ns** ✓ | 189 ns | 209 ns | 194 ns | 240 ns | 217 ns | 628 ns |
| AES-256-GCM seal, 16 KB | **1.59 µs** ✓ | 1.62 µs | 1.90 µs | 1.90 µs | 2.03 µs | 2.44 µs | 7.14 µs |
| AES-256-GCM open, 32 B | **32 ns** ✓ | 63 ns | 75 ns | 53 ns | 85 ns | 35 ns | 62 ns |
| AES-256-GCM open, 1350 B | **178 ns** ✓ | 201 ns | 224 ns | 221 ns | 250 ns | 235 ns | 650 ns |
| AES-256-GCM open, 16 KB | **1.55 µs** ✓ | 1.58 µs | 1.92 µs | 1.89 µs | 1.95 µs | 2.46 µs | 7.07 µs |
| ChaCha20-Poly1305 seal, 32 B | 131 ns ✓ | 162 ns | 205 ns | **129 ns** | 181 ns | 375 ns | 163 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **674 ns** ✓ | 730 ns | 786 ns | 718 ns | 1.21 µs | 1.73 µs | 1.87 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **5.13 µs** ✓ | 7.23 µs | 6.97 µs | 7.22 µs | 12.89 µs | 14.09 µs | 20.90 µs ✓ |
| X25519 | 15.65 µs ✓ | 16.83 µs ◐ | 28.76 µs | 23.07 µs | **15.59 µs** ◐ | 26.63 µs | 33.55 µs ✓ |
| X448 | 126.86 µs | - | **82.93 µs** | - | - | 151.12 µs | - |
| P-256 ECDH | **23.66 µs** ✓ | 26.91 µs | 44.83 µs | 30.02 µs | 27.43 µs | 128.42 µs | 170.18 µs ✓ |
| P-384 ECDH | **80.50 µs** ✓ | 96.44 µs | 676.78 µs | 350.86 µs | 94.31 µs | 424.61 µs | - |
| P-521 ECDH | **124.41 µs** ✓ | 135.09 µs | 1.64 ms | - | - | 372.52 µs | - |
| ML-KEM-768 key generation | 6.00 µs ✓ | 7.59 µs | 16.57 µs | - | **6.00 µs** | 25.67 µs | 11.72 µs |
| ML-KEM-768 encapsulate | **4.89 µs** ✓ | 8.49 µs | 16.53 µs | - | 6.20 µs | 26.47 µs | 9.16 µs |
| ML-KEM-768 decapsulate | **3.73 µs** ✓ | 7.18 µs | 13.58 µs | - | 3.85 µs | 32.28 µs | 9.03 µs |
| ML-KEM-1024 key generation | **8.51 µs** ✓ | 10.00 µs | - | - | - | - | 17.29 µs |
| ML-KEM-1024 encapsulate | **8.75 µs** ✓ | 10.55 µs | - | - | - | - | 12.81 µs |
| ML-KEM-1024 decapsulate | **4.95 µs** ✓ | 10.23 µs | - | - | - | - | 12.83 µs |
| ML-KEM-512 key generation | **3.90 µs** ✓ | 5.44 µs | - | - | - | - | 6.37 µs |
| ML-KEM-512 encapsulate | **4.14 µs** ✓ | 5.91 µs | - | - | - | - | 5.29 µs |
| ML-KEM-512 decapsulate | **2.87 µs** ✓ | 4.69 µs | - | - | - | - | 5.04 µs |
| Ed25519 sign | **3.61 µs** ✓ | 3.81 µs ◐ | 13.27 µs | 6.51 µs | 3.87 µs ◐ | 7.70 µs | 20.00 µs ✓ |
| Ed25519 verify | **11.98 µs** ✓ | 16.60 µs ◐ | 33.67 µs | 18.65 µs | 14.94 µs ◐ | 15.87 µs | 27.20 µs ✓ |
| P-256 ECDSA sign | **6.14 µs** ✓ | 10.83 µs | 11.18 µs | 10.34 µs | 7.99 µs | 33.14 µs | 103.10 µs ✓ |
| P-256 ECDSA verify | **19.53 µs** ✓ | 25.09 µs | - | 26.88 µs | 24.85 µs | 99.52 µs | 258.70 µs ✓ |
| P-256 ECDSA verify, DER signature | **19.52 µs** ✓ | 24.92 µs | 37.51 µs | 26.91 µs | - | 99.78 µs | - |
| P-384 ECDSA sign | **15.23 µs** ✓ | 43.16 µs | 349.70 µs | 190.32 µs | 29.32 µs | 96.36 µs | - |
| P-384 ECDSA verify | **73.59 µs** ✓ | 99.37 µs | - | 338.99 µs | 91.37 µs | 351.71 µs | - |
| P-384 ECDSA verify, DER signature | **73.68 µs** ✓ | 99.26 µs | 302.69 µs | 338.33 µs | - | 352.75 µs | - |
| P-521 ECDSA sign | **32.45 µs** ✓ | 77.91 µs | 866.05 µs | - | - | 71.67 µs | - |
| P-521 ECDSA verify | **111.49 µs** ✓ | 155.25 µs | - | - | - | 224.97 µs | - |
| P-521 ECDSA verify, DER signature | **111.23 µs** ✓ | 154.02 µs | 680.29 µs | - | - | 224.93 µs | - |
| RSA-2048 PSS sign | **258.18 µs** | 264.71 µs | 302.06 µs | 302.93 µs | 509.36 µs | 1.00 ms | 3.89 ms ✓ |
| RSA-2048 PSS verify | **7.66 µs** | 9.11 µs | 15.36 µs | 10.75 µs | 17.28 µs | 35.81 µs | 256.99 µs ✓ |
| RSA-2048 PKCS#1 sign | **256.94 µs** | 261.78 µs | 300.88 µs | 300.78 µs | 506.35 µs | 999.02 µs | - |
| RSA-2048 PKCS#1 verify | **7.35 µs** | 8.75 µs | 14.85 µs | 10.32 µs | 17.03 µs | 28.52 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.35 µs** ✓ | 5.09 µs | 20.35 µs | 7.04 µs | - | 58.20 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.31 µs** ✓ | 5.10 µs | 5.56 µs | - | - | 57.98 µs | - |
| P-384 ECDSA key load, PKCS#8 | **11.94 µs** ✓ | 26.17 µs | 357.06 µs | 176.53 µs | - | 175.42 µs | - |
| P-384 ECDSA key load, SEC 1 | **12.03 µs** ✓ | 26.15 µs | 337.17 µs | - | - | 175.69 µs | - |
| RSA-2048 public key load, SPKI | 1.08 µs | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 7.65 µs | - | - | - | - | - | - |
| ML-DSA-44 key generation | **12.71 µs** ✓ | 13.86 µs | 41.63 µs | - | - | 68.31 µs | 19.44 µs |
| ML-DSA-44 sign | **24.25 µs** ✓ | 38.65 µs | 224.49 µs | - | - | 216.09 µs | 74.29 µs |
| ML-DSA-44 verify | **3.18 µs** ✓ | 11.11 µs | 44.74 µs | - | - | 30.06 µs | 19.39 µs |
| ML-DSA-44 load and verify | **11.19 µs** ✓ | 11.23 µs | 47.33 µs | - | - | 51.56 µs | 19.68 µs |
| ML-DSA-65 key generation | **21.22 µs** ✓ | 22.72 µs | 85.60 µs | - | - | 116.21 µs | 42.30 µs |
| ML-DSA-65 sign | **35.90 µs** ✓ | 58.86 µs | 357.32 µs | - | - | 360.41 µs | 120.89 µs |
| ML-DSA-65 verify | **3.84 µs** ✓ | 18.87 µs | 68.88 µs | - | - | 43.11 µs | 32.17 µs |
| ML-DSA-65 load and verify | **18.07 µs** ✓ | 19.09 µs | 71.96 µs | - | - | 79.48 µs | 32.12 µs |
| ML-DSA-87 key generation | **34.71 µs** ✓ | 35.16 µs | 104.50 µs | - | - | 162.60 µs | 51.86 µs |
| ML-DSA-87 sign | **38.08 µs** ✓ | 74.94 µs | 410.83 µs | - | - | 390.15 µs | 138.44 µs |
| ML-DSA-87 verify | **5.26 µs** ✓ | 30.72 µs | 108.60 µs | - | - | 63.97 µs | 51.84 µs |
| ML-DSA-87 load and verify | **30.24 µs** ✓ | 30.86 µs | 112.56 µs | - | - | 126.52 µs | 51.57 µs |
| SLH-DSA-SHA2-128s key generation | **6.58 ms** ✓ | - | 15.86 ms | - | - | 10.05 ms | - |
| SLH-DSA-SHA2-128s sign | **49.66 ms** ✓ | - | 117.59 ms | - | - | 74.73 ms | - |
| SLH-DSA-SHA2-128s verify | **54.66 µs** ✓ | - | 120.60 µs | - | - | 74.37 µs | - |
| SLH-DSA-SHA2-128f key generation | **104.03 µs** ✓ | - | 250.22 µs | - | - | 160.11 µs | - |
| SLH-DSA-SHA2-128f sign | **2.42 ms** ✓ | - | 5.65 ms | - | - | 3.70 ms | - |
| SLH-DSA-SHA2-128f verify | **148.55 µs** ✓ | - | 339.35 µs | - | - | 230.36 µs | - |
| SLH-DSA-SHAKE-128f key generation | **311.26 µs** ✓ | - | 673.33 µs | - | - | 611.78 µs | - |
| SLH-DSA-SHAKE-128f sign | **7.27 ms** ✓ | - | 15.70 ms | - | - | 14.26 ms | - |
| SLH-DSA-SHAKE-128f verify | **470.84 µs** ✓ | - | 922.04 µs | - | - | 851.72 µs | - |
| SHA-256, 64 B | 35 ns ✓ | 71 ns | 138 ns | 44 ns | **33 ns** | 36 ns | 220 ns ✓ |
| SHA-256, 1350 B | 412 ns ✓ | 440 ns | 518 ns | 436 ns | 403 ns | **400 ns** | 2.42 µs ✓ |
| SHA-256, 16 KB | 4.82 µs ✓ | 4.77 µs | 4.93 µs | 4.83 µs | 4.73 µs | **4.72 µs** | 28.26 µs ✓ |
| SHA-512, 64 B | **66 ns** ✓ | 102 ns ◐ | 180 ns | 85 ns | 166 ns | 83 ns | 138 ns ✓ |
| SHA-512, 1350 B | **628 ns** ✓ | 774 ns ◐ | 851 ns | 727 ns | 1.81 µs | 718 ns | 1.51 µs ✓ |
| SHA-512, 16 KB | **7.32 µs** ✓ | 8.80 µs ◐ | 8.86 µs | 8.72 µs | 21.16 µs | 8.60 µs | 17.76 µs ✓ |
| HMAC-SHA256, 64 B | **96 ns** ✓ | 233 ns | 1.58 µs | 127 ns | 97 ns | 117 ns | 546 ns ✓ |
| HMAC-SHA256, 1350 B | 484 ns ✓ | 607 ns | 1.94 µs | 511 ns | **481 ns** | 501 ns | 2.75 µs ✓ |
| HMAC-SHA384, 64 B | **249 ns** ✓ | 380 ns | 1.72 µs | 296 ns | 672 ns | 284 ns | 546 ns |
| HMAC-SHA384, 1350 B | **819 ns** ✓ | 1.05 µs | 2.43 µs | 949 ns | 2.30 µs | 928 ns | 1.92 µs |
| HMAC-SHA512, 64 B | **240 ns** ✓ | 382 ns | 1.73 µs | 278 ns | 671 ns | 289 ns | 547 ns |
| HMAC-SHA512, 1350 B | **810 ns** ✓ | 1.05 µs | 2.41 µs | 924 ns | 2.31 µs | 935 ns | 1.92 µs |
| HKDF-SHA256 extract and expand | 211 ns ✓ | 305 ns | 1.78 µs | 251 ns | - | **207 ns** | 895 ns ✓ |
| HKDF-SHA256 expand | 67 ns ✓ | 144 ns | 1.26 µs | 89 ns | - | **67 ns** | 457 ns ✓ |
| HKDF-SHA384 extract and expand | **547 ns** ✓ | 634 ns | 2.14 µs | 605 ns | - | 596 ns | 1.18 µs |
| HKDF-SHA384 expand | **149 ns** ✓ | 309 ns | 1.48 µs | 186 ns | - | 172 ns | 564 ns |
| HKDF-SHA512 extract and expand | **542 ns** ✓ | 634 ns | 2.18 µs | 608 ns | - | 597 ns | 1.12 µs |
| HKDF-SHA512 expand | **146 ns** ✓ | 312 ns | 1.47 µs | 187 ns | - | 174 ns | 565 ns |
| HPKE X25519 sender setup | **16.51 µs** | 19.42 µs | - | - | - | 35.18 µs | 39.80 µs |
| HPKE X25519 recipient setup | **12.42 µs** | 17.31 µs | - | - | - | 26.72 µs | 37.24 µs |
| HPKE AES-128-GCM seal, 1350 B | **168 ns** | 303 ns | - | - | - | 229 ns | 662 ns |
| HPKE AES-128-GCM open, 1350 B | **190 ns** | 313 ns | - | - | - | 262 ns | 720 ns |
| AES-128 header protection | **3 ns** ✓ | 3 ns | - | 4 ns | - | - | - |
| AES-256 header protection | **4 ns** ✓ | 4 ns | - | 4 ns | - | - | - |
| ChaCha20 header protection | **57 ns** ✓ | 70 ns | - | 66 ns | - | - | - |
| full handshake, X25519MLKEM768 | **138.96 µs** | 202.49 µs | 372.28 µs | - | 163.96 µs | - | - |
| full handshake, X25519 | **120.99 µs** | 175.45 µs | 321.92 µs | 174.20 µs | 143.93 µs | - | - |
| full handshake, P-256 | **137.91 µs** | 196.02 µs | 347.73 µs | 187.79 µs | 169.58 µs | - | - |
| full handshake, Ed25519 certificate | **100.32 µs** | 142.97 µs | 318.72 µs | 146.44 µs | 113.98 µs | - | - |
| full handshake, RSA-2048 certificate | **336.93 µs** | 381.65 µs | 556.29 µs | 418.24 µs | 622.79 µs | - | - |
| resumed handshake, X25519 | **53.31 µs** | 90.03 µs | 211.66 µs | 83.38 µs | 58.41 µs | - | - |
| 1 MB transfer, AES-128-GCM | **289.14 µs** | 291.19 µs | 379.55 µs | 350.59 µs | 300.49 µs | - | - |
| 1 MB transfer, AES-256-GCM | **315.07 µs** | 317.85 µs | 382.36 µs | 368.29 µs | 367.66 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **776.69 µs** | 1.05 ms | 1.04 ms | 1.06 ms | 1.74 ms | - | - |
| one record, AES-128-GCM, 64 B | **139 ns** | 215 ns | 511 ns | 207 ns | 266 ns | - | - |
| one record, AES-128-GCM, 256 B | **216 ns** | 281 ns | 556 ns | 275 ns | 291 ns | - | - |
| one record, AES-128-GCM, 1 KB | **410 ns** | 442 ns | 771 ns | 486 ns | 471 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 439 ns | 439 ns | 863 ns | **424 ns** | 593 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | 690 ns | 689 ns | 1.09 µs | **673 ns** | 837 ns | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.24 µs** | 1.46 µs | 1.67 µs | 1.45 µs | 2.06 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **903 ns** ✓ | 1.05 µs | - | - | 1.07 µs | 1.24 µs | 1.07 µs ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **1.42 µs** ✓ | 1.66 µs | - | - | 2.12 µs | 2.68 µs | 2.83 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **5.89 µs** ✓ | 8.24 µs | - | - | 13.58 µs | 15.66 µs | 21.89 µs ◐ |
| SHA3-256, 64 B | 131 ns ✓ | 164 ns | 279 ns | - | - | **125 ns** | 146 ns |
| SHA3-256, 1350 B | 1.24 µs ✓ | 1.28 µs | 1.36 µs | - | - | **1.22 µs** | 1.56 µs |
| SHA3-256, 16 KB | 15.07 µs ✓ | 15.12 µs | **14.63 µs** | - | - | 14.65 µs | 18.99 µs |
| SHA3-512, 64 B | 133 ns ✓ | 163 ns | 280 ns | - | - | **125 ns** | 154 ns |
| SHA3-512, 1350 B | 2.36 µs ✓ | 2.40 µs | 2.42 µs | - | - | **2.29 µs** | 2.37 µs |
| SHA3-512, 16 KB | 28.37 µs ✓ | 28.41 µs | **27.16 µs** | - | - | 27.39 µs | 28.04 µs |
| X-Wing key generation | **9.65 µs** ✓ | - | - | - | - | 32.38 µs | 28.67 µs |
| X-Wing encapsulate | **20.04 µs** ✓ | - | - | - | - | 52.60 µs | 43.85 µs |
| X-Wing decapsulate | **15.27 µs** ✓ | - | - | - | - | 80.40 µs | 50.07 µs |
| Blind RSA-2048 blind | **32.91 µs** | - | - | - | - | 291.73 µs | - |
| Blind RSA-2048 sign | **256.45 µs** | - | - | - | - | 993.75 µs | - |
| Blind RSA-2048 finalize | **7.50 µs** | - | - | - | - | 34.42 µs | - |
| Blind RSA-2048 verify | **6.92 µs** | - | - | - | - | 29.82 µs | - |
| OPRF ristretto255 blind | **22.54 µs** ✓ | - | - | - | - | 38.20 µs | - |
| OPRF ristretto255 evaluate | **16.95 µs** ✓ | - | - | - | - | 20.59 µs | - |
| OPRF ristretto255 finalize | **17.79 µs** ✓ | - | - | - | - | 27.85 µs | - |
| VOPRF P-384 blind | **86.78 µs** ✓ | - | - | - | - | 399.26 µs | - |
| VOPRF P-384 evaluate | **302.62 µs** ✓ | - | - | - | - | 1.70 ms | - |
| VOPRF P-384 finalize | **386.68 µs** ✓ | - | - | - | - | 2.37 ms | - |
| ECVRF edwards25519 prove | **48.83 µs** ✓ | - | - | - | - | 65.76 µs | - |
| ECVRF edwards25519 verify | **39.80 µs** ✓ | - | - | - | - | 74.54 µs | - |
| ECVRF P-256 prove | **51.08 µs** ✓ | - | - | - | - | 259.58 µs | - |
| ECVRF P-256 verify | **55.18 µs** ✓ | - | - | - | - | 335.73 µs | - |
| SPAKE2+ P-256 prover share | **14.93 µs** | - | - | - | - | 190.31 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **63.86 µs** | - | - | - | - | 477.44 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **48.93 µs** | - | - | - | - | 285.98 µs | - |
| SPAKE2+ P-256 verifier key | **25 ns** | - | - | - | - | 38 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.21 ms** | - | 4.66 ms | - | - | 4.03 ms | - |
| Argon2id 64 MiB t=3 p=4 | **24.67 ms** | - | 67.33 ms | - | - | 60.24 ms | - |
| AES-128-GCM seal, 32 B, without a DIT guard | 54 ns ✓ | - | - | - | - | - | - |
| AES-128-GCM seal, 1350 B, without a DIT guard | 184 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 32 B, without a DIT guard | 195 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 1350 B, without a DIT guard | **703 ns** ✓ | - | - | - | - | - | - |
| X25519, without a DIT guard | 15.67 µs ✓ | - | - | - | - | - | - |
| Ed25519 sign, without a DIT guard | **3.65 µs** ✓ | - | - | - | - | - | - |
| Ed25519 verify, without a DIT guard | **11.85 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA sign, without a DIT guard | **6.18 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA verify, without a DIT guard | **19.48 µs** ✓ | - | - | - | - | - | - |
| one record, AES-128-GCM, 64 B, without a DIT guard | 212 ns | - | - | - | - | - | - |

</details>

<details>
<summary>Intel Xeon 6973P-C · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **28 ns** ✓ | 82 ns | 104 ns | 69 ns | 87 ns | 153 ns | 316 ns |
| AES-128-GCM seal, 1350 B | **126 ns** ✓ | 189 ns | 188 ns | 212 ns | 227 ns | 562 ns | 3.56 µs |
| AES-128-GCM seal, 16 KB | **922 ns** ✓ | 1.00 µs | 1.06 µs | 1.47 µs | 1.28 µs | 4.39 µs | 40.01 µs |
| AES-128-GCM open, 32 B | **54 ns** ✓ | 102 ns | 119 ns | 93 ns | 109 ns | 180 ns | 339 ns |
| AES-128-GCM open, 1350 B | **145 ns** ✓ | 192 ns | 209 ns | 212 ns | 238 ns | 573 ns | 3.55 µs |
| AES-128-GCM open, 16 KB | **946 ns** ✓ | 991 ns | 1.01 µs | 1.56 µs | 1.06 µs | 4.42 µs | 39.67 µs |
| AES-256-GCM seal, 32 B | **29 ns** ✓ | 107 ns | 103 ns | 70 ns | 90 ns | 181 ns | 365 ns |
| AES-256-GCM seal, 1350 B | **149 ns** ✓ | 195 ns | 206 ns | 239 ns | 255 ns | 617 ns | 4.62 µs |
| AES-256-GCM seal, 16 KB | **1.07 µs** ✓ | 1.18 µs | 1.18 µs | 1.76 µs | 1.45 µs | 4.67 µs | 52.38 µs |
| AES-256-GCM open, 32 B | **59 ns** ✓ | 101 ns | 118 ns | 94 ns | 112 ns | 218 ns | 423 ns |
| AES-256-GCM open, 1350 B | **161 ns** ✓ | 207 ns | 225 ns | 235 ns | 234 ns | 660 ns | 4.65 µs |
| AES-256-GCM open, 16 KB | **1.08 µs** ✓ | 1.18 µs | 1.19 µs | 1.66 µs | 1.18 µs | 4.75 µs | 52.33 µs |
| ChaCha20-Poly1305 seal, 32 B | **157 ns** ✓ | 169 ns | 575 ns | 159 ns | 295 ns | 1.49 µs | 269 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **611 ns** ✓ | 815 ns | 1.03 µs | 791 ns | 1.91 µs | 2.60 µs | 3.10 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **4.52 µs** ✓ | 7.33 µs | 4.58 µs | 7.36 µs | 13.35 µs | 14.13 µs | 34.38 µs ✓ |
| X25519 | **21.23 µs** ✓ | 29.15 µs ◐ | 59.22 µs | 52.37 µs | 28.61 µs ◐ | 52.75 µs | 64.83 µs ✓ |
| X448 | **264.54 µs** | - | 279.66 µs | - | - | 397.66 µs | - |
| P-256 ECDH | **38.34 µs** ✓ | 51.75 µs | 94.94 µs | 62.93 µs | 54.91 µs | 207.94 µs | 282.42 µs ✓ |
| P-384 ECDH | **153.64 µs** ✓ | 180.33 µs | 420.85 µs | 554.66 µs | 189.09 µs | 662.36 µs | - |
| P-521 ECDH | **251.87 µs** ✓ | 273.61 µs | 443.56 µs | - | - | 681.53 µs | - |
| ML-KEM-768 key generation | **6.93 µs** ✓ | 12.38 µs | 34.74 µs | - | 9.86 µs | 62.96 µs | 22.45 µs |
| ML-KEM-768 encapsulate | **5.77 µs** ✓ | 13.08 µs | 34.09 µs | - | 12.66 µs | 64.91 µs | 20.53 µs |
| ML-KEM-768 decapsulate | **6.36 µs** ✓ | 15.34 µs | 29.26 µs | - | 11.32 µs | 85.41 µs | 21.33 µs |
| ML-KEM-1024 key generation | **10.34 µs** ✓ | 17.30 µs | - | - | - | - | 30.05 µs |
| ML-KEM-1024 encapsulate | **10.74 µs** ✓ | 18.39 µs | - | - | - | - | 27.43 µs |
| ML-KEM-1024 decapsulate | **8.95 µs** ✓ | 21.45 µs | - | - | - | - | 30.20 µs |
| ML-KEM-512 key generation | **5.59 µs** ✓ | 7.86 µs | - | - | - | - | 17.62 µs |
| ML-KEM-512 encapsulate | **6.29 µs** ✓ | 8.64 µs | - | - | - | - | 15.28 µs |
| ML-KEM-512 decapsulate | **5.58 µs** ✓ | 10.29 µs | - | - | - | - | 16.35 µs |
| Ed25519 sign | **5.32 µs** ✓ | 7.77 µs ◐ | 28.28 µs | 20.61 µs | 7.44 µs ◐ | 14.70 µs | 43.86 µs ✓ |
| Ed25519 verify | **21.73 µs** ✓ | 33.41 µs ◐ | 94.22 µs | 38.04 µs | 30.26 µs ◐ | 32.78 µs | 59.21 µs ✓ |
| P-256 ECDSA sign | **11.07 µs** ✓ | 16.62 µs | 22.22 µs | 18.04 µs | 15.55 µs | 55.33 µs | 189.24 µs ✓ |
| P-256 ECDSA verify | **29.38 µs** ✓ | 55.53 µs | - | 57.74 µs | 54.04 µs | 164.70 µs | 460.76 µs ✓ |
| P-256 ECDSA verify, DER signature | **29.21 µs** ✓ | 54.86 µs | 80.07 µs | 57.34 µs | - | 165.60 µs | - |
| P-384 ECDSA sign | **30.16 µs** ✓ | 73.87 µs | 140.15 µs | 300.94 µs | 54.69 µs | 158.06 µs | - |
| P-384 ECDSA verify | **136.46 µs** ✓ | 187.64 µs | - | 541.52 µs | 190.80 µs | 537.40 µs | - |
| P-384 ECDSA verify, DER signature | **135.68 µs** ✓ | 186.49 µs | 343.03 µs | 539.31 µs | - | 536.43 µs | - |
| P-521 ECDSA sign | **65.25 µs** ✓ | 142.64 µs | 205.11 µs | - | - | 154.49 µs | - |
| P-521 ECDSA verify | **224.63 µs** ✓ | 294.10 µs | - | - | - | 558.05 µs | - |
| P-521 ECDSA verify, DER signature | **225.12 µs** ✓ | 293.06 µs | 421.79 µs | - | - | 558.97 µs | - |
| RSA-2048 PSS sign | **206.80 µs** ✓ | 285.23 µs | 289.86 µs | 529.32 µs | 552.46 µs | 1.75 ms | 5.85 ms ✓ |
| RSA-2048 PSS verify | **8.85 µs** ✓ | 18.23 µs | 27.93 µs | 21.00 µs | 24.06 µs | 59.25 µs | 418.65 µs ✓ |
| RSA-2048 PKCS#1 sign | **206.70 µs** ✓ | 283.80 µs | 288.42 µs | 527.31 µs | 553.41 µs | 1.76 ms | - |
| RSA-2048 PKCS#1 verify | **8.15 µs** ✓ | 17.51 µs | 26.57 µs | 20.10 µs | 23.58 µs | 47.44 µs | - |
| P-256 ECDSA key load, PKCS#8 | **8.01 µs** ✓ | 12.28 µs | 39.54 µs | 12.30 µs | - | 98.68 µs | - |
| P-256 ECDSA key load, SEC 1 | **8.13 µs** ✓ | 10.46 µs | 12.11 µs | - | - | 100.21 µs | - |
| P-384 ECDSA key load, PKCS#8 | **23.32 µs** ✓ | 48.92 µs | 154.49 µs | 278.63 µs | - | 288.94 µs | - |
| P-384 ECDSA key load, SEC 1 | **23.33 µs** ✓ | 48.84 µs | 101.17 µs | - | - | 287.66 µs | - |
| RSA-2048 public key load, SPKI | 956 ns ✓ | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 15.00 µs ✓ | - | - | - | - | - | - |
| ML-DSA-44 key generation | **17.03 µs** ✓ | 28.80 µs | 89.41 µs | - | - | 141.41 µs | 36.38 µs |
| ML-DSA-44 sign | **48.05 µs** ✓ | 88.63 µs | 468.19 µs | - | - | 336.45 µs | 96.98 µs |
| ML-DSA-44 verify | **7.98 µs** ✓ | 27.33 µs | 112.92 µs | - | - | 58.10 µs | 39.06 µs |
| ML-DSA-44 load and verify | **16.68 µs** ✓ | 27.50 µs | 106.37 µs | - | - | 108.10 µs | 39.12 µs |
| ML-DSA-65 key generation | **28.61 µs** ✓ | 48.34 µs | 159.84 µs | - | - | 233.54 µs | 65.32 µs |
| ML-DSA-65 sign | **70.74 µs** ✓ | 135.08 µs | 729.46 µs | - | - | 674.48 µs | 162.53 µs |
| ML-DSA-65 verify | **8.46 µs** ✓ | 45.32 µs | 154.24 µs | - | - | 80.32 µs | 65.94 µs |
| ML-DSA-65 load and verify | **25.33 µs** ✓ | 45.57 µs | 160.62 µs | - | - | 165.27 µs | 67.44 µs |
| ML-DSA-87 key generation | **42.75 µs** ✓ | 76.58 µs | 221.59 µs | - | - | 353.97 µs | 106.02 µs |
| ML-DSA-87 sign | **71.42 µs** ✓ | 173.50 µs | 771.18 µs | - | - | 658.14 µs | 209.03 µs |
| ML-DSA-87 verify | **11.16 µs** ✓ | 71.67 µs | 239.77 µs | - | - | 116.97 µs | 107.40 µs |
| ML-DSA-87 load and verify | **39.47 µs** ✓ | 72.14 µs | 248.80 µs | - | - | 260.92 µs | 107.78 µs |
| SLH-DSA-SHA2-128s key generation | **11.51 ms** ✓ | - | 33.74 ms | - | - | 22.87 ms | - |
| SLH-DSA-SHA2-128s sign | **87.95 ms** ✓ | - | 258.46 ms | - | - | 177.46 ms | - |
| SLH-DSA-SHA2-128s verify | **96.06 µs** ✓ | - | 254.17 µs | - | - | 180.75 µs | - |
| SLH-DSA-SHA2-128f key generation | **180.44 µs** ✓ | - | 564.22 µs | - | - | 358.01 µs | - |
| SLH-DSA-SHA2-128f sign | **4.25 ms** ✓ | - | 12.43 ms | - | - | 8.49 ms | - |
| SLH-DSA-SHA2-128f verify | **266.12 µs** ✓ | - | 756.86 µs | - | - | 509.88 µs | - |
| SLH-DSA-SHAKE-128f key generation | **209.68 µs** ✓ | - | 1.48 ms | - | - | 1.61 ms | - |
| SLH-DSA-SHAKE-128f sign | **4.95 ms** ✓ | - | 34.35 ms | - | - | 37.65 ms | - |
| SLH-DSA-SHAKE-128f verify | **442.95 µs** ✓ | - | 2.02 ms | - | - | 2.31 ms | - |
| SHA-256, 64 B | **71 ns** ✓ | 132 ns | 277 ns | 110 ns | 103 ns | 91 ns | 398 ns ✓ |
| SHA-256, 1350 B | **820 ns** ✓ | 870 ns | 1.02 µs | 853 ns | 836 ns | 838 ns | 4.18 µs ✓ |
| SHA-256, 16 KB | 9.51 µs ✓ | 9.60 µs | 9.74 µs | 9.54 µs | 9.52 µs | **9.50 µs** | 48.17 µs ✓ |
| SHA-512, 64 B | **200 ns** ✓ | 238 ns ✓ | 393 ns | 240 ns | 275 ns | 230 ns | 266 ns ✓ |
| SHA-512, 1350 B | **1.89 µs** ✓ | 2.11 µs ✓ | 2.08 µs | 2.10 µs | 2.57 µs | 2.13 µs | 2.80 µs ✓ |
| SHA-512, 16 KB | **21.83 µs** ✓ | 24.23 µs ✓ | 22.03 µs | 24.14 µs | 29.33 µs | 24.64 µs | 34.00 µs ✓ |
| HMAC-SHA256, 64 B | **185 ns** ✓ | 328 ns | 2.68 µs | 309 ns | 235 ns | 298 ns | 955 ns ✓ |
| HMAC-SHA256, 1350 B | **920 ns** ✓ | 1.08 µs | 3.41 µs | 1.04 µs | 969 ns | 1.05 µs | 4.78 µs ✓ |
| HMAC-SHA384, 64 B | **631 ns** ✓ | 908 ns | 3.28 µs | 889 ns | 1.07 µs | 869 ns | 1.01 µs |
| HMAC-SHA384, 1350 B | **2.32 µs** ✓ | 2.78 µs | 5.01 µs | 2.75 µs | 3.56 µs | 2.80 µs | 3.51 µs |
| HMAC-SHA512, 64 B | **630 ns** ✓ | 936 ns | 3.23 µs | 886 ns | 1.04 µs | 869 ns | 1.02 µs |
| HMAC-SHA512, 1350 B | **2.31 µs** ✓ | 2.78 µs | 5.02 µs | 2.75 µs | 3.33 µs | 2.78 µs | 3.54 µs |
| HKDF-SHA256 extract and expand | **396 ns** ✓ | 620 ns | 3.06 µs | 594 ns | - | 495 ns | 1.57 µs ✓ |
| HKDF-SHA256 expand | **120 ns** ✓ | 263 ns | 2.17 µs | 205 ns | - | 153 ns | 784 ns ✓ |
| HKDF-SHA384 extract and expand | **1.31 µs** ✓ | 1.73 µs | 4.22 µs | 1.79 µs | - | 1.73 µs | 2.11 µs |
| HKDF-SHA384 expand | **424 ns** ✓ | 839 ns | 2.77 µs | 493 ns | - | 454 ns | 1.04 µs |
| HKDF-SHA512 extract and expand | **1.31 µs** ✓ | 1.74 µs | 4.25 µs | 1.78 µs | - | 1.74 µs | 2.07 µs |
| HKDF-SHA512 expand | **411 ns** ✓ | 842 ns | 2.75 µs | 503 ns | - | 452 ns | 1.03 µs |
| HPKE X25519 sender setup | **23.81 µs** | 32.71 µs | - | - | - | 68.50 µs | 76.60 µs |
| HPKE X25519 recipient setup | **17.24 µs** | 32.28 µs | - | - | - | 54.41 µs | 72.33 µs |
| HPKE AES-128-GCM seal, 1350 B | **161 ns** | 358 ns | - | - | - | 569 ns | 3.58 µs |
| HPKE AES-128-GCM open, 1350 B | **211 ns** | 474 ns | - | - | - | 671 ns | 3.80 µs |
| AES-128 header protection | **5 ns** ✓ | 10 ns | - | 11 ns | - | - | - |
| AES-256 header protection | **5 ns** ✓ | 12 ns | - | 13 ns | - | - | - |
| ChaCha20 header protection | **97 ns** ✓ | 115 ns | - | 97 ns | - | - | - |
| full handshake, X25519MLKEM768 | **210.99 µs** | 391.75 µs | 772.41 µs | - | 336.38 µs | - | - |
| full handshake, X25519 | **186.15 µs** | 332.24 µs | 661.31 µs | 395.99 µs | 286.07 µs | - | - |
| full handshake, P-256 | **208.38 µs** | 380.79 µs | 722.30 µs | 384.96 µs | 338.92 µs | - | - |
| full handshake, Ed25519 certificate | **163.65 µs** | 257.65 µs | 721.47 µs | 316.98 µs | 215.60 µs | - | - |
| full handshake, RSA-2048 certificate | **323.83 µs** | 517.59 µs | 823.69 µs | 800.85 µs | 744.85 µs | - | - |
| resumed handshake, X25519 | **72.50 µs** | 161.18 µs | 412.00 µs | 180.29 µs | 105.51 µs | - | - |
| 1 MB transfer, AES-128-GCM | **232.03 µs** | 248.16 µs | 279.69 µs | 295.67 µs | 256.53 µs | - | - |
| 1 MB transfer, AES-256-GCM | **250.04 µs** | 268.21 µs | 300.85 µs | 331.13 µs | 283.50 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **697.20 µs** | 1.05 ms | 772.26 µs | 1.06 ms | 1.82 ms | - | - |
| one record, AES-128-GCM, 64 B | **281 ns** | 358 ns | 741 ns | 356 ns | 396 ns | - | - |
| one record, AES-128-GCM, 256 B | **314 ns** | 405 ns | 778 ns | 392 ns | 396 ns | - | - |
| one record, AES-128-GCM, 1 KB | **466 ns** | 535 ns | 940 ns | 595 ns | 544 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 538 ns | 542 ns | 1.68 µs | **520 ns** | 818 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | 722 ns | 727 ns | 1.84 µs | **702 ns** | 1.42 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.32 µs** | 1.46 µs | 2.27 µs | 1.48 µs | 2.43 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **300 ns** ✓ | 324 ns | - | - | 448 ns | 1.65 µs | 408 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **795 ns** ✓ | 963 ns | - | - | 1.60 µs | 2.75 µs | 3.21 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **4.72 µs** ✓ | 7.52 µs | - | - | 13.30 µs | 14.31 µs | 34.37 µs ◐ |
| SHA3-256, 64 B | **301 ns** ✓ | 329 ns | 539 ns | - | - | 324 ns | 331 ns |
| SHA3-256, 1350 B | **2.68 µs** ✓ | 2.78 µs | 3.02 µs | - | - | 3.09 µs | 3.03 µs |
| SHA3-256, 16 KB | **32.45 µs** ✓ | 32.62 µs | 33.07 µs | - | - | 37.88 µs | 36.35 µs |
| SHA3-512, 64 B | **296 ns** ✓ | 337 ns | 542 ns | - | - | 324 ns | 358 ns |
| SHA3-512, 1350 B | **4.99 µs** ✓ | 5.14 µs | 5.41 µs | - | - | 5.84 µs | 6.39 µs |
| SHA3-512, 16 KB | **59.08 µs** ✓ | 60.82 µs | 61.83 µs | - | - | 70.33 µs | 75.72 µs |
| X-Wing key generation | **12.93 µs** ✓ | - | - | - | - | 77.24 µs | 56.32 µs |
| X-Wing encapsulate | **27.89 µs** ✓ | - | - | - | - | 117.81 µs | 87.93 µs |
| X-Wing decapsulate | **22.26 µs** ✓ | - | - | - | - | 197.09 µs | 111.09 µs |
| Blind RSA-2048 blind | **64.69 µs** | - | - | - | - | 427.68 µs | - |
| Blind RSA-2048 sign | **207.66 µs** | - | - | - | - | 1.78 ms | - |
| Blind RSA-2048 finalize | **10.68 µs** | - | - | - | - | 59.32 µs | - |
| Blind RSA-2048 verify | **8.94 µs** | - | - | - | - | 51.65 µs | - |
| OPRF ristretto255 blind | **41.28 µs** ✓ | - | - | - | - | 49.96 µs | - |
| OPRF ristretto255 evaluate | **32.90 µs** ✓ | - | - | - | - | 39.44 µs | - |
| OPRF ristretto255 finalize | **34.78 µs** ✓ | - | - | - | - | 51.39 µs | - |
| VOPRF P-384 blind | **168.17 µs** ✓ | - | - | - | - | 611.58 µs | - |
| VOPRF P-384 evaluate | **649.49 µs** ✓ | - | - | - | - | 2.61 ms | - |
| VOPRF P-384 finalize | **792.51 µs** ✓ | - | - | - | - | 3.63 ms | - |
| ECVRF edwards25519 prove | **91.60 µs** ✓ | - | - | - | - | 126.07 µs | - |
| ECVRF edwards25519 verify | **74.45 µs** ✓ | - | - | - | - | 144.03 µs | - |
| ECVRF P-256 prove | **105.57 µs** ✓ | - | - | - | - | 424.56 µs | - |
| ECVRF P-256 verify | **113.06 µs** ✓ | - | - | - | - | 546.79 µs | - |
| SPAKE2+ P-256 prover share | **29.53 µs** | - | - | - | - | 309.44 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **130.76 µs** | - | - | - | - | 777.64 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **101.19 µs** | - | - | - | - | 467.17 µs | - |
| SPAKE2+ P-256 verifier key | **77 ns** | - | - | - | - | 124 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.99 ms** | - | 7.96 ms | - | - | 6.18 ms | - |
| Argon2id 64 MiB t=3 p=4 | **65.00 ms** | - | 156.59 ms | - | - | 129.42 ms | - |

</details>

<details>
<summary>Neoverse-V3 · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **38 ns** ✓ | 84 ns | 94 ns | 75 ns | 85 ns | 89 ns | 381 ns |
| AES-128-GCM seal, 1350 B | **373 ns** ✓ | 392 ns | 524 ns | 489 ns | 431 ns | 533 ns | 5.54 µs |
| AES-128-GCM seal, 16 KB | **3.59 µs** ✓ | 3.62 µs | 5.15 µs | 5.03 µs | 4.06 µs | 5.37 µs | 61.75 µs |
| AES-128-GCM open, 32 B | **62 ns** ✓ | 120 ns | 133 ns | 114 ns | 115 ns | 127 ns | 448 ns |
| AES-128-GCM open, 1350 B | **403 ns** ✓ | 436 ns | 528 ns | 500 ns | 457 ns | 569 ns | 5.42 µs |
| AES-128-GCM open, 16 KB | **3.62 µs** ✓ | 3.65 µs | 4.89 µs | 4.84 µs | 4.13 µs | 5.39 µs | 63.05 µs |
| AES-256-GCM seal, 32 B | **41 ns** ✓ | 91 ns | 98 ns | 77 ns | 88 ns | 94 ns | 526 ns |
| AES-256-GCM seal, 1350 B | **430 ns** ✓ | 449 ns | 576 ns | 545 ns | 518 ns | 588 ns | 7.88 µs |
| AES-256-GCM seal, 16 KB | **4.23 µs** ✓ | 4.26 µs | 5.78 µs | 5.72 µs | 5.17 µs | 5.99 µs | 91.11 µs |
| AES-256-GCM open, 32 B | **64 ns** ✓ | 125 ns | 134 ns | 114 ns | 117 ns | 132 ns | 607 ns |
| AES-256-GCM open, 1350 B | **458 ns** ✓ | 487 ns | 587 ns | 554 ns | 532 ns | 623 ns | 7.92 µs |
| AES-256-GCM open, 16 KB | **4.26 µs** ✓ | 4.29 µs | 5.57 µs | 5.51 µs | 5.10 µs | 6.01 µs | 90.43 µs |
| ChaCha20-Poly1305 seal, 32 B | **183 ns** ✓ | 253 ns | 318 ns | 248 ns | 219 ns | 550 ns | 238 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **979 ns** ✓ | 1.37 µs | 1.34 µs | 1.36 µs | 1.96 µs | 3.35 µs | 2.65 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **9.23 µs** ✓ | 13.53 µs | 11.56 µs | 13.53 µs | 20.97 µs | 27.57 µs | 29.62 µs ✓ |
| X25519 | 29.40 µs ✓ | 30.03 µs ◐ | 53.37 µs | 45.47 µs | **29.33 µs** ◐ | 51.64 µs | 70.64 µs ✓ |
| X448 | **269.94 µs** | - | 288.39 µs | - | - | 325.13 µs | - |
| P-256 ECDH | **42.42 µs** ✓ | 46.70 µs | 72.83 µs | 48.33 µs | 51.25 µs | 295.34 µs | 263.35 µs ✓ |
| P-384 ECDH | **153.86 µs** ✓ | 181.87 µs | 1.17 ms | 564.31 µs | 181.09 µs | 860.53 µs | - |
| P-521 ECDH | **251.63 µs** ✓ | 269.59 µs | 2.87 ms | - | - | 636.06 µs | - |
| ML-KEM-768 key generation | **8.88 µs** ✓ | 10.99 µs | 24.76 µs | - | 12.16 µs | 46.84 µs | 35.08 µs |
| ML-KEM-768 encapsulate | **9.82 µs** ✓ | 12.11 µs | 24.82 µs | - | 13.10 µs | 48.99 µs | 33.11 µs |
| ML-KEM-768 decapsulate | **7.40 µs** ✓ | 13.26 µs | 21.17 µs | - | 9.09 µs | 62.92 µs | 35.54 µs |
| ML-KEM-1024 key generation | **12.92 µs** ✓ | 15.86 µs | - | - | - | - | 48.50 µs |
| ML-KEM-1024 encapsulate | **13.61 µs** ✓ | 16.88 µs | - | - | - | - | 44.22 µs |
| ML-KEM-1024 decapsulate | **9.65 µs** ✓ | 19.07 µs | - | - | - | - | 50.35 µs |
| ML-KEM-512 key generation | **5.52 µs** ✓ | 7.28 µs | - | - | - | - | 18.63 µs |
| ML-KEM-512 encapsulate | **6.31 µs** ✓ | 7.79 µs | - | - | - | - | 17.79 µs |
| ML-KEM-512 decapsulate | **5.93 µs** ✓ | 8.84 µs | - | - | - | - | 19.53 µs |
| Ed25519 sign | **6.71 µs** ✓ | 6.95 µs ◐ | 20.04 µs | 15.63 µs | 6.96 µs ◐ | 13.76 µs | 47.38 µs ✓ |
| Ed25519 verify | **23.15 µs** ✓ | 32.62 µs ◐ | 63.73 µs | 37.89 µs | 29.91 µs ◐ | 34.00 µs | 58.24 µs ✓ |
| P-256 ECDSA sign | **9.42 µs** ✓ | 15.09 µs | 18.50 µs | 16.09 µs | 14.64 µs | 70.47 µs | 187.47 µs ✓ |
| P-256 ECDSA verify | **36.82 µs** ✓ | 40.98 µs | - | 44.44 µs | 45.52 µs | 248.26 µs | 459.64 µs ✓ |
| P-256 ECDSA verify, DER signature | **36.84 µs** ✓ | 40.70 µs | 61.63 µs | 44.47 µs | - | 248.04 µs | - |
| P-384 ECDSA sign | **25.78 µs** ✓ | 71.30 µs | 604.99 µs | 303.81 µs | 52.36 µs | 188.58 µs | - |
| P-384 ECDSA verify | **131.37 µs** ✓ | 188.39 µs | - | 546.83 µs | 174.16 µs | 739.03 µs | - |
| P-384 ECDSA verify, DER signature | **131.39 µs** ✓ | 187.77 µs | 513.23 µs | 546.70 µs | - | 738.94 µs | - |
| P-521 ECDSA sign | **62.35 µs** ✓ | 139.17 µs | 1.51 ms | - | - | 145.03 µs | - |
| P-521 ECDSA verify | **218.57 µs** ✓ | 295.50 µs | - | - | - | 503.41 µs | - |
| P-521 ECDSA verify, DER signature | **218.46 µs** ✓ | 294.40 µs | 1.19 ms | - | - | 504.81 µs | - |
| RSA-2048 PSS sign | **497.74 µs** | 510.10 µs | 580.18 µs | 560.08 µs | 893.70 µs | 1.85 ms | 6.04 ms ✓ |
| RSA-2048 PSS verify | **14.21 µs** | 16.43 µs | 25.96 µs | 18.90 µs | 29.17 µs | 62.35 µs | 359.87 µs ✓ |
| RSA-2048 PKCS#1 sign | **496.33 µs** | 508.78 µs | 577.79 µs | 564.53 µs | 893.30 µs | 1.85 ms | - |
| RSA-2048 PKCS#1 verify | **13.62 µs** | 15.82 µs | 24.83 µs | 18.22 µs | 28.55 µs | 48.77 µs | - |
| P-256 ECDSA key load, PKCS#8 | **7.65 µs** ✓ | 9.10 µs | 32.86 µs | 10.67 µs | - | 127.84 µs | - |
| P-256 ECDSA key load, SEC 1 | **7.55 µs** ✓ | 9.07 µs | 9.14 µs | - | - | 127.54 µs | - |
| P-384 ECDSA key load, PKCS#8 | **21.50 µs** ✓ | 47.99 µs | 613.24 µs | 282.77 µs | - | 353.07 µs | - |
| P-384 ECDSA key load, SEC 1 | **21.37 µs** ✓ | 47.97 µs | 580.28 µs | - | - | 351.86 µs | - |
| RSA-2048 public key load, SPKI | 1.55 µs | - | - | - | - | - | - |
| RSA-2048 key pair load, PKCS#8 | 9.73 µs | - | - | - | - | - | - |
| ML-DSA-44 key generation | **22.12 µs** ✓ | 23.84 µs | 71.48 µs | - | - | 144.30 µs | 56.24 µs |
| ML-DSA-44 sign | **51.77 µs** ✓ | 78.14 µs | 406.80 µs | - | - | 433.65 µs | 185.49 µs |
| ML-DSA-44 verify | **7.62 µs** ✓ | 23.15 µs | 83.61 µs | - | - | 59.03 µs | 56.13 µs |
| ML-DSA-44 load and verify | **19.86 µs** ✓ | 23.48 µs | 87.59 µs | - | - | 104.93 µs | 56.22 µs |
| ML-DSA-65 key generation | **37.29 µs** ✓ | 40.38 µs | 122.74 µs | - | - | 231.12 µs | 111.95 µs |
| ML-DSA-65 sign | **81.33 µs** ✓ | 118.84 µs | 625.72 µs | - | - | 600.12 µs | 291.96 µs |
| ML-DSA-65 verify | **9.95 µs** ✓ | 38.18 µs | 126.40 µs | - | - | 83.18 µs | 100.18 µs |
| ML-DSA-65 load and verify | **32.47 µs** ✓ | 38.10 µs | 131.69 µs | - | - | 162.13 µs | 100.29 µs |
| ML-DSA-87 key generation | **58.71 µs** ✓ | 65.93 µs | 174.08 µs | - | - | 335.03 µs | 166.36 µs |
| ML-DSA-87 sign | **91.11 µs** ✓ | 151.62 µs | 740.62 µs | - | - | 656.54 µs | 367.25 µs |
| ML-DSA-87 verify | **13.74 µs** ✓ | 62.72 µs | 194.61 µs | - | - | 120.47 µs | 164.58 µs |
| ML-DSA-87 load and verify | **51.89 µs** ✓ | 62.95 µs | 200.55 µs | - | - | 252.37 µs | 164.64 µs |
| SLH-DSA-SHA2-128s key generation | **9.83 ms** ✓ | - | 30.40 ms | - | - | 21.34 ms | - |
| SLH-DSA-SHA2-128s sign | **74.05 ms** ✓ | - | 228.74 ms | - | - | 166.69 ms | - |
| SLH-DSA-SHA2-128s verify | **76.98 µs** ✓ | - | 222.13 µs | - | - | 156.80 µs | - |
| SLH-DSA-SHA2-128f key generation | **151.87 µs** ✓ | - | 464.96 µs | - | - | 346.79 µs | - |
| SLH-DSA-SHA2-128f sign | **3.62 ms** ✓ | - | 10.99 ms | - | - | 7.92 ms | - |
| SLH-DSA-SHA2-128f verify | **229.77 µs** ✓ | - | 655.79 µs | - | - | 478.55 µs | - |
| SLH-DSA-SHAKE-128f key generation | **413.26 µs** ✓ | - | 1.04 ms | - | - | 1.37 ms | - |
| SLH-DSA-SHAKE-128f sign | **9.95 ms** ✓ | - | 24.11 ms | - | - | 32.70 ms | - |
| SLH-DSA-SHAKE-128f verify | **640.81 µs** ✓ | - | 1.46 ms | - | - | 1.97 ms | - |
| SHA-256, 64 B | 80 ns ✓ | 96 ns | 262 ns | 85 ns | **69 ns** | 71 ns | 294 ns ✓ |
| SHA-256, 1350 B | **689 ns** ✓ | 723 ns | 889 ns | 731 ns | 882 ns | 796 ns | 3.15 µs ✓ |
| SHA-256, 16 KB | **8.02 µs** ✓ | 8.07 µs | 8.23 µs | 8.05 µs | 10.44 µs | 9.32 µs | 36.73 µs ✓ |
| SHA-512, 64 B | **116 ns** ✓ | 142 ns ◐ | 324 ns | 138 ns | 228 ns | 135 ns | 185 ns ✓ |
| SHA-512, 1350 B | **1.10 µs** ✓ | 1.16 µs ◐ | 1.32 µs | 1.17 µs | 2.35 µs | 1.19 µs | 1.95 µs ✓ |
| SHA-512, 16 KB | **12.65 µs** ✓ | 13.24 µs ◐ | 13.40 µs | 13.27 µs | 27.31 µs | 13.56 µs | 22.75 µs ✓ |
| HMAC-SHA256, 64 B | **178 ns** ✓ | 303 ns | 2.47 µs | 223 ns | 180 ns | 237 ns | 715 ns ✓ |
| HMAC-SHA256, 1350 B | **813 ns** ✓ | 940 ns | 3.09 µs | 864 ns | 995 ns | 966 ns | 3.58 µs ✓ |
| HMAC-SHA384, 64 B | **437 ns** ✓ | 575 ns | 2.82 µs | 498 ns | 905 ns | 506 ns | 709 ns |
| HMAC-SHA384, 1350 B | **1.42 µs** ✓ | 1.59 µs | 3.81 µs | 1.53 µs | 3.03 µs | 1.55 µs | 2.47 µs |
| HMAC-SHA512, 64 B | **434 ns** ✓ | 571 ns | 2.82 µs | 493 ns | 903 ns | 512 ns | 709 ns |
| HMAC-SHA512, 1350 B | **1.42 µs** ✓ | 1.59 µs | 3.85 µs | 1.52 µs | 3.03 µs | 1.56 µs | 2.47 µs |
| HKDF-SHA256 extract and expand | **347 ns** ✓ | 468 ns | 2.82 µs | 433 ns | - | 374 ns | 1.18 µs ✓ |
| HKDF-SHA256 expand | **109 ns** ✓ | 203 ns | 2.00 µs | 150 ns | - | 122 ns | 597 ns ✓ |
| HKDF-SHA384 extract and expand | **922 ns** ✓ | 1.07 µs | 3.42 µs | 1.03 µs | - | 998 ns | 1.46 µs |
| HKDF-SHA384 expand | **248 ns** ✓ | 500 ns | 2.34 µs | 294 ns | - | 272 ns | 735 ns |
| HKDF-SHA512 extract and expand | **910 ns** ✓ | 1.06 µs | 3.45 µs | 1.03 µs | - | 1000 ns | 1.45 µs |
| HKDF-SHA512 expand | **243 ns** ✓ | 498 ns | 2.32 µs | 294 ns | - | 275 ns | 735 ns |
| HPKE X25519 sender setup | **31.14 µs** | 33.37 µs | - | - | - | 66.85 µs | 79.66 µs |
| HPKE X25519 recipient setup | **24.62 µs** | 32.81 µs | - | - | - | 53.41 µs | 76.30 µs |
| HPKE AES-128-GCM seal, 1350 B | **395 ns** | 562 ns | - | - | - | 555 ns | 5.49 µs |
| HPKE AES-128-GCM open, 1350 B | **447 ns** | 615 ns | - | - | - | 602 ns | 5.64 µs |
| AES-128 header protection | **7 ns** ✓ | 8 ns | - | 12 ns | - | - | - |
| AES-256 header protection | **7 ns** ✓ | 8 ns | - | 13 ns | - | - | - |
| ChaCha20 header protection | **80 ns** ✓ | 101 ns | - | 92 ns | - | - | - |
| full handshake, X25519MLKEM768 | **237.12 µs** | 301.47 µs | 611.27 µs | - | 281.34 µs | - | - |
| full handshake, X25519 | **206.31 µs** | 258.71 µs | 528.99 µs | 284.59 µs | 242.58 µs | - | - |
| full handshake, P-256 | **232.75 µs** | 292.47 µs | 566.89 µs | 290.23 µs | 286.56 µs | - | - |
| full handshake, Ed25519 certificate | **170.85 µs** | 223.88 µs | 549.12 µs | 265.28 µs | 195.93 µs | - | - |
| full handshake, RSA-2048 certificate | **628.96 µs** | 682.87 µs | 1.00 ms | 754.58 µs | 1.08 ms | - | - |
| resumed handshake, X25519 | **83.58 µs** | 121.61 µs | 349.46 µs | 135.81 µs | 88.91 µs | - | - |
| 1 MB transfer, AES-128-GCM | **543.67 µs** | 549.58 µs | 759.42 µs | 715.27 µs | 607.46 µs | - | - |
| 1 MB transfer, AES-256-GCM | **626.97 µs** | 631.26 µs | 840.93 µs | 802.63 µs | 740.73 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **1.28 ms** | 1.83 ms | 1.60 ms | 1.83 ms | 2.73 ms | - | - |
| one record, AES-128-GCM, 64 B | **248 ns** | 378 ns | 839 ns | 357 ns | 392 ns | - | - |
| one record, AES-128-GCM, 256 B | **395 ns** | 475 ns | 948 ns | 476 ns | 459 ns | - | - |
| one record, AES-128-GCM, 1 KB | **815 ns** | 867 ns | 1.50 µs | 993 ns | 896 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | **542 ns** | 707 ns | 1.38 µs | 687 ns | 821 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **875 ns** | 1.20 µs | 1.63 µs | 1.19 µs | 1.25 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.88 µs** | 2.55 µs | 2.85 µs | 2.53 µs | 3.23 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **367 ns** ✓ | 443 ns | - | - | 400 ns | 724 ns | 407 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **1.16 µs** ✓ | 1.56 µs | - | - | 2.10 µs | 3.57 µs | 2.83 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **9.43 µs** ✓ | 13.72 µs | - | - | 20.70 µs | 28.27 µs | 29.80 µs ◐ |
| SHA3-256, 64 B | **170 ns** ✓ | 203 ns | 438 ns | - | - | 290 ns | 186 ns |
| SHA3-256, 1350 B | **1.50 µs** ✓ | 1.54 µs | 1.95 µs | - | - | 2.73 µs | 1.75 µs |
| SHA3-256, 16 KB | **17.90 µs** ✓ | 18.06 µs | 20.88 µs | - | - | 32.75 µs | 20.91 µs |
| SHA3-512, 64 B | **172 ns** ✓ | 203 ns | 432 ns | - | - | 294 ns | 174 ns |
| SHA3-512, 1350 B | **2.82 µs** ✓ | 2.85 µs | 3.44 µs | - | - | 5.13 µs | 3.13 µs |
| SHA3-512, 16 KB | **33.39 µs** ✓ | 33.51 µs | 38.47 µs | - | - | 61.28 µs | 37.36 µs |
| X-Wing key generation | **15.61 µs** ✓ | - | - | - | - | 60.26 µs | 70.79 µs |
| X-Wing encapsulate | **39.46 µs** ✓ | - | - | - | - | 100.67 µs | 107.32 µs |
| X-Wing decapsulate | **30.47 µs** ✓ | - | - | - | - | 159.18 µs | 138.39 µs |
| Blind RSA-2048 blind | **56.92 µs** | - | - | - | - | 472.87 µs | - |
| Blind RSA-2048 sign | **496.52 µs** | - | - | - | - | 1.87 ms | - |
| Blind RSA-2048 finalize | **14.05 µs** | - | - | - | - | 60.54 µs | - |
| Blind RSA-2048 verify | **13.01 µs** | - | - | - | - | 50.30 µs | - |
| OPRF ristretto255 blind | **40.43 µs** ✓ | - | - | - | - | 48.87 µs | - |
| OPRF ristretto255 evaluate | **32.69 µs** ✓ | - | - | - | - | 41.13 µs | - |
| OPRF ristretto255 finalize | **33.96 µs** ✓ | - | - | - | - | 52.62 µs | - |
| VOPRF P-384 blind | **165.08 µs** ✓ | - | - | - | - | 805.45 µs | - |
| VOPRF P-384 evaluate | **588.48 µs** ✓ | - | - | - | - | 3.49 ms | - |
| VOPRF P-384 finalize | **758.82 µs** ✓ | - | - | - | - | 4.85 ms | - |
| ECVRF edwards25519 prove | **89.17 µs** ✓ | - | - | - | - | 128.30 µs | - |
| ECVRF edwards25519 verify | **71.31 µs** ✓ | - | - | - | - | 146.41 µs | - |
| ECVRF P-256 prove | **95.16 µs** ✓ | - | - | - | - | 612.17 µs | - |
| ECVRF P-256 verify | **100.66 µs** ✓ | - | - | - | - | 792.55 µs | - |
| SPAKE2+ P-256 prover share | **26.37 µs** | - | - | - | - | 459.11 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **118.75 µs** | - | - | - | - | 1.15 ms | - |
| SPAKE2+ P-256 prover confirmation and key | **92.72 µs** | - | - | - | - | 691.36 µs | - |
| SPAKE2+ P-256 verifier key | **70 ns** | - | - | - | - | 79 ns | - |
| Argon2id 16 MiB t=1 p=1 | 6.36 ms | - | 7.35 ms | - | - | **6.10 ms** | - |
| Argon2id 64 MiB t=3 p=4 | **81.18 ms** | - | 107.83 ms | - | - | 90.64 ms | - |
| AES-128-GCM seal, 32 B, without a DIT guard | **38 ns** ✓ | - | - | - | - | - | - |
| AES-128-GCM seal, 1350 B, without a DIT guard | **373 ns** ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 32 B, without a DIT guard | **183 ns** ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 1350 B, without a DIT guard | **980 ns** ✓ | - | - | - | - | - | - |
| X25519, without a DIT guard | 29.40 µs ✓ | - | - | - | - | - | - |
| Ed25519 sign, without a DIT guard | **6.71 µs** ✓ | - | - | - | - | - | - |
| Ed25519 verify, without a DIT guard | **23.02 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA sign, without a DIT guard | **9.44 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA verify, without a DIT guard | **36.82 µs** ✓ | - | - | - | - | - | - |
| one record, AES-128-GCM, 64 B, without a DIT guard | **251 ns** | - | - | - | - | - | - |

</details>

<details>
<summary>Compare build tools, algorithms and proof coverage</summary>

| Library | Build tools beyond rustc | Lacks, of the 25 algorithms benchmarked | Formally verified |
|---|---|---|---|
| rind | [not measured](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost) | none | [aarch64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519, Ed25519 (some CPUs), P-256, P-384, P-521, ML-KEM (some CPUs), X-Wing (some CPUs), ML-DSA, OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs); armv7: AES-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305, SHA-256, HMAC (some operations), X25519, Ed25519, P-256, RSA (some operations); portable: SHA-256, SHA-512, SHA-3, HMAC, HKDF, X25519, Ed25519, ML-KEM, X-Wing (some CPUs); x86_64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519 (some CPUs), Ed25519 (some CPUs), P-256, P-384, P-521, RSA (some CPUs), ML-KEM (some CPUs), X-Wing (some CPUs), ML-DSA (some CPUs), OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs)](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#verified-code) |
| [aws-lc-rs](https://github.com/aws/aws-lc-rs) | [not measured](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost) | XChaCha20-Poly1305 (aws-lc has it, through aws-lc-sys), X448, X-Wing, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [x86_64: SHA-512 (some CPUs)](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#verified-code) |
| [OpenSSL](https://github.com/sfackler/rust-openssl) | [not measured](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost) | XChaCha20-Poly1305, X-Wing, HPKE (OpenSSL has it, but the openssl crate does not), Blind RSA, OPRF, VRF, SPAKE2+ | [none](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#verified-code) |
| [ring](https://github.com/briansmith/ring) | [not measured](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost) | XChaCha20-Poly1305, SHA-3, X448, P-521, ML-KEM, X-Wing, ML-DSA, HPKE, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [none](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#verified-code) |
| [RustCrypto + dalek](https://github.com/RustCrypto) | [not measured](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#build-cost) | none | [none](https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#verified-code) |

</details>
<!-- end comparison -->

[Explore all timings][times] · [Methodology][method] · [Where other libraries win][gaps]

## Supported algorithms

| Use | Algorithms |
| --- | --- |
| Authenticated encryption | AES-128/192/256-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305 |
| Ciphers and key wrapping | AES block, AES-CTR, AES-CBC, AES-KW, AES-KWP, ChaCha20, QUIC header protection |
| Public-key encryption | HPKE, RSA-OAEP |
| Key agreement | X25519, X448, ECDH on P-256, P-384 and P-521 |
| Signatures | Ed25519, ECDSA on P-256, P-384 and P-521, RSA-PSS, RSA PKCS#1 v1.5 |
| Post-quantum signatures | ML-DSA-44/65/87, SLH-DSA (all 12 parameter sets) |
| Key encapsulation | ML-KEM-512/768/1024, X-Wing |
| Hybrid TLS groups in rustls | X25519MLKEM768, secp256r1MLKEM768 |
| Hashes and MACs | SHA-256, SHA-384, SHA-512, SHA-512/256, SHA3-256/384/512, HMAC |
| Key derivation and passwords | HKDF, PBKDF2, Argon2id |
| Protocols | Blind RSA, FROST, OPRF, VOPRF, ECVRF, SPAKE2+, OPAQUE |
| Legacy compatibility | MD5, SHA-1 |

## Use Rind

Rind builds with the Rust toolchain alone. To switch, find your library
below and update `[dependencies]` in `Cargo.toml`. Or use the [Rust API][docs] directly.

### ring

Replace the dependency and keep your `ring` imports.

```toml
ring = { package = "rind-ring", version = "0.17" }
```

### aws-lc-rs

Replace the dependency and keep your `aws_lc_rs` imports.

```toml
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }
```

### rustls

Disable the default provider and install Rind’s provider once at startup.

```toml
rustls = { version = "0.23", default-features = false, features = ["std", "tls12"] }
rind-rustls = "0.23"
```

```rust,ignore
rind_rustls::default_provider().install_default().unwrap();
```

### rcgen

Use `rind_rcgen::KeyPair` to generate keys. Set certificate serial numbers explicitly.

```toml
rcgen = { version = "0.14", default-features = false }
rind-rcgen = "0.14"
```

[ring compatibility][rind-ring] · [aws-lc-rs compatibility][rind-aws-lc-rs] ·
[rustls][rind-rustls] · [rcgen][rind-rcgen] · [All migration guides][switch]

### Rust API

```sh
cargo add rind
```

Sign and verify a message with the [Rust API][docs].

```rust
use rind::ecdsa::{KeyPair, PublicKey, sign, verify};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let key_pair = KeyPair::generate(&sign::P256_SHA256_ASN1)?;
    let signature = key_pair.sign(b"hello")?;

    let encoded = key_pair.public_key().as_ref();
    let public_key = PublicKey::new(&verify::P256_SHA256_ASN1, encoded)?;
    public_key.verify(b"hello", signature.as_ref())?;
    Ok(())
}
```

### With an agent

Paste this into your coding agent in the repository you want to migrate.

```text
Move this repository from ring or aws-lc-rs to rind, following
https://raw.githubusercontent.com/kixel-ai/rind/main/docs/migrating/agent-playbook.md
```

The agent compares builds, benchmarks and tests on a local branch.
For a manual migration, see the [API mapping][migrating].

## Before you depend on it

Proof coverage depends on the operation, CPU and operating system.
Rind was built with AI coding agents. It has had no independent security
audit and has no FIPS 140-3 validation.

### Compared with the alternatives

For FIPS deployments, check [AWS-LC’s certificates][aws-lc-fips] or
[OpenSSL’s validated provider][openssl-fips]. Independent audits have covered
[ring as part of rustls][rustls-audit] and RustCrypto’s
[AES-GCM][rustcrypto-aes-gcm] and [ChaCha20-Poly1305][rustcrypto-chacha].

## Security

[Report a vulnerability privately][security] or start a review with the
[threat model][audit]. [Testing][testing] covers known vectors, comparisons
against independent implementations and checks for secret-dependent branches
and memory accesses. Argon2id uses the data-dependent addressing its standard
specifies.

### Wiping keys

Rind wipes keys, keyed state and private-key-derived heap scratch on drop.
This limits how long secrets stay in freed memory. Messages, digest contexts
and stack copies generally remain untouched.

### Data-independent timing

On Arm CPUs with DIT, Rind enables it while handling secrets and restores
it on return. To pay that cost once per batch, hold a guard on the calling
thread.

```rust
let _dit = rind::cpu::Dit::hold();
```

## Supplying randomness

No rind call takes a random source: every random byte rind draws comes from
[getrandom](https://docs.rs/getrandom/0.4) 0.4's `getrandom::fill`. An
application that treats its CSPRNG as a port, as a sandbox, a JavaScript
host, or a hexagonal design does, plugs its source into getrandom once for
the whole build, and rind then makes no system call for randomness of its
own.

- To draw from a JavaScript host's Web Crypto (`crypto.getRandomValues`,
  in the browser or Node 19 or later, on `wasm32-unknown-unknown`), turn on
  getrandom's `wasm_js` feature:
  `getrandom = { version = "0.4", features = ["wasm_js"] }`.
- To draw from the application's own source, on any target, use getrandom's
  custom backend, which calls a function the application defines. Set its
  cfg for the whole build, in `.cargo/config.toml` (or as `RUSTFLAGS`):

  ```toml
  [build]
  rustflags = ['--cfg', 'getrandom_backend="custom"']
  ```

  Cargo reads rustflags from one place only: `CARGO_ENCODED_RUSTFLAGS`,
  then `RUSTFLAGS`, then a `[target]` table's, then `[build]`'s, so either
  variable set in CI drops this cfg, and getrandom quietly draws from the
  operating system again.
  Put the cfg wherever the build takes its flags from.

  Then, with `getrandom = "0.4.4"` as a dependency (earlier 0.4 releases
  fail to compile on `wasm32-unknown-unknown` when `wasm_js` is also on, as
  `rind-ring`'s `wasm32_unknown_unknown_js` feature turns it on), define the
  function once, in the binary:

  ```rust
  #[unsafe(no_mangle)]
  unsafe extern "Rust" fn __getrandom_v03_custom(
      dest: *mut u8,
      len: usize,
  ) -> Result<(), getrandom::Error> {
      // SAFETY: getrandom passes `len` writable bytes, which may be
      // uninitialized, so they are zeroed before becoming a slice.
      let buf = unsafe {
          core::ptr::write_bytes(dest, 0, len);
          core::slice::from_raw_parts_mut(dest, len)
      };
      fill_from_port(buf)
  }

  // The application's CSPRNG, which must fill all of `buf` or fail.
  fn fill_from_port(buf: &mut [u8]) -> Result<(), getrandom::Error> {
      unimplemented!("fill {} bytes from the host", buf.len())
  }
  ```

  A build that sets the cfg without defining the function fails to link.

Keys can also come from bytes the application supplies, with no draw at
all, through constructors such as `ed25519::KeyPair::from_seed`,
`ml_dsa::KeyPair::from_seed`, `kem::DecapsulationKey::from_seed` (ML-KEM
and X-Wing), `vrf::KeyPair::from_seed`, `hpke::PrivateKey::derive`,
`agreement::PrivateKey::from_scalar`, and
`ecdsa::KeyPair::from_scalar_and_public_key`. ML-KEM can also
encapsulate from 32 fresh random bytes the caller draws, with
`kem::Message::from_random_bytes(&mut bytes).encapsulate(&key)` in place of
`EncapsulationKey::encapsulate`'s own draw. The other calls that need
fresh randomness, such as signing with ECDSA, ML-DSA, or RSA-PSS,
encapsulating with X-Wing, or sealing with a random nonce, still draw
through getrandom: none has a variant taking the nonce or salt from the
caller, since a reused or biased ECDSA nonce leaks the key.

## Versions

Rind requires Rust 1.90 or later. Before 1.0, minor releases can break the
API. Patch releases preserve it. Each adapter tracks the version of the
library it supports. See [stability][stability], [supported releases][supported-versions],
[platforms][platforms] and [x86-64 CPU compatibility][compatibility].

## Contributing

[Build and test Rind][contributing] · [Browse the roadmap][quests] ·
[Architecture][architecture] · [Algorithm sources][algorithms] · [Launch post][launch-post]

## Built on great work

Rind began as a fork of Joe Birr-Pixton’s [Graviola]. Its Rust-only build
and API design shaped Rind. [aws-lc-rs] is our reference for behavior and
performance. We build on the work of [s2n-bignum], [PyCA][pyca],
[HACL\*], [libcrux], [fiat-crypto] and [many other contributors][sources].

## License

Rind’s own code is available under Apache-2.0 OR ISC OR MIT-0. Third-party
code retains its original licenses, listed in [LICENSE].

[lean]: https://lean-lang.org/
[theorem]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmApi.lean
[ct-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Asm.lean
[bounds-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Update.lean
[wipe-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/VgMlKem768Ct.lean
[coverage]: https://rind.kixel.me/verified
[times]: https://rind.kixel.me/benchmarks
[method]: https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#methodology
[trust]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md#trust-base
[switch]: https://rind.kixel.me/from
[Graviola]: https://github.com/ctz/graviola
[aws-lc-rs]: https://github.com/aws/aws-lc-rs
[aws-lc-fips]: https://github.com/aws/aws-lc/blob/main/crypto/fipsmodule/FIPS.md#validations
[openssl-fips]: https://openssl-library.org/source/
[rustls-audit]: https://github.com/rustls/rustls/blob/main/audit/TLS-01-report.pdf
[rustcrypto-aes-gcm]: https://github.com/RustCrypto/AEADs/tree/master/aes-gcm#security-notes
[rustcrypto-chacha]: https://github.com/RustCrypto/AEADs/tree/master/chacha20poly1305#security-notes
[s2n-bignum]: https://github.com/awslabs/s2n-bignum
[pyca]: https://github.com/pyca
[HACL\*]: https://github.com/hacl-star/hacl-star
[libcrux]: https://github.com/cryspen/libcrux
[fiat-crypto]: https://github.com/mit-plv/fiat-crypto
[docs]: https://docs.rs/rind/
[LICENSE]: https://github.com/kixel-ai/rind/blob/main/LICENSE
[rind-rcgen]: https://github.com/kixel-ai/rind/tree/main/rind-rcgen
[rind-rustls]: https://github.com/kixel-ai/rind/tree/main/rind-rustls
[rind-ring]: https://github.com/kixel-ai/rind/tree/main/rind-ring
[rind-aws-lc-rs]: https://github.com/kixel-ai/rind/tree/main/rind-aws-lc-rs
[quests]: https://github.com/kixel-ai/rind/blob/main/quest/README.md
[launch-post]: https://moq.dev/blog/rind/
[contributing]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md
[supported-versions]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md#supported-versions
[security]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md
[migrating]: https://github.com/kixel-ai/rind/blob/main/docs/migrating/guide.md
[gaps]: https://github.com/kixel-ai/rind/blob/main/docs/benchmarks.md#known-gaps
[testing]: https://github.com/kixel-ai/rind/blob/main/TESTING.md#primitives
[proofs]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md
[algorithms]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md
[sources]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md#sources
[platforms]: https://github.com/kixel-ai/rind/blob/main/docs/platforms.md
[compatibility]: https://github.com/kixel-ai/rind/blob/main/docs/compatibility.md
[architecture]: https://github.com/kixel-ai/rind/blob/main/docs/architecture.md
[audit]: https://github.com/kixel-ai/rind/blob/main/docs/audit/overview.md
[stability]: https://github.com/kixel-ai/rind/blob/main/docs/stability.md
