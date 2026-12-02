# [S] Decide the E-core gaps desktop's next benchmark run shows

## Goal

`benchmarks/data/desktop.json` holds a collection that timed both of `desktop`'s core types, and `benchmarks/gaps.toml` holds a decision for every gap it shows on the E-cores, so the next report refresh renders instead of failing on them.

## Plan

The draft imports the 2026-12-02 collection at `af913bd03`, with 676 rows each on CPUs 6–7 and 22–23. The ten E-core gaps from the first collection all recur. P-521 DER verification also takes 1.22× OpenSSL's time. CPUs 20–23 share L2, so the run's 0.03 other busy CPUs on the reserved E-cores measures only occupancy on CPUs 22–23. [First collection](https://github.com/kixel-ai/rind/pull/1234)

The report applies the earlier ChaCha20-Poly1305 decision to the 32 B E-core gap and keeps the P-384 signing and SHA-512 reasons on both core types. SHA-384/512 HMAC and HKDF extend the same instruction-timing decision. The existing verified-garbage AES-GCM comparison applies to the P-cores. The E-cores' fastest AES-GCM baseline is aws-lc-rs. [ChaCha20-Poly1305 comparison](https://github.com/kixel-ai/rind/pull/1166)

## Waiting

- Maintainer: Should the repeated E-core AES-GCM lead for aws-lc-rs get a speed follow-up? AES-256-GCM takes 1.14–1.15× at 1350 B, AES-128/256 takes 1.23–1.36× at 16 KB, and the rustls bulk rows take 1.22–1.25×.
  - Compare the kernels on both core types (Recommended) - time aws-lc-rs's path under rind's glue at both sizes and use the rustls bulk rows to check end-to-end impact.
  - Keep the recorded reason - retain the BoringSSL kernel with the measured gaps documented.
- Maintainer: Should the repeated P-521 gaps on the E-cores get a speed follow-up? ECDH, signing, and both verify formats take 1.22–1.35× the fastest rival there, with ratios of 0.77–1.01× on the P-cores.
  - Profile P-521 on both core types (Recommended) - separate fixed-base multiplication, variable-base multiplication, and API costs before proposing a replacement.
  - Keep the recorded reason - retain the s2n-bignum point arithmetic and check the next refresh.
- Maintainer: Should the repeated RSA-2048 signing gaps reopen the AVX-IFMA investigation? Both padding modes take 1.41–1.42× OpenSSL on the E-cores and 0.86–0.89× on the P-cores.
  - Run the OpenSSL capability A/B (Recommended) - check whether AVX-IFMA explains the lead before porting code.
  - Keep the recorded reason - revisit only when a later refresh or caller profile adds evidence.
