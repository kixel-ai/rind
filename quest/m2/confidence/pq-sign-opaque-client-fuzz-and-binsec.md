# [M] BINSEC checks AES-GCM's GHASH on aarch64

## Goal

`admin/ct-binsec` finishes AES-GCM on aarch64, the CPUs without the crypto extension that run aws-lc's NEON GHASH, in a scheduled run's 480 s, so `ct_binsec_aes_gcm` runs on every backend and `AUDIT.md` no longer lists it as unchecked.

## Plan

The maintainer selected a Lean leakage proof of the emitted NEON GHASH routine. Use its contract to stub GHASH in BINSEC and check the caller within 480 seconds. A cheaper BINSEC lift for byte-lane `pmull` was rejected. [Maintainer decision](https://github.com/kixel-ai/rind/pull/1447#issuecomment-7395269902)
