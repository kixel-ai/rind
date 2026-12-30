# [S] Discharge open assumptions on x86_64 AES-GCM theorems

## Goal

Every pinned theorem behind x86_64's TLS 1.3 AES-GCM rows in `benchmarks/verified.toml` (`aes128-gcm/*`, `aes128-gcm-open/*`, `aes256-gcm/*`, `aes256-gcm-open/*`, `aes128-gcm-sealer/*`, `aes256-gcm-sealer/*`) leaves no open assumption, without loosening the checker.

Non-goals: retiring hand models (tracked in [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md) and [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ keep [#2494](https://github.com/kixel-ai/rind/pull/2494)'s checker strict: compose closed theorems in Lean, pin constructor theorems, and reduce CPU checks to reviewed `ENVIRONMENT` checks (rejected: loosening the Python checker).

One assumption is left, `RunsVaesAesGcm` (`proofs/Rind/X86_64/AesGcmVaes.lean`), on `aes_gcm_new` and `aes_gcm_sealer`. The seals and opens list `KeyReady` only because `aes_gcm_new`, which establishes it, is open. One part of `RunsVaesAesGcm` is more than CPU checks:

- **`HaveVaesAvx2ForAesGcm.avx_movbe`** returns a token and reads nothing: a quote-checked `def`, or an `ENVIRONMENT` entry the maintainer approves.

If a disjunction over tiers still leaves `RunsAesGcm` open, pin a theorem per tier that proves it beside the general ones.

Verify with `admin/prove lean --changed`, refresh `benchmarks/lean-proofs.json` [as its rules say](/CONTRIBUTING.md#benchmark-proof-marks) and `docs/benchmarks.md`, and run `admin/test-lean-dependencies`, `admin/bench-report-test` and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace x86_64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - owns these proofs' code
