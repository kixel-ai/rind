# SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend

## Goal

SHA-1, and HMAC and HKDF over it, earn the ✓ on every x86_64 and aarch64 tier, for the legacy APIs that still take it (RSA verification, OAEP, and HMAC). The merged report marks portable SHA-1 and HMAC-SHA1 as verified. Both the portable and microcontroller translations use the compression proof for full blocks and padding. `Rind/Portable/Sha1Compress.lean` proves `low/generic/sha1.rs` ([kixel-ai/rind#1853](https://github.com/kixel-ai/rind/pull/1853)). PBKDF2-SHA1 is out of scope; it belongs to whichever quest adds `pbkdf2-*` rows to `benchmarks/verified.toml`.

## Plan

Maintainer decisions (2026-12-13, [kixel-ai/rind#1853](https://github.com/kixel-ai/rind/pull/1853)): split per tier, one PR per child quest (rejected: one XL plan); cut PBKDF2 from the Goal (rejected: keeping it with partial coverage, since on aarch64 with the crypto extension `Pbkdf2::sha1()` runs verified-garbage's routine under `Rind/Aarch64/VgPbkdf2.lean`'s axioms).

Rules shared by every child:

- Each tier enters as the x86_64 and aarch64 `ShaBlocks` hypotheses' SHA-1 half does today and retires its case, as `Rind/Portable/Sha1Compress.lean` retired the portable and microcontroller ones. Its round, window, and `Rind/HolSha1.lean` fold lemmas are the pattern for the Aeneas routes.
- Define the SHA-1 instruction models from pyca/verified-garbage's cosimulated TCB functions (x86_64 `sha1Rnds4` and `sha1Msg2` in `TCB/X86_64/Sse.lean`; aarch64 `sha1c`/`sha1p`/`sha1m`, `sha1h`, `sha1Su0` and `sha1Su1` in `TCB/AArch64/Simd.lean`) rather than new manual transcriptions. Add an instruction the TCB lacks, such as `sha1msg1` or `sha1nexte`, to that TCB with its cosimulation.
- State the leakage contract of each assembly proof: which pointers, lengths and the stack pointer are public, and that no address or branch depends on the message or state.
- Upstream: offering this work to awslabs/s2n-bignum belongs to [upstream-reports](/quest/m5/upstream-reports.md), parked in m5; this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
