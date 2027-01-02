# The hot tiers get the speedups nobody has taken yet

## Goal

For new `x86_64`, `aarch64` and TLS 1.3 speed work, measure the hardware or provider cost that limits the public API. Keep only measured improvements and prove every shipped kernel in Lean. A lead over a competitor alone is insufficient.

The [private-key operation measurements](/benchmarks/private-key-operations.md) cover RSA key generation. The [end-to-end MoQ profile](https://github.com/kixel-ai/rind/pull/1244) measured packet protection and connection authorization. Ship improvements that hold up at the caller or record the measured reason to stop.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit) ✅ use hardware rooflines for new work and keep `m1`/`m2` verification ahead of performance. The alternatives were chasing only gaps above 10% against aws-lc-rs or moving performance ahead of verification. Existing pre-audit quests keep their settled plans.

For each new quest, cite the [reported baseline](/docs/benchmarks.md) and derive the bound for the actual instruction mix. Where a rate is unknown, measure it in Step 1 before editing. Count shared execution resources together and take the maximum of independent resource and dependency bounds, including L1/L2 traffic. Compare cycles per payload byte using measured core cycles, never advertised clock speed. For TLS count required allocations and copies separately from avoidable work.

Record profiles, remaining headroom and paired `swole` results against `main`, aws-lc-rs and relevant OpenSSL/BoringSSL in the PR. If measurements rule out a useful gain, document the limiting resource and leave the code alone. Follow [AGENTS.md](/AGENTS.md) for proofs and tests. New kernels require Lean correctness, panic freedom and assembly constant time over audited ISA semantics in the same PR. Preserve trust disclosures and wipes. Cosimulation alone cannot qualify a fast path. Do not extend `s2n-bignum` or any trusted verifier.

Decided 2026-11-28 (maintainer, /quest-plan): ✅ include MoQ alongside existing APIs. Re-profile packet protection and connection authorization on a compatible MoQ revision. Revisit a public batch API only if a caller and new end-to-end evidence justify it. (The separate Zen 2 comparison in deleted `quest/m3/quic-path.md` was dropped by the maintainer on 2026-12-10 during the backlog audit: stale wait since `rind 0.1.13`, and `< 256 B` `Avx` AES-GCM dispatch was measured with VAES disabled in [the short-record sweep](https://github.com/kixel-ai/rind/pull/1865), leaving Vale thresholds unchanged until tested on pre-VAES hardware.) Done 2026-11-29 ([kixel-ai/rind#1244](https://github.com/kixel-ai/rind/pull/1244)), a measured absence (✅ delete the quest; rejected: keep it for an AMD profile): on `desktop`'s P-cores rind is 16% of each `echo_quic` endpoint, 1.7-2.2x faster than aws-lc-rs at QUIC packet sizes, and `moq-auth`'s verifies run 1.24-1.39x faster than aws-lc-rs's, so neither shows a cost worth a change. Don't repeat the profiling without a new MoQ workload.

Decided 2026-11-28 (maintainer, /quest-plan): ✅ pair the remaining hot-tier algorithm speedups with their formal verification routes across TLS 1.3/QUIC, PQ, symmetric modes, and protocols (amended 2026-12-16 & 2026-12-22: VG routines are **unaudited `?`**, never `✓`, until grounded on Sail/Kraken and audited specs; every `m5/speed` change must obey `AGENTS.md`'s 3% simplicity-vs-proof rule, minimize untrusted Lean LOC, and preserve maintainer signatures and local HOL Light replays for any `✓` path).

Decided 2026-11-12 (maintainer, /quest-audit). None of the three shows as a gap in docs/benchmarks.md: no report host has the cores the first is about, the second is past what aws-lc-rs does, and the report times ML-DSA on no host. The cold tiers' speed was m3's, and has landed.

- ✅ Measure before keeping 512-bit kernels off Intel cores that downclock for them (decided 2026-11-15, closing [kixel-ai/rind#788](https://github.com/kixel-ai/rind/pull/788#issuecomment-6886973266), replacing this list's adopt-it-unmeasured decision). No host here has such a core, so rind runs its 512-bit kernels there unmeasured, as [docs/platforms.md](/docs/platforms.md) says; no quest.
- ✅ Ed25519 verification with half-size scalars, for single signatures only (rejected: a batch verification API too; neither). Nothing rind serves verifies in batches, and a batch API accepts a different set of signatures unless it is built with care.
- ML-DSA keys expand once, which needed no decision: it is the same API doing less work.

The [December mldsa-native comparison](../../../benchmarks/mldsa-native-december.md) found faster bare rejection sampling on x86_64 and AArch64. The transforms were close, and AArch64 norm checking was faster in isolation. [awslabs/s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500)'s AArch64 `rej_uniform` measured 4–6% faster on keygen and load + verify, but its port was reverted from rind's fork to keep the sampler unmodified upstream's: [upstream-updates](/quest/m1/upstream-updates.md) takes it once upstream merges it. mldsa-native `e9e232d6`'s no-rejection path on top of it gains another 2–4%, which did not justify porting its proof.

Considered and left out, so don't raise them again without new evidence:

- [Specializing AES-GCM dispatch by CPU tier and key size](/benchmarks/aead-key-ops.md). Short x86_64 seals improved, but key setup and drop slowed on every CPU tested and Apple silicon saw no consistent short-packet gain.
- [Trimming rind-rustls's TLS 1.3 allocations and copies](/benchmarks/tls13-provider-overhead.md). rustls 0.23's traits require all but one of its 41 allocations in a handshake, and what could go is under 1% of the time on Zen 3+ and Zen 5.
- An RSA tier on AVX-IFMA. On Arrow Lake, disabling it in OpenSSL 3.5.9 made RSA-2048 signing take 1.85–1.86× as long on E-cores and 0.87–0.90× as long on P-cores. A signing thread can run on either type, and OpenSSL's dual CRT kernel improved E-core latency at a P-core cost. Revisit with measurements of a kernel that also holds up on P-cores. [Measurements and dispatch](/benchmarks/arrow-lake-rsa2048-ifma.md)
- A batch API for Ed25519, as above.
- RSA key generation on armv7, 1.34 to 1.93 times aws-lc-rs's time in docs/benchmarks.md: nobody generates RSA keys on a 32-bit board often enough to care.
- wasm's simd128 and riscv64's vector crypto have no consumer here. We also lack a measurement host for the latter. AArch64 already uses SVE2 for ChaCha20-Poly1305.
- Re-measuring and retuning the Intel (`705 B` seal, `449 B` open) and Zen 4 (`865 B` seal, `577 B` open) ChaCha20-Poly1305 IFMA and `aead_sealer` `VG_FROM` byte cutoffs after [PR #3158](https://github.com/kixel-ai/rind/pull/3158) landed the single-boundary MCDT fix (decided 2026-12-30, maintainer, `/quest-plan` 24h PR audit: ✅ drop `quest/m5/speed/x86-vg-mcdt-single-boundary.md` instead of tracking post-`#3158` byte-cutoff micro-tuning, rejected: keeping the quest open or folding the micro-tuning sweep into the ISA two-tier audit, since landed in [#3080](https://github.com/kixel-ai/rind/pull/3080)). `#3158` already landed the real `-1,100`-LOC single-boundary MCDT cleanup and confirmed Zen 5's existing cutoffs; revisit Intel/Zen 4 cutoffs only if a published benchmark regression warrants it.

