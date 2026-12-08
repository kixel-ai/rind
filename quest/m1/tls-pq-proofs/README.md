# TLS 1.3's post-quantum operations earn the strict ✓

## Goal

Every post-quantum operation a TLS 1.3 handshake through rind-rustls runs earns `benchmarks/verified.toml`'s strict ✓ on the hot x86_64 and aarch64 tiers, so a handshake's key exchange and certificate signatures are proven end to end. That is ML-KEM-512, -768, and -1024 key generation, encapsulation, and decapsulation, behind the `X25519MLKEM768`, `SECP256R1MLKEM768`, and `MLKEM1024` groups, and ML-DSA-44, -65, and -87 one-shot key generation, signing, and verification, for certificates.

Non-goals: X-Wing and the CFRG hybrids, which TLS doesn't use; ML-DSA's streaming `Signer` and `Verifier`, which rind-rustls never calls; armv7 and the other cold tiers ([m5](/quest/m5/README.md)); and the handshake's classical pieces (RSA verification, ChaCha20-Poly1305).

## Plan

Planned with the maintainer on 2026-12-07 (`/quest-plan`): ✅ rank these proofs above all non-urgent work, in m1 (rejected: m0, which would put long proofs ahead of the CI and nightly fixes that every proof agent depends on; dropping the reprioritization). ✅ TLS's post-quantum path only (rejected: adding the streaming ML-DSA API or X-Wing).

Two claimed m4 quests carry the rest of this goal. A claimed quest cannot move, so they stay in m4 and land on their own:

- [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) proves the glue around verified-garbage's ML-KEM-768 routines: encapsulation on every x86_64 CPU and on aarch64 with the SHA-3 instructions, and key generation and decapsulation with AVX-512.
- [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) proves the portable arithmetic that x86_64 runs without AVX2.

Once those land, the only assumption left in every ML-KEM and ML-DSA entry is the one this epic's children remove: the sampling loops finish, and for ML-DSA verification, the expansion cache behaves.
