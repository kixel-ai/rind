# Vision

Nobody will use AI-written cryptography if it's unproven vibe slop. `rind` aims to be the fastest, formally verified implementation of every mainline crypto algorithm—replacing `ring` and `aws-lc-rs` in Rust first, then `OpenSSL` and `BoringSSL` long term—by proving everything we ship in Lean and minimizing LLM-generated axioms toward zero.

Cryptography fits LLMs because correctness and constant time are math. We collapse the tradeoff between fast C (`OpenSSL`, `BoringSSL`, `aws-lc-rs`, `ring`) and slow verified code (`HACL*`/`libcrux`): LLMs can hyper-optimize Rust and assembly no human team would maintain, and Lean can prove every path so you trust only its kernel and a tiny audited foundation—never the LLM.

## North star

- **Prove everything; drive LLM axioms to zero.** Prove every path from Rust API to emitted bytes (correctness, panic freedom, memory safety, constant time, key zeroing)—hot-tier TLS 1.3, QUIC, and PQ on x86-64/AArch64 first, then cold tiers. A `✓` means functional correctness and panic freedom resting only on audited upstreams plus tiny maintainer-signed declarations on `rind.kixel.me` (constant time is tracked alongside it). Never rely on an unreviewed verifier fork to earn a `✓`; an honest `?` beats widening trust.
- **Beat the C giants, fairly.** Outrun every C and Rust library on real public APIs. Zero C, fast builds, `no_std`, and portable WASM are a bonus.
- **Win Rust, then displace C.** Strict-parity adapters make leaving `ring`, `aws-lc-rs`, or `rustls`'s C providers a one-line swap or agent prompt; native callers get a monomorphic API where misuse fails to compile and an audit before 1.0. Once fully proven and trusted in Rust, expand to replace `OpenSSL` and `BoringSSL`.

## Bold bets

- **Proof-unlocked specialization.** Specialize kernels by CPU, ISA, and payload size (short QUIC packets, microarchitecture-specific paths, zero-alloc PQ) where hand-maintained C leaves speed on the table.
- **Shrink trusted Lean and LLVM trust.** Monomorphic Rust deletes hand-models; one ABI rule per arch; verified asm replaces hot SIMD intrinsics; upstream-grounded specs; binary proofs cover key wipes and CT leaves.
- **Rattle eventually.** Stay on Rust + Aeneas/Lean until `rind` builds enough confidence and Rattle is maintained—then evaluate verified compilation to pull `rustc`/LLVM out of the TCB.
- **Compiler-speed proofs.** Make incremental Lean proofs iterate in minutes, not hours.

## Anti-goals & deferrals

- **Stay focused on mainline crypto.** Prioritize TLS 1.3, QUIC, WebRTC/DTLS, and PQ (`ML-KEM`, `ML-DSA`, `X-Wing`, HPKE), with legacy only where protocols need it. Don't revive cut niche protocols (FROST, OPRF/OPAQUE, SPAKE2+, ECVRF, blind RSA) or Curve448; leave out standalone schemes lacking callers and audited specs (Argon2id, SLH-DSA) until worth the proof budget. New primitives or batch APIs need a caller, measured gain, and proof plan.
- **Rust-first until proven.** Hold off on non-Rust bindings (Python, Dart/Flutter, OpenSSL C provider) until the core is proven; don't revive OpenMLS or RustCrypto trait sprawl, and add no versioned third-party features.
- **No un-sponsored FIPS 140-3.** Not a 1.0 gate; skip FIPS/ACVP certification unless sponsored (keep ACVP test vectors).
- **No proof theater.** Never count unaudited LLM axioms, specs, or ISA models toward `✓`, write new HOL Light proofs, add a `proof` feature, or loosen rules for a `✓` quota.
- **No low-ROI ceremony or over-hardening.** Keep Lean, vectors, fuzzing, and deterministic CT; skip `cargo-mutants`, flaky coverage, Kani, noisy VM timing, QEMU matrices, WASM SIMD/WebCrypto, and unmeasured hardware tweaks.
