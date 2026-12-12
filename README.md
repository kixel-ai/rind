<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark.svg">
    <img width="160" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark-light.svg" alt="rind">
  </picture>
</p>

<p align="center">
  <strong>Fast crypto. Proven in Lean.</strong><br>
  A cryptography library for Rust, with a rustls provider and replacements for ring and aws-lc-rs.
</p>

<p align="center">
  <a href="https://rind.kixel.me">Website</a> ·
  <a href="https://rind.kixel.me/verified">Proofs by CPU</a> ·
  <a href="https://rind.kixel.me/benchmarks">Benchmarks</a> ·
  <a href="https://docs.rs/rind/">API docs</a> ·
  <a href="https://crates.io/crates/rind">crates.io</a>
</p>

## What does Lean prove?

[Lean][lean] checks a mathematical proof that Rind’s optimized code matches
the standard for **every input** the theorem covers. That includes the cases
where the API must return an error.

Take [X25519][x25519], a key exchange used in TLS. The
[`x25519_agree` theorem][theorem] covers every sequence of bytes a peer can
send as a public key on x86-64 and Arm64.

| Peer input or result | What Rind does |
| --- | --- |
| Peer key is shorter or longer than 32 bytes | Rejects it |
| Shared secret is all zeros | Rejects it |
| Otherwise | Returns the exact 32 bytes specified by RFC 7748 |

[Charon and Aeneas][proofs] translate Rind’s Rust into Lean. The proofs
connect that Rust to the optimized assembly it calls. A separate check
compares the assembly in the build with the proven instructions, byte for byte.

[Browse coverage by operation and CPU][coverage] · [See the assumptions][trust] · [Run the proofs][proofs]

## Benchmarks

<!-- comparison: `admin/bench-report render` writes this table -->
Rind was fastest in **564 of 710** benchmarks and within 10% of the fastest in **679 of 710**.
Each comparison times the same operation on the same CPU.

Median time for one X25519 key exchange. Lower is better.

| CPU | rind | aws-lc-rs | ring | RustCrypto + dalek | OpenSSL |
|---|---:|---:|---:|---:|---:|
| AMD Ryzen 9 5900XT | 25.63 µs | 25.97 µs | 48.22 µs | 52.74 µs | 51.66 µs |
| Intel Core Ultra 7 270K Plus | 16.44 µs | 19.73 µs | 35.70 µs | 35.52 µs | 34.15 µs |
| AMD Ryzen 9 9950X | 12.08 µs | 16.92 µs | 33.02 µs | 36.58 µs | 34.18 µs |
| Apple M4 | 16.39 µs | 17.66 µs | 24.28 µs | 28.21 µs | 36.00 µs |
| Apple M5 Pro | 15.67 µs | 17.02 µs | 23.38 µs | 26.71 µs | 28.87 µs |

<details>
<summary>Compare algorithms, build tools, proof coverage and speed</summary>

| Library | Build tools beyond rustc | Lacks, of the 24 algorithms benchmarked | Formally verified | Fastest, or within 10% |
|---|---|---|---|---|
| rind | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [aarch64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519, Ed25519 (some CPUs), P-256, P-384, P-521, ML-KEM (some operations), X-Wing (some CPUs, some operations), ML-DSA, OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs); armv7: AES-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305, SHA-256, HMAC (some operations), X25519, Ed25519; portable: SHA-256, SHA-512, SHA-3, HMAC, HKDF; x86_64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519, Ed25519 (some CPUs), P-256, P-384, P-521, RSA (some operations), ML-KEM (some CPUs, some operations), ML-DSA (some CPUs), OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [679 of its 710 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [aws-lc-rs](https://github.com/aws/aws-lc-rs) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305 (aws-lc has it, through aws-lc-sys), X-Wing, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [x86_64: SHA-512 (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [113 of its 530 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [ring](https://github.com/briansmith/ring) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, SHA-3, P-521, ML-KEM, X-Wing, ML-DSA, HPKE, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [56 of its 335 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [RustCrypto + dalek](https://github.com/RustCrypto) | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [44 of its 568 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |
| [OpenSSL](https://github.com/sfackler/rust-openssl) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, X-Wing, HPKE (OpenSSL has it, but the openssl crate does not), Blind RSA, OPRF, VRF, SPAKE2+ | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) | [31 of its 490 times](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#speed) |

</details>
<!-- end comparison -->

[Explore all timings][times] · [Methodology][method] · [Where other libraries win][gaps]

## Install

```sh
cargo add rind
```

Rind builds with Rust alone, including when you cross-compile. No C compiler,
CMake, NASM or Perl required. [Compare build times and binary sizes][build-cost].

### Directly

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

### With rustls

Disable rustls’s default features to leave out aws-lc-rs.

```toml
[dependencies]
rustls = { version = "0.23", default-features = false, features = ["std", "tls12"] }
rind-rustls = "0.23"
```

Install [Rind’s provider][rind-rustls] once at startup.

```rust,ignore
rind_rustls::default_provider().install_default().unwrap();
```

### Adapters

Keep the imports in your code and change the dependency in `Cargo.toml`.
Choose the line for the library you use.

```toml
ring = { package = "rind-ring", version = "0.17" }
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }
```

Check [ring compatibility][rind-ring] or [aws-lc-rs compatibility][rind-aws-lc-rs]
before switching. [Migration guides][switch] cover other crates.

### With an agent

Paste this into your coding agent in the repository you want to migrate.

```text
Move this repository from ring or aws-lc-rs to rind, following
https://raw.githubusercontent.com/kixel-ai/rind/main/MIGRATE.md
```

The agent compares builds, benchmarks and tests on a local branch.
For a manual migration, see the [API mapping][migrating].

## Before you depend on it

Rind was built with AI coding agents. It has had no independent security
audit and has no FIPS 140-3 validation. Proof coverage varies by operation,
CPU and operating system.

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

## Versions

Rind requires Rust 1.90 or later. Before 1.0, minor releases can break the
API. Patch releases preserve it. Each adapter tracks the version of the
library it supports. See [stability][stability], [supported releases][supported-versions]
and [platforms][platforms].

## Contributing

[Build and test Rind][contributing] · [Browse the roadmap][quests] ·
[Architecture][architecture] · [Algorithm sources][algorithms] · [Launch post][launch-post]

## Built on great work

Rind began as a fork of Joe Birr-Pixton’s [Graviola]. Its Rust-only build
and API design shaped Rind. [aws-lc-rs] is our reference for behavior and
performance. We build on the work of [s2n-bignum], [pyca/verified-garbage],
[HACL\*], [libcrux], [fiat-crypto] and [many other contributors][sources].

## License

Rind’s own code is available under Apache-2.0 OR ISC OR MIT-0. Third-party
code retains its original licenses, listed in [LICENSE].

[lean]: https://lean-lang.org/
[x25519]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
[theorem]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/X25519.lean
[coverage]: https://rind.kixel.me/verified
[times]: https://rind.kixel.me/benchmarks
[method]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#methodology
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
[pyca/verified-garbage]: https://github.com/pyca/verified-garbage
[HACL\*]: https://github.com/hacl-star/hacl-star
[libcrux]: https://github.com/cryspen/libcrux
[fiat-crypto]: https://github.com/mit-plv/fiat-crypto
[docs]: https://docs.rs/rind/
[LICENSE]: https://github.com/kixel-ai/rind/blob/main/LICENSE
[rind-rustls]: https://github.com/kixel-ai/rind/tree/main/rind-rustls
[rind-ring]: https://github.com/kixel-ai/rind/tree/main/rind-ring
[rind-aws-lc-rs]: https://github.com/kixel-ai/rind/tree/main/rind-aws-lc-rs
[quests]: https://github.com/kixel-ai/rind/blob/main/quest/README.md
[launch-post]: https://moq.dev/blog/rind/
[contributing]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md
[supported-versions]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md#supported-versions
[security]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md
[migrating]: https://github.com/kixel-ai/rind/blob/main/MIGRATING.md
[gaps]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#known-gaps
[build-cost]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost
[testing]: https://github.com/kixel-ai/rind/blob/main/TESTING.md#primitives
[proofs]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md
[algorithms]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md
[sources]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md#sources
[platforms]: https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md
[architecture]: https://github.com/kixel-ai/rind/blob/main/ARCHITECTURE.md
[audit]: https://github.com/kixel-ai/rind/blob/main/AUDIT.md
[stability]: https://github.com/kixel-ai/rind/blob/main/STABILITY.md
