# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [12.1.0](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v12.0.1...rind-jsonwebtoken-v12.1.0) - 2027-01-01

### Added

- [**breaking**] add additive alloc and wasm_js features ([#3256](https://github.com/kixel-ai/rind/pull/3256))
- [**breaking**] move Valgrind client requests behind a test cfg ([#3143](https://github.com/kixel-ai/rind/pull/3143))
- [**breaking**] name RSA public key DER loaders from_pkcs1 ([#1976](https://github.com/kixel-ai/rind/pull/1976))
- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))

### Fixed

- *(adapters)* keep uncompilable tests out of published crates ([#3243](https://github.com/kixel-ai/rind/pull/3243))
- *(release)* regenerate rind 0.6.0 and all eight adapter releases ([#3113](https://github.com/kixel-ai/rind/pull/3113))
- black_box zeroing leak canaries and drop stale ML-DSA ct-vartime entries ([#3016](https://github.com/kixel-ai/rind/pull/3016))

### Other

- Check every module for turned-off panic lints ([#3281](https://github.com/kixel-ai/rind/pull/3281))
- Audit and fix adapter parity candidates, PEM upfront allocation bounds, and README notes ([#3287](https://github.com/kixel-ai/rind/pull/3287))
- Fix rind-str0m wasm32 clock panic and unblock adapter wasm32 tests ([#3051](https://github.com/kixel-ai/rind/pull/3051))
- *(armv7)* route 32-bit ARM to the portable backend ([#3126](https://github.com/kixel-ai/rind/pull/3126))
- Expose rsa::PublicKey component accessors and retire duplicate adapter DER parsers ([#3163](https://github.com/kixel-ai/rind/pull/3163))
- *(tests)* share test helpers through rind-test-support ([#3073](https://github.com/kixel-ai/rind/pull/3073))
- Accept RSA SPKI in rind-jsonwebtoken JWK export and align decode error classification ([#3046](https://github.com/kixel-ai/rind/pull/3046))
- wipe copied KeyPair public keys on drop and sync CT/platform docs ([#3002](https://github.com/kixel-ai/rind/pull/3002))
- lint `#[allow]`, so an exception that stops firing is an error ([#2999](https://github.com/kixel-ai/rind/pull/2999))
- give rind its own crate page and show which feature each item needs ([#2935](https://github.com/kixel-ai/rind/pull/2935))
- Derive the published crate lists from manifest metadata ([#1852](https://github.com/kixel-ai/rind/pull/1852))
- consolidate non-proof documentation into docs/ and preserve published brand and prompt URLs ([#1902](https://github.com/kixel-ai/rind/pull/1902))
- lead with Lean proofs and benchmarks on rind.kixel.me and in the README ([#1835](https://github.com/kixel-ai/rind/pull/1835))
- release ([#1555](https://github.com/kixel-ai/rind/pull/1555))
- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))

## [12.0.1](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v12.0.0...rind-jsonwebtoken-v12.0.1) - 2026-12-04

### Other

- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))

## [12.0.0](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v11.0.3...rind-jsonwebtoken-v12.0.0) - 2026-11-28

Requires rind 0.4 and jsonwebtoken 12. `DEFAULT_PROVIDER` replaces `default_provider()` and `MissingFeature`, matching jsonwebtoken's `crypto::aws_lc::DEFAULT_PROVIDER`. The other entries marked breaking change rind's API or another crate's, which this crate does not expose.

### Added

- rind's `ml-dsa` and `slh-dsa` features, on by default, so building rind with `default-features = false` leaves ML-DSA and SLH-DSA out, as the adapters do (rind-aws-lc-rs and rind-openssl turn ML-DSA back on); a build for one CPU links one tier, and CI holds rind's size in a binary ([#1008](https://github.com/kixel-ai/rind/pull/1008))
- *(jsonwebtoken)* [**breaking**] rind-jsonwebtoken 12 is a provider for jsonwebtoken 12 ([#948](https://github.com/kixel-ai/rind/pull/948))
- *(site)* the README and crates link rind.kixel.ai, and a pasted link shows a social card ([#844](https://github.com/kixel-ai/rind/pull/844))
- *(site)* a page per library at `/from/<library>`, with a picker on the landing page ([#826](https://github.com/kixel-ai/rind/pull/826))
- rind's adapters build for wasm32, and rind-rustls's and rind-ring's tests run on wasip2 ([#762](https://github.com/kixel-ai/rind/pull/762))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))

### Fixed

- *(adapters)* [**breaking**] rind-dimpl, rind-str0m, rind-jsonwebtoken, and rind-object-store match their upstream providers ([#519](https://github.com/kixel-ai/rind/pull/519))

### Other

- rind-ring sizes RSA keys by their primes, as ring does ([#1032](https://github.com/kixel-ai/rind/pull/1032))
- diff each adapter's API against its upstream's ([#698](https://github.com/kixel-ai/rind/pull/698))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))

## [11.0.3](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v11.0.2...rind-jsonwebtoken-v11.0.3) - 2026-11-08

### Other

- updated the following local packages: rind

## [11.0.2](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v11.0.1...rind-jsonwebtoken-v11.0.2) - 2026-11-08

### Other

- updated the following local packages: rind

## [11.0.1](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v11.0.0...rind-jsonwebtoken-v11.0.1) - 2026-11-07

### Other

- updated the following local packages: rind

## [11.0.0](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.2.0...rind-jsonwebtoken-v11.0.0) - 2026-11-07

### Added

- *(adapters)* [**breaking**] rind-jsonwebtoken and rind-instant-acme check the CPU in default_provider() ([#445](https://github.com/kixel-ai/rind/pull/445))
- [**breaking**] each adapter's version matches the upstream it adapts ([#440](https://github.com/kixel-ai/rind/pull/440))

### Other

- *(release)* ship rind as 0.2.1, not 0.3.0 ([#457](https://github.com/kixel-ai/rind/pull/457))

## [0.2.0](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.13...rind-jsonwebtoken-v0.2.0) - 2026-11-06

### Added

- [**breaking**] audit rind's public API, and apply its decisions, before 0.2.0 ([#383](https://github.com/kixel-ai/rind/pull/383))

## [0.1.13](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.12...rind-jsonwebtoken-v0.1.13) - 2026-11-05

### Other

- add rind logos and credit upstream projects ([#313](https://github.com/kixel-ai/rind/pull/313))

## [0.1.12](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.11...rind-jsonwebtoken-v0.1.12) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.11](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.10...rind-jsonwebtoken-v0.1.11) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.10](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.9...rind-jsonwebtoken-v0.1.10) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.9](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.8...rind-jsonwebtoken-v0.1.9) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.8](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.7...rind-jsonwebtoken-v0.1.8) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.7](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.6...rind-jsonwebtoken-v0.1.7) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.6](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.5...rind-jsonwebtoken-v0.1.6) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.5](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.4...rind-jsonwebtoken-v0.1.5) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.4](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.3...rind-jsonwebtoken-v0.1.4) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.3](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.2...rind-jsonwebtoken-v0.1.3) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.2](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.1...rind-jsonwebtoken-v0.1.2) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.1](https://github.com/kixel-ai/rind/compare/rind-jsonwebtoken-v0.1.0...rind-jsonwebtoken-v0.1.1) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.0](https://github.com/kixel-ai/rind/releases/tag/rind-jsonwebtoken-v0.1.0) - 2026-10-31

### Added

- [**breaking**] adapters mirror their upstreams and refuse unsupported CPUs at setup ([#143](https://github.com/kixel-ai/rind/pull/143))
- [**breaking**] errors by role, and RSA components take only an RSA algorithm ([#142](https://github.com/kixel-ai/rind/pull/142))
- *(signature)* [**breaking**] one PublicKey, sign and verify constants, owned encodings, RSA key checks ([#140](https://github.com/kixel-ai/rind/pull/140))
- [**breaking**] aead::Key, typed tags, legacy submodules, infallible HKDF expand ([#139](https://github.com/kixel-ai/rind/pull/139))
- *(signature)* legacy RSA verification and keys from components ([#130](https://github.com/kixel-ai/rind/pull/130))
- [**breaking**] signature key pairs bound to algorithm constants ([#89](https://github.com/kixel-ai/rind/pull/89))
- *(hmac)* [**breaking**] reusable HMAC keys bound to an algorithm constant ([#83](https://github.com/kixel-ai/rind/pull/83))
- [**breaking**] agreement and kem modules with algorithm constants ([#79](https://github.com/kixel-ai/rind/pull/79))
- [**breaking**] digest constants replace the Hash trait ([#77](https://github.com/kixel-ai/rind/pull/77))
- P-384 on armv7 over fiat-crypto's arithmetic ([#23](https://github.com/kixel-ai/rind/pull/23))
- build armv7 on a libcrux backend ([#8](https://github.com/kixel-ai/rind/pull/8))
- *(jsonwebtoken)* add rind-jsonwebtoken ([#9](https://github.com/kixel-ai/rind/pull/9))

### Other

- attribute every algorithm's source and license ([#88](https://github.com/kixel-ai/rind/pull/88))
- follow the move to kixel-ai/rind ([#50](https://github.com/kixel-ai/rind/pull/50))
- one workspace rust-version ([#33](https://github.com/kixel-ai/rind/pull/33))
- ctgrind the adapter crates' secret paths ([#19](https://github.com/kixel-ai/rind/pull/19))
