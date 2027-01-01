# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.17.6](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.5...rind-ring-v0.17.6) - 2027-01-01

### Added

- [**breaking**] add additive alloc and wasm_js features ([#3256](https://github.com/kixel-ai/rind/pull/3256))
- *(rind)* [**breaking**] make seed constructors infallible and remove public kem::Message ([#3153](https://github.com/kixel-ai/rind/pull/3153))
- *(aead)* [**breaking**] monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey ([#2970](https://github.com/kixel-ai/rind/pull/2970))
- [**breaking**] move Valgrind client requests behind a test cfg ([#3143](https://github.com/kixel-ai/rind/pull/3143))
- [**breaking**] consume digest and HMAC contexts on finalization ([#2041](https://github.com/kixel-ai/rind/pull/2041))
- [**breaking**] name RSA public key DER loaders from_pkcs1 ([#1976](https://github.com/kixel-ai/rind/pull/1976))
- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))

### Fixed

- *(release)* regenerate rind 0.6.0 and all eight adapter releases ([#3113](https://github.com/kixel-ai/rind/pull/3113))
- complete adapter key zeroing ([#3043](https://github.com/kixel-ai/rind/pull/3043))
- *(adapters)* wipe a raw ML-DSA key copy and name refused keys as aws-lc-rs does ([#2926](https://github.com/kixel-ai/rind/pull/2926))

### Other

- Check every module for turned-off panic lints ([#3281](https://github.com/kixel-ai/rind/pull/3281))
- Audit and fix adapter parity candidates, PEM upfront allocation bounds, and README notes ([#3287](https://github.com/kixel-ai/rind/pull/3287))
- Replace the vendored adapter suites with differential parity tests ([#3234](https://github.com/kixel-ai/rind/pull/3234))
- Enable Clippy panic lints in rind-ring and enforce primitive test-oracle coverage ([#3204](https://github.com/kixel-ai/rind/pull/3204))
- Expose rsa::PublicKey component accessors and retire duplicate adapter DER parsers ([#3163](https://github.com/kixel-ai/rind/pull/3163))
- cut redundant primitive tests and Debug wording checks ([#3077](https://github.com/kixel-ai/rind/pull/3077))
- *(tests)* share test helpers through rind-test-support ([#3073](https://github.com/kixel-ai/rind/pull/3073))
- wipe copied KeyPair public keys on drop and sync CT/platform docs ([#3002](https://github.com/kixel-ai/rind/pull/3002))
- give rind its own crate page and show which feature each item needs ([#2935](https://github.com/kixel-ai/rind/pull/2935))
- *(deps)* trim duplicate and unused test, bench and fuzz dependencies ([#2930](https://github.com/kixel-ai/rind/pull/2930))
- *(adapters)* drop once_cell from rind-aws-lc-rs and a duplicate dev-dependency from rind-ring ([#2934](https://github.com/kixel-ai/rind/pull/2934))
- Derive the published crate lists from manifest metadata ([#1852](https://github.com/kixel-ai/rind/pull/1852))
- compress committed JSON/RSP/TXT test vectors with zstd ([#2082](https://github.com/kixel-ai/rind/pull/2082))
- consolidate non-proof documentation into docs/ and preserve published brand and prompt URLs ([#1902](https://github.com/kixel-ai/rind/pull/1902))
- The nightly coverage gate passes, and stops failing on drift alone ([#1779](https://github.com/kixel-ai/rind/pull/1779))
- lead with Lean proofs and benchmarks on rind.kixel.me and in the README ([#1835](https://github.com/kixel-ai/rind/pull/1835))
- release ([#1555](https://github.com/kixel-ai/rind/pull/1555))
- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))

## [0.17.5](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.4...rind-ring-v0.17.5) - 2026-12-04

### Added

- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))

### Other

- Mutation testing is gone ([#1208](https://github.com/kixel-ai/rind/pull/1208))

## [0.17.4](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.3...rind-ring-v0.17.4) - 2026-11-28

Requires rind 0.4. This release matches ring 0.17's API and features, but for what its README lists under "What rind cannot back": the `cpu` module (`cpu::check` and `cpu::MissingFeature`), which ring keeps private, is gone, so drop any `cpu::check()` call. A change that restores upstream's API is a bug fix, released as a patch (CONTRIBUTING.md's Releases section). The other entries marked breaking change rind's API or another crate's, which this crate does not expose.

### Added

- generated unsafe table, benchmark methodology and exact versions, docs.rs metadata, favicon, and security links ([#1038](https://github.com/kixel-ai/rind/pull/1038))
- rind's `ml-dsa` and `slh-dsa` features, on by default, so building rind with `default-features = false` leaves ML-DSA and SLH-DSA out, as the adapters do (rind-aws-lc-rs and rind-openssl turn ML-DSA back on); a build for one CPU links one tier, and CI holds rind's size in a binary ([#1008](https://github.com/kixel-ai/rind/pull/1008))
- *(site)* the README and crates link rind.kixel.ai, and a pasted link shows a social card ([#844](https://github.com/kixel-ai/rind/pull/844))
- *(site)* a page per library at `/from/<library>`, with a picker on the landing page ([#826](https://github.com/kixel-ai/rind/pull/826))
- [**breaking**] always wipe keys, removing the `wipe` feature ([#609](https://github.com/kixel-ai/rind/pull/609))
- rind's adapters build for wasm32, and rind-rustls's and rind-ring's tests run on wasip2 ([#762](https://github.com/kixel-ai/rind/pull/762))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(hkdf)* [**breaking**] Prk::new loads a pseudorandom key, Prk::fill writes a slice ([#758](https://github.com/kixel-ai/rind/pull/758))
- rind loads a PKCS#8 v2 key without its public key, as aws-lc-rs does ([#750](https://github.com/kixel-ai/rind/pull/750))
- *(agreement)* [**breaking**] keys keep their public key and algorithm ([#529](https://github.com/kixel-ai/rind/pull/529))

### Fixed

- *(ring)* rind-ring builds without std, as ring 0.17 does ([#960](https://github.com/kixel-ai/rind/pull/960))
- *(adapters)* match each adapter's API to its upstream's, and drop the drift list ([#783](https://github.com/kixel-ai/rind/pull/783))
- *(rind-ring)* [**breaking**] offer exactly ring 0.17's API and features ([#516](https://github.com/kixel-ai/rind/pull/516))

### Other

- rind-ring sizes RSA keys by their primes, as ring does ([#1032](https://github.com/kixel-ai/rind/pull/1032))
- gate nightly coverage across every tier, lint feature powersets, and run wasm32-unknown-unknown tests ([#965](https://github.com/kixel-ai/rind/pull/965))
- Close existing adapter parity gaps across rind-rcgen, rind_cryptography, rind-ring, and rind-aws-lc-rs ([#961](https://github.com/kixel-ai/rind/pull/961))
- *(release)* prepare rind 0.4: hold rind-openmls, README asks for 0.4, adapters at their next patch ([#992](https://github.com/kixel-ai/rind/pull/992))
- *(adapters)* catch the mutants the adapter campaign excluded ([#792](https://github.com/kixel-ai/rind/pull/792))
- every published function the coverage report listed runs under a test, or says why not ([#862](https://github.com/kixel-ai/rind/pull/862))
- [**breaking**] digest contexts build their state in place, and hmac::Context::sign takes &mut self ([#864](https://github.com/kixel-ai/rind/pull/864))
- vendor the Wycheproof, CAVP, and CCTV vectors the tests read ([#714](https://github.com/kixel-ai/rind/pull/714))
- diff each adapter's API against its upstream's ([#698](https://github.com/kixel-ai/rind/pull/698))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))

## [0.17.3](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.2...rind-ring-v0.17.3) - 2026-11-08

### Other

- updated the following local packages: rind

## [0.17.2](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.1...rind-ring-v0.17.2) - 2026-11-08

### Other

- updated the following local packages: rind

## [0.17.1](https://github.com/kixel-ai/rind/compare/rind-ring-v0.17.0...rind-ring-v0.17.1) - 2026-11-07

### Added

- wiping keys on drop is opt-in, under a `wipe` feature ([#461](https://github.com/kixel-ai/rind/pull/461))

### Fixed

- *(rind-ring)* package the current workspace license ([#495](https://github.com/kixel-ai/rind/pull/495))

## [0.17.0](https://github.com/kixel-ai/rind/compare/rind-ring-v0.2.0...rind-ring-v0.17.0) - 2026-11-07

### Added

- *(rind-ring)* patch ring from kixel-ai/rind-patch, without rind's test vectors ([#456](https://github.com/kixel-ai/rind/pull/456))
- a ring patch shim replaces ring across a binary's tree ([#444](https://github.com/kixel-ai/rind/pull/444))
- [**breaking**] each adapter's version matches the upstream it adapts ([#440](https://github.com/kixel-ai/rind/pull/440))

### Other

- *(release)* ship rind as 0.2.1, not 0.3.0 ([#457](https://github.com/kixel-ai/rind/pull/457))
- test iOS in the simulator and Android under cross ([#432](https://github.com/kixel-ai/rind/pull/432))

## [0.2.0](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.12...rind-ring-v0.2.0) - 2026-11-06

### Added

- *(rsa)* load RSA keys named id-RSAES-OAEP or id-ea-rsa, as aws-lc-rs does ([#413](https://github.com/kixel-ai/rind/pull/413))
- [**breaking**] audit rind's public API, and apply its decisions, before 0.2.0 ([#383](https://github.com/kixel-ai/rind/pull/383))
- *(rind-ring)* re-export rind's CPU check as cpu ([#377](https://github.com/kixel-ai/rind/pull/377))

### Fixed

- *(adapters)* [**breaking**] return each adapter's own MissingFeature, not rind's ([#420](https://github.com/kixel-ai/rind/pull/420))

### Other

- *(readme)* show how to use rind and link the details ([#410](https://github.com/kixel-ai/rind/pull/410))
- stop wiping anything but keys, keyed state, and private-key heap scratch ([#394](https://github.com/kixel-ai/rind/pull/394))
- *(sha256)* [**breaking**] finish SHA-NI hashes in registers, and digest contexts by reference ([#352](https://github.com/kixel-ai/rind/pull/352))

## [0.1.12](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.11...rind-ring-v0.1.12) - 2026-11-05

### Fixed

- *(ed25519)* [**breaking**] refuse public keys of small order ([#298](https://github.com/kixel-ai/rind/pull/298))

### Other

- *(release)* ship rind 0.1.13 and rind-ring 0.1.12 as patch releases ([#355](https://github.com/kixel-ai/rind/pull/355))
- add rind logos and credit upstream projects ([#313](https://github.com/kixel-ai/rind/pull/313))

## [0.1.11](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.10...rind-ring-v0.1.11) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.10](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.9...rind-ring-v0.1.10) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.9](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.8...rind-ring-v0.1.9) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.8](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.7...rind-ring-v0.1.8) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.7](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.6...rind-ring-v0.1.7) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.6](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.5...rind-ring-v0.1.6) - 2026-11-02

### Fixed

- clear the nightly quality lints and verify nightly passes on main ([#212](https://github.com/kixel-ai/rind/pull/212))

## [0.1.5](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.4...rind-ring-v0.1.5) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.4](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.3...rind-ring-v0.1.4) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.3](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.2...rind-ring-v0.1.3) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.2](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.1...rind-ring-v0.1.2) - 2026-11-01

### Fixed

- fuzz the key loaders, take compressed key pair points, refuse ECDSA and RSA PKCS#8 v2 ([#166](https://github.com/kixel-ai/rind/pull/166))

## [0.1.1](https://github.com/kixel-ai/rind/compare/rind-ring-v0.1.0...rind-ring-v0.1.1) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.0](https://github.com/kixel-ai/rind/releases/tag/rind-ring-v0.1.0) - 2026-11-01

### Added

- accept 33-bit RSA public exponents ([#161](https://github.com/kixel-ai/rind/pull/161))
- load PKCS#8 keys carrying attributes ([#160](https://github.com/kixel-ai/rind/pull/160))
- *(ring)* add rind-ring, ring 0.17's API on rind ([#151](https://github.com/kixel-ai/rind/pull/151))

### Fixed

- *(ring)* [**breaking**] pbkdf2::derive returns () and panics as ring's does ([#154](https://github.com/kixel-ai/rind/pull/154))
