# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [1.1.0](https://github.com/kixel-ai/rind/compare/rind-aws-lc-rs-v1.0.4...rind-aws-lc-rs-v1.1.0) - 2027-01-01

### Added

- [**breaking**] add additive alloc and wasm_js features ([#3256](https://github.com/kixel-ai/rind/pull/3256))
- *(rind)* [**breaking**] make seed constructors infallible and remove public kem::Message ([#3153](https://github.com/kixel-ai/rind/pull/3153))
- [**breaking**] type RSA-OAEP labels and warn on discarded cryptographic outputs ([#3161](https://github.com/kixel-ai/rind/pull/3161))
- [**breaking**] monomorphic typed cipher and AES key-wrap APIs with move-only stream nonces ([#3164](https://github.com/kixel-ai/rind/pull/3164))
- *(aead)* [**breaking**] monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey ([#2970](https://github.com/kixel-ai/rind/pull/2970))
- *(rind)* [**breaking**] Type ML-DSA context strings ([#3165](https://github.com/kixel-ai/rind/pull/3165))
- [**breaking**] move Valgrind client requests behind a test cfg ([#3143](https://github.com/kixel-ai/rind/pull/3143))
- *(rind-aws-lc-rs)* match aws-lc-rs 1.20.0's API ([#2933](https://github.com/kixel-ai/rind/pull/2933))
- [**breaking**] consume digest and HMAC contexts on finalization ([#2041](https://github.com/kixel-ai/rind/pull/2041))
- [**breaking**] name RSA public key DER loaders from_pkcs1 ([#1976](https://github.com/kixel-ai/rind/pull/1976))
- [**breaking**] pin ECDSA digest hashes to the key’s algorithm ([#1972](https://github.com/kixel-ai/rind/pull/1972))
- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))

### Fixed

- *(release)* regenerate rind 0.6.0 and all eight adapter releases ([#3113](https://github.com/kixel-ai/rind/pull/3113))
- *(rind-aws-lc-rs)* clear AEAD outputs on failure after buffer checks ([#3048](https://github.com/kixel-ai/rind/pull/3048))
- complete adapter key zeroing ([#3043](https://github.com/kixel-ai/rind/pull/3043))
- *(adapters)* wipe a raw ML-DSA key copy and name refused keys as aws-lc-rs does ([#2926](https://github.com/kixel-ai/rind/pull/2926))
- *(aws-lc-rs)* clear over-long TLS records and verify with PSS-only RSA keys ([#2911](https://github.com/kixel-ai/rind/pull/2911))
- *(adapters)* wipe owned private-key encodings in rustls, dimpl, object_store, and rcgen adapters ([#1793](https://github.com/kixel-ai/rind/pull/1793))

### Other

- Check every module for turned-off panic lints ([#3281](https://github.com/kixel-ai/rind/pull/3281))
- Audit and fix adapter parity candidates, PEM upfront allocation bounds, and README notes ([#3287](https://github.com/kixel-ai/rind/pull/3287))
- Fix rind-str0m wasm32 clock panic and unblock adapter wasm32 tests ([#3051](https://github.com/kixel-ai/rind/pull/3051))
- Replace the vendored adapter suites with differential parity tests ([#3234](https://github.com/kixel-ai/rind/pull/3234))
- Add EncryptingKey components, parse OAEP keys once, and slim X-Wing keys ([#3197](https://github.com/kixel-ai/rind/pull/3197))
- Expose rsa::PublicKey component accessors and retire duplicate adapter DER parsers ([#3163](https://github.com/kixel-ai/rind/pull/3163))
- *(aws-lc-rs)* cover TLS append failure ordering ([#3072](https://github.com/kixel-ai/rind/pull/3072))
- cut redundant primitive tests and Debug wording checks ([#3077](https://github.com/kixel-ai/rind/pull/3077))
- *(tests)* share test helpers through rind-test-support ([#3073](https://github.com/kixel-ai/rind/pull/3073))
- Fix rind-aws-lc-rs KeyRejected PartialEq comparing internal rind reason ([#3049](https://github.com/kixel-ai/rind/pull/3049))
- *(migrating)* update aws-lc-rs fips patch behavior ([#3035](https://github.com/kixel-ai/rind/pull/3035))
- wipe copied KeyPair public keys on drop and sync CT/platform docs ([#3002](https://github.com/kixel-ai/rind/pull/3002))
- lint `#[allow]`, so an exception that stops firing is an error ([#2999](https://github.com/kixel-ai/rind/pull/2999))
- move the slow build and sanitizer legs to weekly ([#3001](https://github.com/kixel-ai/rind/pull/3001))
- give rind its own crate page and show which feature each item needs ([#2935](https://github.com/kixel-ai/rind/pull/2935))
- *(deps)* trim duplicate and unused test, bench and fuzz dependencies ([#2930](https://github.com/kixel-ai/rind/pull/2930))
- *(adapters)* drop once_cell from rind-aws-lc-rs and a duplicate dev-dependency from rind-ring ([#2934](https://github.com/kixel-ai/rind/pull/2934))
- slim the root agent prose and fix stale claims ([#2929](https://github.com/kixel-ai/rind/pull/2929))
- delete the coverage, Kani, spec-fuzz and scheduled timing workflows ([#2818](https://github.com/kixel-ai/rind/pull/2818))
- *(rind-aws-lc-rs)* generate RSA keys one at a time so the portable coverage run finishes ([#2703](https://github.com/kixel-ai/rind/pull/2703))
- Derive the published crate lists from manifest metadata ([#1852](https://github.com/kixel-ai/rind/pull/1852))
- Extract integration tests and differential oracles into rind-tests ([#2045](https://github.com/kixel-ai/rind/pull/2045))
- compress committed JSON/RSP/TXT test vectors with zstd ([#2082](https://github.com/kixel-ai/rind/pull/2082))
- consolidate non-proof documentation into docs/ and preserve published brand and prompt URLs ([#1902](https://github.com/kixel-ai/rind/pull/1902))
- The nightly coverage gate passes, and stops failing on drift alone ([#1779](https://github.com/kixel-ai/rind/pull/1779))
- lead with Lean proofs and benchmarks on rind.kixel.me and in the README ([#1835](https://github.com/kixel-ai/rind/pull/1835))
- release ([#1555](https://github.com/kixel-ai/rind/pull/1555))
- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
- state rind's goal, simplify the README, and correct stale claims ([#1585](https://github.com/kixel-ai/rind/pull/1585))
- The nightly coverage gate passes, and stops failing on drift alone ([#1168](https://github.com/kixel-ai/rind/pull/1168))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))

## [1.0.4](https://github.com/kixel-ai/rind/compare/rind-aws-lc-rs-v1.0.3...rind-aws-lc-rs-v1.0.4) - 2026-12-04

### Added

- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))
- *(rind-aws-lc-rs)* add the TLS 1.2 PRF ([#1404](https://github.com/kixel-ai/rind/pull/1404))
- exercise the aws-lc-rs patch across consumers ([#497](https://github.com/kixel-ai/rind/pull/497))

### Fixed

- *(rind-rustls,rind-aws-lc-rs)* [**breaking**] drop the adapters' fips feature ([#1477](https://github.com/kixel-ai/rind/pull/1477))
- *(rind-aws-lc-rs)* the fips scatter seal reserves fallibly, and the RSA test checks which keys the module refuses ([#1257](https://github.com/kixel-ai/rind/pull/1257))
- take upstream changes since the pins (2026-11-28 run) ([#1183](https://github.com/kixel-ai/rind/pull/1183))

### Other

- Re-review PRs merged under quest v0.27.0-v0.29.0 ([#1309](https://github.com/kixel-ai/rind/pull/1309))
- Every LICENSE a package ships equals the root's, and scan-license checks it ([#1287](https://github.com/kixel-ai/rind/pull/1287))
- rind's x86_64 AVX2 AES-GCM update kernels are structured copies proven constant-time ([#1275](https://github.com/kixel-ai/rind/pull/1275))
- *(ed25519)* Zen 3 verifies on curve25519-dalek's AVX2 backend ([#1248](https://github.com/kixel-ai/rind/pull/1248))
- FIPS builds of rind-rustls and rind-aws-lc-rs ([#873](https://github.com/kixel-ai/rind/pull/873))
- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
- Argon2id runs NEON on aarch64, and AVX-512F and SSSE3 on x86_64 ([#822](https://github.com/kixel-ai/rind/pull/822))

## [1.0.3](https://github.com/kixel-ai/rind/compare/rind-aws-lc-rs-v1.0.2...rind-aws-lc-rs-v1.0.3) - 2026-11-28

Requires rind 0.4. This release matches aws-lc-rs 1.x's API item for item, but for what its README lists under "What rind cannot back": the `cpu` module (`cpu::check` and `cpu::MissingFeature`) and the `wipe` feature, which aws-lc-rs lacks, are gone, so drop any `cpu::check()` call and `wipe` feature; keys always wipe. A change that restores upstream's API is a bug fix, released as a patch (CONTRIBUTING.md's Releases section). The other entries marked breaking change rind's API or another crate's, which this crate does not expose.

### Added

- *(ml_dsa)* [**breaking**] sign and verify under a FIPS 204 context string ([#1126](https://github.com/kixel-ai/rind/pull/1126))
- *(openssl)* ML-KEM and ML-DSA in rind-openssl for OpenSSL 3.5+ ([#1053](https://github.com/kixel-ai/rind/pull/1053))
- rind's `ml-dsa` and `slh-dsa` features, on by default, so building rind with `default-features = false` leaves ML-DSA and SLH-DSA out, as the adapters do (rind-aws-lc-rs and rind-openssl turn ML-DSA back on); a build for one CPU links one tier, and CI holds rind's size in a binary ([#1008](https://github.com/kixel-ai/rind/pull/1008))
- rind-rustls and rind-aws-lc-rs build without std ([#968](https://github.com/kixel-ai/rind/pull/968))
- *(site)* the README and crates link rind.kixel.ai, and a pasted link shows a social card ([#844](https://github.com/kixel-ai/rind/pull/844))
- *(site)* a page per library at `/from/<library>`, with a picker on the landing page ([#826](https://github.com/kixel-ai/rind/pull/826))
- [**breaking**] always wipe keys, removing the `wipe` feature ([#609](https://github.com/kixel-ai/rind/pull/609))
- rind's adapters build for wasm32, and rind-rustls's and rind-ring's tests run on wasip2 ([#762](https://github.com/kixel-ai/rind/pull/762))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(hkdf)* [**breaking**] Prk::new loads a pseudorandom key, Prk::fill writes a slice ([#758](https://github.com/kixel-ai/rind/pull/758))
- *(kem)* [**breaking**] rind's typed ML-KEM API adds ML-KEM-512 and ML-KEM-1024 ([#606](https://github.com/kixel-ai/rind/pull/606))
- *(argon2)* rind offers Argon2id ([#634](https://github.com/kixel-ai/rind/pull/634))
- *(rind-aws-lc-rs)* ML-DSA ([#748](https://github.com/kixel-ai/rind/pull/748))
- rind loads a PKCS#8 v2 key without its public key, as aws-lc-rs does ([#750](https://github.com/kixel-ai/rind/pull/750))
- *(fips)* [**breaking**] the rind-fips module, and HKDF's extract and expand and CBC's padded encrypt return Result ([#704](https://github.com/kixel-ai/rind/pull/704))
- *(agreement)* [**breaking**] keys keep their public key and algorithm ([#529](https://github.com/kixel-ai/rind/pull/529))
- *(cipher)* [**breaking**] AES-CBC encryption takes a typed CbcIv ([#530](https://github.com/kixel-ai/rind/pull/530))

### Fixed

- *(sha512)* run no VSHA512 instruction on x86_64 ([#821](https://github.com/kixel-ai/rind/pull/821))
- *(adapters)* match each adapter's API to its upstream's, and drop the drift list ([#783](https://github.com/kixel-ai/rind/pull/783))
- *(aws-lc-rs)* keep an RSA key outside an algorithm's range and fail at verify ([#751](https://github.com/kixel-ai/rind/pull/751))
- *(aws-lc-rs)* run aws-lc-rs's own tests, and zero a refused TLS seal's output ([#679](https://github.com/kixel-ai/rind/pull/679))
- repair nightly checks and ARM AES key wiping ([#513](https://github.com/kixel-ai/rind/pull/513))
- *(aws-lc-rs)* offer exactly aws-lc-rs 1.x's API ([#522](https://github.com/kixel-ai/rind/pull/522))

### Other

- rind-aws-lc-rs loads and saves ML-KEM decapsulation keys ([#1102](https://github.com/kixel-ai/rind/pull/1102))
- *(aarch64)* SLH-DSA runs SHA-256 four lanes at a time; ML-KEM compresses on mlkem-native's NEON ([#1036](https://github.com/kixel-ai/rind/pull/1036))
- gate nightly coverage across every tier, lint feature powersets, and run wasm32-unknown-unknown tests ([#965](https://github.com/kixel-ai/rind/pull/965))
- Close existing adapter parity gaps across rind-rcgen, rind_cryptography, rind-ring, and rind-aws-lc-rs ([#961](https://github.com/kixel-ai/rind/pull/961))
- *(release)* prepare rind 0.4: hold rind-openmls, README asks for 0.4, adapters at their next patch ([#992](https://github.com/kixel-ai/rind/pull/992))
- armv7 without the crypto extension runs aws-lc's NEON AES and GHASH ([#913](https://github.com/kixel-ai/rind/pull/913))
- every published function the coverage report listed runs under a test, or says why not ([#862](https://github.com/kixel-ai/rind/pull/862))
- [**breaking**] digest contexts build their state in place, and hmac::Context::sign takes &mut self ([#864](https://github.com/kixel-ai/rind/pull/864))
- *(ed25519)* x86_64 verification multiplies half-size scalars ([#768](https://github.com/kixel-ai/rind/pull/768))
- GitHub Releases per crate, docs.rs metadata, and a generated comparison in the README ([#786](https://github.com/kixel-ai/rind/pull/786))
- take upstream changes since the pins (2026-11-14 run) ([#787](https://github.com/kixel-ai/rind/pull/787))
- *(aws-lc-rs)* run aws-lc-rs's in-crate tests of its public API ([#745](https://github.com/kixel-ai/rind/pull/745))
- *(mldsa)* a key expands once ([#767](https://github.com/kixel-ai/rind/pull/767))
- vendor the Wycheproof, CAVP, and CCTV vectors the tests read ([#714](https://github.com/kixel-ai/rind/pull/714))
- diff each adapter's API against its upstream's ([#698](https://github.com/kixel-ai/rind/pull/698))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))
- ML-DSA-44, ML-DSA-65, and ML-DSA-87 ([#610](https://github.com/kixel-ai/rind/pull/610))
- fail on key-derived heap scratch freed unwiped ([#581](https://github.com/kixel-ai/rind/pull/581))

## [1.0.2](https://github.com/kixel-ai/rind/compare/rind-aws-lc-rs-v1.0.1...rind-aws-lc-rs-v1.0.2) - 2026-11-08

### Other

- updated the following local packages: rind

## [1.0.1](https://github.com/kixel-ai/rind/compare/rind-aws-lc-rs-v1.0.0...rind-aws-lc-rs-v1.0.1) - 2026-11-08

### Other

- updated the following local packages: rind

## [1.0.0](https://github.com/kixel-ai/rind/releases/tag/rind-aws-lc-rs-v1.0.0) - 2026-11-07

### Added

- *(aws-lc-rs)* rind-aws-lc-rs offers aws-lc-rs 1.x's API backed by rind ([#465](https://github.com/kixel-ai/rind/pull/465))
