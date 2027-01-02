# Architecture

rind's API is its own, shaped so that misuse fails to compile rather than at
run time. [docs/migrating/guide.md][migrating] maps each ring and aws-lc-rs item to it.

- Some operations take a `&'static` reference to an algorithm, such as
  `&hmac::HMAC_SHA256`. In `digest`, `aead`, `kem` and `ml_dsa` the
  algorithm or parameter set is a type, as in
  `digest::Context<Sha256>`, `aead::Key<Aes128Gcm>` or
  `kem::DecapsulationKey<MlKem768>`, so a key holds and links only its own
  algorithm, takes key bytes of exactly its length, and a ciphertext or key of
  one set fails to compile against another's.
- Each signature algorithm is a module of its own, `ecdsa`, `ed25519`,
  `ml_dsa`, and `rsa`, with a `KeyPair`, a `PublicKey`, and a
  `Signature`, so a key of one algorithm cannot reach another's call.
  A caller that picks the
  algorithm at run time, such as a TLS stack, holds an enum of the modules'
  public keys. One private key of unknown type, read from a key file, loads
  as `rind::KeyPair`, an enum of the modules' key pairs, whose
  `from_pkcs8` reads the algorithm identifier and links every enabled
  signing module. Disabling the default `ml-dsa` feature leaves out
  ML-DSA and its `KeyPair` variants.
- Runtime dispatch can keep code for algorithms the caller never selects.
  The `agreement` algorithms and `hpke` KEMs are `pub const`, so the compiler
  can specialize key construction. The HPKE KDFs and AEADs are `pub static`.
  Agreement and HPKE setup still match on the stored key. In
  [AArch64 Linux release builds](https://github.com/kixel-ai/rind/pull/3102)
  with and without ThinLTO, X25519 exchanges through `rind-ring`,
  `rind-rustls` and `rind-dimpl` linked P-256, P-384 and P-521 too.
  Sealing and opening with X25519 through `hpke` or the rustls ECH suite
  also linked all three ML-KEM parameter sets and X-Wing.
  RSA matches on paddings and hashes. A call to sign or verify with a constant
  algorithm links only that one's code, and one whose algorithm is a variable
  links them all. rind-ring's algorithms are variables, so a program that
  verifies with one of its RSA algorithms links about 47 KB more on x86_64
  than that one needs. One that seals with a single rind-ring AEAD, or masks
  QUIC headers with one, can likewise link AES-GCM and ChaCha20-Poly1305 both,
  where `rind::aead::Key<A>` links only `A`'s cipher. An RSA-OAEP key holds
  its algorithm, so it always links OAEP with all four hashes, about 40 KB
  more on x86_64 for a program that decrypts with one.
- Algorithms only old protocols should use sit in `legacy` submodules, such
  as `digest::legacy::Sha1`.
- Key pairs name the DER format they load or encode (`from_pkcs8`,
  `from_sec1`, `to_pkcs8`), and every private key lends its public half
  from `public_key()`, which encodes itself (`to_spki`).
- Encodings, signatures, and shared secrets are owned values rather than
  caller buffers: `encoding::Pkcs8` and `encoding::Spki`, whose longest are
  kilobytes, allocated to their length, and the rest of fixed capacity. Keys
  wipe their secrets on drop, and
  their `Debug` shows only their algorithm.
- No call takes a random source: rind draws from the system's by default when
  it needs one, and `rand::fill` gives callers the same. Every draw goes through
  `mid::rng`, which calls getrandom, so an application supplies its own
  source through getrandom's backends, as the README's
  [Supplying randomness](../README.md#supplying-randomness) shows.
- Fallible calls return `rind::Error`, whose variant says which kind of call
  failed, such as `KeyRejected` or `BadSignature`.

The modules:

- `aead`: AES-GCM and ChaCha20-Poly1305 keys with caller nonces, a counter
  of those nonces, a sealer
  that takes one message's plaintext in pieces, AES-GCM
  keys with IVs of any length and truncated tags, as WebCrypto takes, an
  XChaCha20-Poly1305 key that picks random nonces, and QUIC header-protection
  keys.
- `cipher`: typed bare AES, AES-CTR, AES-CBC, and ChaCha20, for DTLS record
  number protection and SRTP. AES key sizes and CTR widths are fixed in the
  key type. `AesCtrStream` and `ChaCha20Stream` resume a partial block across
  adjacent chunks.
- `key_wrap`: AES key wrap (RFC 3394), for WebCrypto's AES-KW and JWE's
  `A128KW` and `A256KW`, and with padding (RFC 5649), for keys of any length.
  The AES size and wrapping mode are fixed in `AesKek<A, M>`.
- `agreement`: X25519 and ECDH on P-256, P-384, and P-521. All load
  and export scalars and PKCS#8, and parse raw keys or `SubjectPublicKeyInfo`.
  The NIST curves also load SEC1 and decompress peer points.
- `kem`: ML-KEM-512, ML-KEM-768, ML-KEM-1024, and X-Wing.
- `hpke`: RFC 9180's base mode and secret export, over DHKEM with X25519,
  P-256, P-384, and P-521, draft-ietf-hpke-pq's ML-KEM-512, ML-KEM-768,
  ML-KEM-1024, and MLKEM768-X25519 (X-Wing), HKDF, and the AEADs: a
  recipient's keys, and sender, recipient, and export-only contexts.
- `rsa`: RSA PKCS#1 v1.5 and PSS signatures, with SHA-1 and 1024-bit keys
  under `verify::legacy` for old signatures, and RSA-OAEP encryption and
  decryption, with SHA-1 under `legacy`. Both `PublicKey` and `EncryptingKey`
  load PKCS#1 DER with `from_pkcs1`, a `SubjectPublicKeyInfo` with `from_spki`,
  or a modulus and exponent with `from_components`. `PublicKey::verify`
  refuses a modulus below the verification algorithm's floor.
- `ecdsa`: ECDSA on P-256, P-384, and P-521, with a signature DER-encoded
  or fixed-width. The scheme type on a key selects its curve, encoding and
  hash (SHA-256, SHA-384 or SHA-512). A precomputed digest must match
  that hash at compile time. Key pairs load from
  and export as PKCS#8, SEC1, and a scalar.
- `ed25519`: Ed25519 key pairs, from a seed or PKCS#8, and public keys,
  which refuse a point of small order.
- `ml_dsa`: ML-DSA-44, ML-DSA-65, and ML-DSA-87 (pure, under a
  context string), whose parameter set is a type, so a key of one set fails to
  compile where another's is expected and a signature is a fixed-size
  array. A key's `Signer` or `Verifier` borrows it and takes a message in
  pieces, so one of any length signs and verifies in constant memory.
- `digest`: MD5 and SHA-1 (legacy only), SHA-256, SHA-384, SHA-512,
  SHA-512/256, SHA3-256, SHA3-384, and SHA3-512.
- `hmac`: HMAC over SHA-1 and SHA-2, keyed once and reused.
- `hkdf`: HKDF over those HMACs. `Prk::expand` gives an `aead`, QUIC header-protection, `hmac`, or `hkdf` key, and `Prk::fill` bytes.
- `pbkdf2`: PBKDF2 over those HMACs, deriving or verifying a key from a password.
- `encoding`: the PKCS#8, SEC1, and `SubjectPublicKeyInfo` encodings key
  types export.
- `constant_time`: comparing secrets such as MACs without a timing leak.
- `rand`: random bytes from the system.
- `cpu`: whether AES runs in hardware, and `Dit`, which holds
  data-independent timing on across a batch of calls.

The public modules wrap three private layers:

- `low`: primitives and the platform-specific code, with the same interface on
  every platform. `low::generic` holds pure Rust for what one has no assembly
  for. Only this layer may use `unsafe`, besides `zeroable!`'s claims.
- `mid`: constructions, protocols and encodings.
- `high`: high level encodings and operations.

`low` and `mid` allocate as little as they can.

`admin/structure` checks the layering, and its comments give the rules and
their exceptions.

rind is `no_std`, and its `alloc` feature, on by default, gates what needs a
global allocator: RSA, ML-DSA, the KEMs, HPKE, `rind::KeyPair`, and owned
PKCS#8 and SPKI encodings. It uses `std` only where build.rs's `rind_std`
says the target has an OS, and only for what needs one: aarch64's run-time CPU
detection, the `RIND_CPU_DISABLE_*` switches (read by debug builds and by
release ones with `--cfg rind_cpu_disable`), the debug builds' `Entry` check,
and the `Dit` guard's per-thread count on aarch64.

`rind/build.rs` picks one backend per target and sets `rind_backend` to it:
`x86_64` or `aarch64` on little-endian targets of those architectures
(`aarch64` only with NEON), and `portable` everywhere else, 32-bit `arm`
included, or wherever `--cfg rind_portable` forces it.
`low::portable` is pure Rust and needs no CPU features.

[migrating]: migrating/guide.md
