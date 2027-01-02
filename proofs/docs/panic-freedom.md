# Panic freedom

`Rind/PanicFree.lean` defines `PanicFree m`, that `m` ends in no Aeneas
failure, `∀ e, m ≠ .fail e`: Aeneas translates every Rust panic, an
`unwrap`, an out-of-bounds index, an overflow, a division by zero, as one,
so `PanicFree` allows only a return (`Ok` or `Err`) or a divergence.
`PanicFree.of_spec` and `PanicFree.of_dspec` derive it from a total or
partial correctness theorem, so each entry point below takes it from the
entry point's own theorem, under that theorem's hypotheses: the
outside facts (`Runs`, `Held`, a CPU check's return), the hand models of
untranslated dispatch, the invariant its key type's constructors establish,
and for a message hashed in one call `maxInput`, past which `mid::sha2`
panics by design. A verifier reachable only through its key's constructor is
stated within that constructor's post, for every key it returns.

- every target: the DER readers in `Rind/Der/PanicFree.lean`, SEC 1,
  PKCS#8, SPKI, PKCS#1's public and private keys, and DER ECDSA signatures;
- x86_64 and aarch64 share `EcdsaPanicFree.lean` for P-256,
  P-384 and P-521. It covers agreement keys from scalars, PKCS#8 and
  SEC 1, parsing any peer encoding and agreement with the parsed key.
  Direct ECDSA key-pair
  loading from a scalar and public key, PKCS#8 or SEC 1 covers
  `P256_SHA256_FIXED`, `P384_SHA384_FIXED` and `P521_SHA512_FIXED`.
  ECDSA verification under a key returned by `PublicKey::new` covers
  fixed and DER signatures with SHA-256, SHA-384 or SHA-512 on every
  curve;
- x86_64 and portable cover RSA public keys from PKCS#1, SPKI and
  components, PKCS#1 v1.5 and PSS verification with SHA-256, SHA-384 or
  SHA-512, PSS with any salt length or the one given to a `pss_sha*`
  algorithm, and each `verify::legacy` algorithm.
  The verification theorems take a loaded key. On x86_64 and portable,
  the SHA-256 theorems also start at the PKCS#1 and SPKI parsers;
- x86_64, aarch64, portable and MCU cover AES-KW and KWP unwrapping in
  `Rind/X86_64/AesKw.lean`, which `admin/prove` copies to the others;
- x86_64, in `Rind/X86_64/PanicFree.lean` and its imports, also covers
  Ed25519 public keys and verification under them on every CPU tier, on
  AVX-512 IFMA for messages below `2^63` bytes,
  X25519 agreement, RSA key pairs from PKCS#8 and PKCS#1, AES-GCM, GCM
  (including its custom-IV separate-tag open), ChaCha20-Poly1305, and
  XChaCha20-Poly1305 opening; ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation;
  X-Wing ciphertexts, encapsulation keys, and decapsulation, given that
  ML-KEM-768's `from_bytes` and decapsulation return; ML-DSA public
  keys, alone and from SPKI, one-shot verification, streaming verification
  with no limit on the combined length of the chunks, expanded secret keys
  and PKCS#8 key pairs;
  `Rind/X86_64/XWingApi.lean` adds X-Wing's seed import, encapsulation keys,
  and decapsulation over the concrete ML-KEM-768 on every CPU tier;
- aarch64: `admin/prove` writes x86_64's file without its RSA and AVX-512
  IFMA sections, and its copy of `XWingApi.lean` gives X-Wing's with and
  without SHA-3. `Rind/Aarch64/Rsa.lean` covers RSA public keys from PKCS#1,
  SPKI and components and private keys from PKCS#1, PKCS#8 and components.
  It covers verification with every signature algorithm and any signature,
  SHA-2 signing under the key, hash and message bounds above, and RSA-OAEP
  loading, encryption and decryption;
- the portable backend: `Rind/Portable/MlKem.lean` covers ML-KEM
  ciphertexts, encapsulation and decapsulation keys, and decapsulation
  without CPU assumptions. Its copy of `XWingApi.lean` covers seed import,
  encapsulation key parsing and decapsulation over portable ML-KEM-768.
  `Rind/Portable/GcmPanicFree.lean`, which `admin/prove` copies to
  `Rind/Mcu/`, covers AES-GCM and GCM opening on 64-bit and 32-bit targets;
- 32-bit microcontrollers, in `Rind/Mcu/PanicFree.lean`: ChaCha20-Poly1305 and
  XChaCha20-Poly1305 opening over the 26-bit Poly1305.

The following proofs also cover the outer key encodings and dispatch.

- `Ed25519Keys.lean` covers SPKI and PKCS#8 on x86_64 (including IFMA),
  aarch64, both portable limb widths and microcontrollers. On the last
  two, `Ed25519.lean` also covers public key parsing and verification.
  `X25519Agreement.lean` covers scalar and PKCS#8 loading on x86_64, aarch64,
  and the portable backend on 64-bit limbs, where it also covers X25519
  agreement and X-Wing ciphertext parsing.
- On x86_64 and aarch64, `OaepLoad.lean` covers all five RSA-OAEP
  loaders, encryption and decryption. The operations inherit the hypotheses
  of `OaepApi.lean`. The message and ciphertext are arbitrary.
  `OaepApi.lean` gives `max_message_len` itself, for any loaded key.
- `EcdsaPublicKey.lean` and `EcdsaPanicFree.lean` cover ECDSA SPKI for
  every curve and digest pairing on x86_64 and aarch64.
  `HpkeSetup.lean` covers agreement SPKI on x86_64 and aarch64.
  The wrappers model the ECDSA descriptor projection and each agreement
  type's choice of SPKI parameters. Both call the translated SPKI reader.
  The ledger lists the files with their Rust quotes,
  `EcdsaDispatch.lean` and `HpkeSetup.lean`, respectively.
- On x86_64, `AnyKey.lean` models `rind::KeyPair::from_pkcs8` through
  the selected loader. It discards
  returned values after each loader and preserves failure and divergence.
  The ECDSA signing statics use the same point parsers for ASN.1 and fixed
  signatures. The typed post-quantum table allows any selection of the
  ML-DSA parameter sets. The dispatcher and static projections
  are quote-checked until Aeneas translates function pointers.
- `HpkePanicFree.lean` on x86_64 and aarch64 covers HPKE public and
  private key parsing for the DH, ML-KEM and X-Wing table entries.
  `RecipientSafe` covers decapsulation of arbitrary wire bytes and
  both recipient and exporter setup under the key invariant. It derives
  success, rejection or divergence from the concrete decapsulator.
  The key schedule takes its existing hash bound of 2^56 bytes on
  `info`. Recipient opening takes the selected cipher's contract.

## The Rust's own bounds arguments

`rind` turns on Clippy's `indexing_slicing` and `arithmetic_side_effects`, so
each place that may panic carries an `#[expect(..., reason = "...")]` that says
why it cannot. [`panic-guard.toml`](../panic-guard.toml) ties each of them to
the theorem that proves it, and [`admin/panic-guard`](../../admin/panic-guard)
fails where the two part. For each `expect` the file names the Rust functions
that hold it and every translation of theirs, by the source spans Aeneas writes
beside each definition, and the translations where no theorem says yet that the
function never fails. Such a theorem may assume something, such as a slice's
length. The file then states it in full, and lists the translated callers that
have no theorem of their own, so that nothing shows they meet it.

It also states what each theorem above says of its entry point. A definition such
as `VerifyPanicFree` is written out, so weakening one shows as well as weakening
the theorem does. What the predicates that remain, such as `KeyLoaded`, mean is
not written out: the constructor's theorem proves them.

- `just check` compares the `expect`s with the file, without Lean. It refuses an
  `expect` that is new, or in another function or file, until a proof run has
  looked at it.
- `admin/prove lean` compares the file with the translation and the compiled
  theorems, copies included, for the modules it builds. A theorem that assumes
  what it claims, even through a definition, does not count, and neither does
  one that says when a call runs forever. `--changed` compares the callers only
  as far as the proofs that the diff reaches. Main's nightly compares them all.
- Against main, a new `expect` needs a theorem in every translation. One outside
  `rind::low` also needs a translation. Where the reason is all the evidence, it
  may not change. Where a theorem in the file says something else than on main, or
  is gone, a `[[change]]` has to say why. That holds for each entry point, for
  each helper while it still has an `expect`, and for each parameter set. No
  reason is enough to leave an entry point that is still in the Rust without a
  theorem about it in place of the one that it lost. A theorem in a module that
  is gone does not count.

After a change, run `just prove lean --changed` and then `admin/panic-guard fix`,
which writes what that run found. Moving code inside a function, or rewording a
reason that a theorem backs, needs only the `fix`.
