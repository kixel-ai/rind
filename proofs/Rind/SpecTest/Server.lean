module
public import Rind.MlDsaSpec
public import Rind.S2nSha256
public import Rind.SpecTest.Core
public import Rind.SpecTest.S2nSha512
public import Rind.SpecTest.Sha2
public import Rind.HpkeSpec
public import Rind.Sha3
public import Rind.SpecTest.MlKem
public import Rind.SpecTest.XWing
public import Rind.S2nChaCha20Poly1305
public import Rind.AesKw
public import Rind.SpecTest.Rsa
public import Rind.SpecTest.Gcm
public import Rind.SpecTest.Ed25519
public import Rind.SpecTest.Ed448
public import Rind.SlhDsa
public import Rind.Rfc6979
@[expose] public section

/-!
# The spec server

The executable `admin/spec-tests` drives: it reads one request a line on
stdin, a spec's name and its inputs, and answers each with the spec's output
on one line. Byte strings are lowercase hex, `-` for none, and numbers
decimal. `Rind.SpecTest` supplies executable twins proven equal to specs
that cannot run at vector-test scale. Ed25519 uses the executable group
operations in `Rind.SpecTest.Upstream`.
An undefined result, such as a point off the curve, gets a word explaining
the refusal. A malformed line request gets `error`, which fails the driver.

With `--binary`, each request or reply starts with a u32 little-endian
payload length, between 1 and 131072 bytes. A request is a sequence of up
to 64 fields, starting with the spec name. Each field is a kind byte
(0 for UTF-8 text, 1 for raw bytes), a u32 little-endian field length, and
the field bytes. Names, selectors and decimal numbers use at most 128 text
bytes per field. Byte
arguments use raw bytes, with zero length for an empty argument.

A reply starts with a kind byte (0 for output, 1 for a named refusal,
2 for an error), followed by the same UTF-8 answer as in line mode,
without a newline or an `error ` prefix. EOF between frames exits cleanly.
A malformed request emits an error frame and exits unsuccessfully.
-/

open Aeneas Aeneas.Std rind.spec

namespace rind.spec.server

/-- The bytes a hex string spells, `-` for none. -/
def parseHex (s : String) : Except String (List Byte) := do
  if s == "-" then return []
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"not hex: {s}"
  let rec go : List Char → Except String (List Byte)
    | a :: b :: rest => do
      let hi ← digit a
      let lo ← digit b
      return BitVec.ofNat 8 (16 * hi + lo) :: (← go rest)
    | [] => pure []
    | [_] => throw s!"odd hex: {s}"
  go s.toList

/-- `bytes` as hex, `-` for none. -/
def hex (bytes : List Byte) : String :=
  if bytes.isEmpty then "-"
  else
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

inductive Arg where
  | text (value : String)
  | raw (value : List Byte)

def Arg.asText : Arg → String
  | .text s => s
  | .raw _ => ""

def bytes : Arg → Except String (List Byte)
  | .text s => parseHex s
  | .raw b => pure b

def nat (arg : Arg) : Except String Nat :=
  let s := arg.asText
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {s}"

/-- A big-endian number. -/
def beNum (bytes : List Byte) : Nat := bytes.foldl (fun a b => 256 * a + b.toNat) 0

/-- `n` as `k` big-endian bytes. -/
def beBytesOf (k n : Nat) : List Byte := (List.range k).reverse.map fun i => BitVec.ofNat 8 (n / 256 ^ i)

def toU8 (b : List Byte) : List U8 := b.map fun x => ⟨x⟩
def ofU8 (b : List U8) : List Byte := b.map (·.bv)

def sha384B (m : List Byte) : List Byte := ofU8 (sha384 (toU8 m))
def sha512B (m : List Byte) : List Byte := ofU8 (sha512 (toU8 m))

/-- A hash by name, and its block length. -/
def hashOf : String → Except String ((List Byte → List Byte) × Nat × Nat)
  | "sha1" => pure (sha1.hash, 64, 20)
  | "sha256" => pure (sha256.hashC, 64, 32)
  | "sha384" => pure (ofU8 ∘ sha384C ∘ toU8, 128, 48)
  | "sha512" => pure (ofU8 ∘ sha512C ∘ toU8, 128, 64)
  | h => throw s!"no hash {h}"

/-- RFC 8017's `DigestInfo` prefix for a hash, by name. -/
def digestInfoOf : String → Except String (List Byte)
  | "sha1" => pure rsa.digestInfoSha1
  | "sha256" => pure rsa.digestInfoSha256
  | "sha384" => pure rsa.digestInfoSha384
  | "sha512" => pure rsa.digestInfoSha512
  | h => throw s!"no DigestInfo for {h}"

/-- A two-prime RSA key's CRT values from its private exponent: `d mod
(p - 1)`, `d mod (q - 1)`, and `q⁻¹ mod p` by Fermat, for a prime `p`, as RFC
8017 section 3.2 defines them. The vectors give `d` alone, and rind's keys
hold the same values. -/
def crtOf (d p q : Nat) : Nat × Nat × Nat :=
  (d % (p - 1), d % (q - 1), powMod p (p.log2 + 1) q (p - 2))

/-- SHA-256 over s2n-bignum's block function: FIPS 180-4's padding, its
words, and `sha256_hash_blocks` from the initial value. -/
def sha256S2n (m : List Byte) : List Byte :=
  let bs := blocks 64 (pad m)
  (s2n.hashBlocks (fun i => words bs[i]!) sha256.H0 bs.length).flatMap BitVec.toBEBytes

/-- The SHA-512 family over s2n-bignum's block function, from `iv`. -/
def sha512S2n (iv : List U64) (len : Nat) (m : List Byte) : List Byte :=
  let p := sha512Pad (toU8 m)
  let n := p.length / 128
  let h := s2n.sha512.hashBlocksC (fun i => (blockWords ((p.drop (128 * i)).take 128)).map (·.bv))
    (iv.map (·.bv)) n
  (h.flatMap BitVec.toBEBytes).take len

/-- A 32-bit counter, as its decimal value. -/
def word (s : Arg) : Except String (BitVec 32) := do
  let n ← nat s
  if n < 2 ^ 32 then pure (BitVec.ofNat 32 n) else throw s!"not a 32-bit counter: {s.asText}"

def aesAlg (key : List Byte) : Except String vale.Algorithm :=
  match key.length with
  | 16 => pure .AES_128
  | 24 => pure .AES_192
  | 32 => pure .AES_256
  | n => throw s!"no AES key of {n} bytes"

/-- `b`, refused unless it is `n` bytes: the models index fixed-length
inputs, such as a ChaCha20 key's eight words, without checking. -/
def sized (n : Nat) (b : List Byte) : Except String (List Byte) :=
  if b.length = n then pure b else throw s!"{b.length} bytes, not {n}"

/-- The argument's bytes, refused unless their length is `n`. -/
def bytesN (n : Nat) (s : Arg) : Except String (List Byte) := do sized n (← bytes s)

def opt (o : Option (List Byte)) : String := match o with
  | some b => hex b
  | none => "none"

def bool (b : Bool) : String := if b then "1" else "0"

/-! ## The NIST curves -/

structure Curve where
  p : Nat
  n : Nat
  b : Nat
  G : nist.Point
  len : Nat
  hash : List Byte → List Byte

def curveOf : String → Except String Curve
  | "p256" => pure ⟨p256, n256, b256, p256G, 32, sha256.hash⟩
  | "p384" => pure ⟨p384, n384, b384, p384G, 48, sha384B⟩
  | "p521" => pure ⟨p521, n521, b521, p521G, 66, sha512B⟩
  | c => throw s!"no curve {c}"

def point (C : Curve) : nist.Point → String
  | some (x, y) => s!"{hex (beBytesOf C.len x)} {hex (beBytesOf C.len y)}"
  | none => "infinity"

/-! ## ML-KEM -/

open Spec.MLKEM in
def paramOf : String → Except String ParameterSet
  | "512" => pure .ML_KEM_512
  | "768" => pure .ML_KEM_768
  | "1024" => pure .ML_KEM_1024
  | s => throw s!"no ML-KEM-{s}"

/-- An SLH-DSA parameter set by its FIPS 205 name. -/
def slhOf (set : String) : Except String slhdsa.Params :=
  match slhdsa.ofName set with
  | some p => pure p
  | none => throw s!"no SLH-DSA set {set}"

def vec (n : Nat) (b : List Byte) : Except String (Spec.𝔹 n) :=
  if h : b.length = n then pure ⟨b.toArray, by simpa using h⟩
  else throw s!"{b.length} bytes, not {n}"

/-! ## ML-DSA

Rind's FIPS 204 spec bounds each rejection loop by Appendix C's minimums,
`minBounds`, and returns `none` past one, which FIPS 204 lets an
implementation refuse; no published vector or random key reaches one. -/

/-- The parameter set a request names: `44`, `65`, or `87`. -/
def mldsaOf : String → Except String rind.spec.mldsa.Params
  | "44" => pure rind.spec.mldsa.mlDsa44
  | "65" => pure rind.spec.mldsa.mlDsa65
  | "87" => pure rind.spec.mldsa.mlDsa87
  | s => throw s!"no ML-DSA-{s}"

/-- The message representative `μ` the words after a key name, under the key
hash `tr`: `mu μ`, given; `internal M′`, of `ML-DSA.Sign_internal`'s message;
or `external ctx M`, of `ML-DSA.Sign`'s message and context, `none` for a
context longer than 255 bytes. -/
def mldsaMu (tr : List Byte) : List Arg → Except String (Option (List Byte))
  | [.text "mu", mu] => return some (← bytesN 64 mu)
  | [.text "internal", m] => return some (rind.spec.mldsa.messageRep tr (← bytes m))
  | [.text "external", ctx, m] =>
    return (rind.spec.mldsa.formatPure (← bytes ctx) (← bytes m)).map (rind.spec.mldsa.messageRep tr)
  | w => throw s!"no ML-DSA message {w.map Arg.asText}"

/-- HPKE over the same executable hashes as the HKDF requests. -/
def hpkeRequest : List Arg → Except String String
  | [.text "derive", kem, ikm] => do
    let id ← nat kem
    let ikm ← bytes ikm
    if [16, 17, 18].contains id then
      let C ← curveOf (if id == 16 then "p256" else if id == 17 then "p384" else "p521")
      let (H, B, len) ← hashOf (if id == 16 then "sha256" else if id == 17 then "sha384" else "sha512")
      return opt (hpke.deriveNist (hmac H B) len id C.len C.n ikm)
    if id == 32 then return hex (hpke.deriveX25519 (hmac sha256.hashC 64) ikm)
    if id == 33 then
      let (H, B, _) ← hashOf "sha512"
      return hex (hpke.deriveX448 (hmac H B) ikm)
    unless [64, 65, 66, 0x647a].contains id do throw s!"unsupported HPKE derivation {id}"
    let n := if id == 0x647a then 32 else 64
    return hex (shake256 (hpke.deriveSeedInput id ikm n) n)
  | [.text "dh", .text "33", dh, enc, pk] => do
    let (H, B, len) ← hashOf "sha512"
    return hex (hpke.extractAndExpand (hmac H B) len 33 (← bytesN 56 dh)
      ((← bytesN 56 enc) ++ (← bytesN 56 pk)))
  | [.text "dh", dh, enc, pk] => do
    return hex (hpke.extractAndExpand (hmac sha256.hashC 64) 32 32 (← bytesN 32 dh)
      ((← bytesN 32 enc) ++ (← bytesN 32 pk)))
  | [.text "nonce", base, seq] => do
    let seq ← nat seq
    if seq ≥ 2^64 - 1 then return "none"
    return hex (hpke.computeNonce (← bytesN 12 base) (BitVec.ofNat 64 seq))
  | [kem, kdf, aead, ss, info] => do
    let (H, B, len) ← hashOf (← hpkeHash kdf.asText)
    let suite := hpke.hpkeSuiteId (← nat kem) (← nat kdf) (← nat aead)
    let ss ← bytes ss
    let info ← bytes info
    let ex := hpke.scheduleExporterSecret (hmac H B) len suite ss info
    if aead.asText == "65535" then return s!"- - {hex ex}"
    unless ["1", "2", "3"].contains aead.asText do throw s!"unsupported HPKE AEAD {aead.asText}"
    let key := hpke.scheduleKey (hmac H B) len suite ss info (if aead.asText == "1" then 16 else 32)
    let iv := hpke.scheduleBaseNonce (hmac H B) len suite ss info 12
    return s!"{hex key} {hex iv} {hex ex}"
  | [.text "export", kem, kdf, aead, ex, ctx, L] => do
    let (H, B, len) ← hashOf (← hpkeHash kdf.asText)
    let suite := hpke.hpkeSuiteId (← nat kem) (← nat kdf) (← nat aead)
    let L ← nat L
    if L > 255 * len then return "none"
    return hex (hpke.secretExport (hmac H B) len suite (← bytesN len ex) (← bytes ctx) L)
  | args => throw s!"bad HPKE request {args.map Arg.asText}"
where
  hpkeHash : String → Except String String
    | "1" => pure "sha256"
    | "2" => pure "sha384"
    | "3" => pure "sha512"
    | s => throw s!"unsupported HPKE KDF {s}"

/-! ## Requests -/

def outputLength (binary : Bool) (arg : Arg) : Except String Nat := do
  let n ← nat arg
  if binary && n > 16384 then throw "binary SHAKE output limit exceeded"
  return n

def answer (args : List Arg) (binary := false) : Except String String := do
  match args with
  | (.text "hpke") :: rest => hpkeRequest rest
  | [.text "sha1", m] => return hex (sha1.hash (← bytes m))
  | [.text "md5", m] => return hex (md5.hash (← bytes m))
  | [.text "sha256", m] => return hex (sha256.hash (← bytes m))
  | [.text "sha256-s2n", m] => return hex (sha256S2n (← bytes m))
  | [.text "sha384", m] => return hex (sha384B (← bytes m))
  | [.text "sha384-s2n", m] => return hex (sha512S2n sha384Iv 48 (← bytes m))
  | [.text "sha512", m] => return hex (sha512B (← bytes m))
  | [.text "sha512-s2n", m] => return hex (sha512S2n sha512Iv 64 (← bytes m))
  | [.text "sha512_256", m] => return hex (ofU8 (sha512_256 (toU8 (← bytes m))))
  | [.text "sha512_256-s2n", m] => return hex (sha512S2n sha512_256Iv 32 (← bytes m))
  | [.text "sha3_256", m] => return hex (sha3_256 (← bytes m))
  | [.text "sha3_384", m] => return hex (sha3_384 (← bytes m))
  | [.text "sha3_512", m] => return hex (sha3_512 (← bytes m))
  | [.text "shake128", m, n] => return hex (shake128 (← bytes m) (← outputLength binary n))
  | [.text "shake256", m, n] => return hex (shake256 (← bytes m) (← outputLength binary n))
  | [.text "sha3_256-symcrypt", m] => return hex (Spec.SHA3.sha3_256 (toB (← bytes m))).toList
  | [.text "shake128-symcrypt", m, n] => return hex (Spec.SHA3.shake128 (toB (← bytes m)) (← outputLength binary n)).toList
  | [.text "hmac", h, k, m] =>
    let (H, B, _) ← hashOf h.asText
    return hex (hmac H B (← bytes k) (← bytes m))
  | [.text "hkdf", h, ikm, salt, info, L] =>
    let (H, B, len) ← hashOf h.asText
    let prk := hkdfExtract (hmac H B) (← bytes salt) (← bytes ikm)
    let (info, L) := (← bytes info, ← nat L)
    -- RFC 5869 bounds L at 255 blocks, past which the spec's one-byte
    -- counter wraps.
    if L > 255 * len then return "none"
    return hex (hkdfExpand (hmac H B) len prk info L)
  | [.text "pbkdf2", h, pw, salt, c, L] =>
    let (H, B, len) ← hashOf h.asText
    let (pw, salt, c, L) := (← bytes pw, ← bytes salt, ← nat c, ← nat L)
    -- RFC 8018 takes a positive count, and the spec would answer 0 as 1.
    if c = 0 then return "none"
    if binary && (c > 100 ∨ L > 1024) then throw "binary PBKDF2 work limit exceeded"
    return hex (pbkdf2 (hmac H B) len pw salt c L)
  -- ChaCha20 on the blocks RFC 8439's 32-bit counter covers from `ctr`,
  -- the theorems' domain, `none` past them.
  | [.text "chacha20", k, ctr, n, m] =>
    let (k, ctr, n, m) := (← bytesN 32 k, ← word ctr, ← bytesN 12 n, ← bytes m)
    if ctr.toNat + (m.length + 63) / 64 > 2 ^ 32 then return "none"
    return hex (chacha20.encrypt k ctr n m)
  | [.text "chacha20-s2n", k, ctr, n, m] =>
    let (k, ctr, n, m) := (← bytesN 32 k, ← word ctr, ← bytesN 12 n, ← bytes m)
    if ctr.toNat + (m.length + 63) / 64 > 2 ^ 32 then return "none"
    return hex (s2n.chacha20Encrypt k ctr n m)
  | [.text "hchacha20", k, n] => return hex (chacha20.hchacha20 (← bytesN 32 k) (← bytesN 16 n))
  | [.text "poly1305", k, m] => return hex (poly1305.mac (← bytesN 32 k) (← bytes m))
  | [.text "poly1305-s2n", k, m] => return hex (s2n.poly1305Mac (← bytesN 32 k) (← bytes m))
  | [.text "chacha20poly1305-seal", k, n, a, m] =>
    let (c, t) := chacha20poly1305.seal (← bytesN 32 k) (← bytesN 12 n) (← bytes a) (← bytes m)
    return s!"{hex c} {hex t}"
  | [.text "chacha20poly1305-open", k, n, a, c, t] =>
    let (m, ok) := chacha20poly1305.open (← bytesN 32 k) (← bytesN 12 n) (← bytes a) (← bytes c) (← bytes t)
    return s!"{hex m} {bool ok}"
  | [.text "chacha20poly1305-s2n-seal", k, n, a, m] =>
    let (c, t) := s2n.chacha20Poly1305Seal (← bytesN 32 k) (← bytesN 12 n) (← bytes a) (← bytes m)
    return s!"{hex c} {hex t}"
  | [.text "chacha20poly1305-s2n-open", k, n, a, c, t] =>
    let (m, ok) := s2n.chacha20Poly1305Open (← bytesN 32 k) (← bytesN 12 n) (← bytes a) (← bytes c) (← bytes t)
    return s!"{hex m} {bool ok}"
  | [.text "xchacha20poly1305-seal", k, n, a, m] =>
    let (c, t) := chacha20poly1305.xseal (← bytesN 32 k) (← bytesN 24 n) (← bytes a) (← bytes m)
    return s!"{hex c} {hex t}"
  | [.text "xchacha20poly1305-open", k, n, a, c, t] =>
    let (m, ok) := chacha20poly1305.xopen (← bytesN 32 k) (← bytesN 24 n) (← bytes a) (← bytes c) (← bytes t)
    return s!"{hex m} {bool ok}"
  | [.text "hp-chacha20", k, s] => return hex (chacha20.headerProtectionMask (← bytesN 32 k) (← bytesN 16 s))
  | [.text "hp-aes", k, s] =>
    let k ← bytes k
    return hex (vale.aesHeaderMask (← aesAlg k) k (← bytesN 16 s))
  | [.text "aes-encrypt", k, b] =>
    let k ← bytes k
    return hex (vale.aesBlock (← aesAlg k) k (← bytesN 16 b))
  | [.text "aes-decrypt", k, b] =>
    let k ← bytes k
    return hex (vale.aesBlockDecrypt (← aesAlg k) k (← bytesN 16 b))
  | [.text "aes-gcm-seal", k, iv, a, m] =>
    let k ← bytes k
    let (c, t) := vale.gcmEncryptC (← aesAlg k) k (← bytes iv) (← bytes m) (← bytes a)
    return s!"{hex c} {hex t}"
  | [.text "aes-gcm-open", k, iv, a, c, t] =>
    let k ← bytes k
    let (m, ok) := vale.gcmDecryptC (← aesAlg k) k (← bytes iv) (← bytes c) (← bytes a) (← bytes t)
    return s!"{hex m} {bool ok}"
  | [.text "aes-ctr", k, bits, t0, d] =>
    let (k, bits, t0, d) := (← bytes k, ← nat bits, ← bytesN 16 t0, ← bytes d)
    let alg ← aesAlg k
    -- The theorems' domain: a width from 1 to 128 bits, and no more blocks
    -- than the counter's 2^bits, past which the spec would reuse them.
    if bits = 0 ∨ bits > 128 then return "none"
    if 2 ^ bits < (d.length + 15) / 16 then return "none"
    return hex (vale.aesCtr alg k bits t0 d)
  | [.text "aes-cbc-encrypt", k, iv, m] =>
    let k ← bytes k
    return hex (vale.cbcEncrypt (← aesAlg k) k (← bytesN 16 iv) (vale.pkcs7Pad (← bytes m)))
  | [.text "aes-cbc-decrypt", k, iv, c] =>
    let k ← bytes k
    let (iv, c) := (← bytesN 16 iv, ← bytes c)
    -- The spec drops a partial last block, which rind's theorems refuse.
    if c.length % 16 ≠ 0 then return "none"
    return opt (vale.pkcs7Unpad (vale.cbcDecrypt (← aesAlg k) k iv c))
  -- Key wrap on the lengths `AesKek`'s theorems pass the specs, `none`
  -- outside them: KW wraps two semiblocks or more and unwraps three or more,
  -- KWP wraps a byte or more and unwraps two semiblocks or more.
  | [.text "aes-kw-wrap", k, m] =>
    let (k, m) := (← bytes k, ← bytes m)
    let alg ← aesAlg k
    if m.length < 16 ∨ m.length % 8 ≠ 0 then return "none"
    return hex (vale.kwAE alg k m)
  | [.text "aes-kw-unwrap", k, c] =>
    let (k, c) := (← bytes k, ← bytes c)
    let alg ← aesAlg k
    if c.length < 24 ∨ c.length % 8 ≠ 0 then return "none"
    return opt (vale.kwAD alg k c)
  | [.text "aes-kwp-wrap", k, m] =>
    let (k, m) := (← bytes k, ← bytes m)
    let alg ← aesAlg k
    if m.length < 1 then return "none"
    return hex (vale.kwpAE alg k m)
  | [.text "aes-kwp-unwrap", k, c] =>
    let (k, c) := (← bytes k, ← bytes c)
    let alg ← aesAlg k
    if c.length < 16 ∨ c.length % 8 ≠ 0 then return "none"
    return opt (vale.kwpAD alg k c)
  | [.text "ec-mul", c, d, qx, qy] =>
    let C ← curveOf c.asText
    let (d, Q) := (beNum (← bytes d), some (beNum (← bytes qx), beNum (← bytes qy)))
    if nist.OnCurve C.p C.b Q then return point C (nist.powC C.p Q d)
    else return "offcurve"
  | [.text "ec-base", c, d] =>
    let C ← curveOf c.asText
    return point C (nist.powC C.p C.G (beNum (← bytes d)))
  | [.text "ecdsa-sign", c, d, k, e] =>
    let C ← curveOf c.asText
    match nist.ecdsaSignC C.p C.n C.G (beNum (← bytes d)) (beNum (← bytes k)) (beNum (← bytes e)) with
    | some (r, s) => return s!"{hex (beBytesOf C.len r)} {hex (beBytesOf C.len s)}"
    | none => return "none"
  | [.text "rfc6979", c, h, x, m] =>
    let C ← curveOf c.asText
    let (H, B, len) ← hashOf h.asText
    let x := beNum (← bytes x)
    if ¬(0 < x ∧ x < C.n) then return "badkey"
    -- A candidate outside [1, q) has odds of at most 2^-32 on these curves,
    -- so 8 tries find the nonce of any input the driver draws.
    match rfc6979Nonce (hmac H B) len C.n x (H (← bytes m)) 8 with
    | some k => return hex (beBytesOf C.len k)
    | none => return "none"
  | [.text "ecdsa-verify", c, qx, qy, m, r, s] =>
    let C ← curveOf c.asText
    let Q := some (beNum (← bytes qx), beNum (← bytes qy))
    let (m, r, s) := (← bytes m, beNum (← bytes r), beNum (← bytes s))
    if nist.OnCurve C.p C.b Q then
      return bool (nist.ecdsaVerifiesC C.p C.n C.G Q (beNum (C.hash m)) r s)
    else return "offcurve"
  | [.text "ed25519-public", seed] =>
    return hex (ofU8 (publicKeyWith upstream.edPow (toU8 (← bytes seed))))
  | [.text "ed25519-sign", seed, m] =>
    return hex (ofU8 (signWith upstream.edPow (toU8 (← bytes seed)) (toU8 (← bytes m))))
  | [.text "ed25519-verify", key, m, sig] =>
    let (key, m, sig) := (← bytes key, ← bytes m, ← bytes sig)
    if key.length ≠ 32 then return "badkey"
    match decodeC (leNat (toU8 key)) with
    | some A => return bool (verifiesWith upstream.edPow upstream.edMul A (toU8 key) (toU8 m) (toU8 sig))
    | none => return "badkey"
  | [.text "ed25519-small-key", key] =>
    -- Whether rind's theorems refuse `key` as of small order before verifying.
    return bool (decide (leNat (toU8 (← bytes key)) % 2 ^ 255 ∈ edSmallOrderY))
  | [.text "ed25519-small-order"] =>
    -- Each listed y is of a point whose order divides 8, and the distinct
    -- ones are the y of all eight such points.
    let ok := edSmallOrderY.all fun y => [0, 2 ^ 255].any fun sign =>
      match decodeC (sign + y % p25519) with
      | some P => upstream.edPow P 8 == (0, 1)
      | none => false
    let count := (edSmallOrderY.eraseDups.filter (· < p25519)).foldl (fun c y =>
      c + ([0, 2 ^ 255].filter fun sign => (decodeC (sign + y)).isSome).length) 0
    return bool (ok && count == 8)
  | [.text "ed448-public", seed] =>
    return hex (ofU8 (ed448PublicKeyC (toU8 (← bytes seed))))
  | [.text "ed448-sign", seed, m] =>
    return hex (ofU8 (ed448SignC (toU8 (← bytes seed)) (toU8 (← bytes m))))
  | [.text "ed448-verify", key, m, sig] =>
    let (key, m, sig) := (← bytes key, ← bytes m, ← bytes sig)
    if key.length ≠ 57 then return "badkey"
    match ed448DecodeC (leNat (toU8 key)) with
    | some A => return bool (ed448VerifiesC A (toU8 key) (toU8 m) (toU8 sig))
    | none => return "badkey"
  | [.text "ed448-small-key", key] =>
    let key ← bytes key
    if key.length ≠ 57 then return "badkey"
    match ed448DecodeC (leNat (toU8 key)) with
    | some A => return bool (ed448IsSmallOrderC A)
    | none => return "badkey"
  | [.text "x448", k, u] =>
    return hex (ofU8 (leBytesOf 56 (rfcx448 (leNat (toU8 (← bytesN 56 k))) (leNat (toU8 (← bytesN 56 u))))))
  | [.text "x25519", k, u] =>
    return hex (ofU8 (leBytesOf 32 (rfcx25519 (leNat (toU8 (← bytes k))) (leNat (toU8 (← bytes u))))))
  | [.text "rsa-pkcs1-verify", h, n, e, m, s] =>
    let (H, _, _) ← hashOf h.asText
    let di ← digestInfoOf h.asText
    return bool (rsa.pkcs1v15VerifyC (beNum (← bytes n)) (beNum (← bytes e)) H di (← bytes m) (← bytes s))
  | [.text "rsa-pss-verify", h, n, e, m, s, sLen] =>
    let (H, _, len) ← hashOf h.asText
    return bool (rsa.pssVerifyC (beNum (← bytes n)) (beNum (← bytes e)) H len (← bytes m) (← bytes s)
      (← nat sLen))
  | [.text "rsa-pkcs1-sign", h, n, d, p, q, m] =>
    let (H, _, _) ← hashOf h.asText
    let di ← digestInfoOf h.asText
    let (p, q) := (beNum (← bytes p), beNum (← bytes q))
    let (dP, dQ, qInv) := crtOf (beNum (← bytes d)) p q
    return match rsa.pkcs1v15SignC (beNum (← bytes n)) p q dP dQ qInv H di (← bytes m) with
      | some S => hex S
      | none => "none"
  | [.text "rsa-pss-sign", h, n, d, p, q, m, salt] =>
    let (H, _, len) ← hashOf h.asText
    let (p, q) := (beNum (← bytes p), beNum (← bytes q))
    let (dP, dQ, qInv) := crtOf (beNum (← bytes d)) p q
    return match rsa.pssSignC (beNum (← bytes n)) p q dP dQ qInv H len (← bytes m) (← bytes salt) with
      | some S => hex S
      | none => "none"
  | [.text "rsa-oaep-decrypt", h, n, d, p, q, c, label] =>
    let (H, _, len) ← hashOf h.asText
    let (p, q) := (beNum (← bytes p), beNum (← bytes q))
    let (dP, dQ, qInv) := crtOf (beNum (← bytes d)) p q
    return match rsa.oaepDecryptC (beNum (← bytes n)) p q dP dQ qInv H len (← bytes label) (← bytes c) with
      | some M => hex M
      | none => "none"
  | [.text "rsa-oaep-encrypt", h, n, e, m, label, seed] =>
    let (H, _, len) ← hashOf h.asText
    return match rsa.oaepEncryptC (beNum (← bytes n)) (beNum (← bytes e)) H len (← bytes label) (← bytes m)
        (← bytes seed) with
      | some C => hex C
      | none => "none"
  | [.text "mlkem-keygen", set, d, z] =>
    let p ← paramOf set.asText
    let (ek, dk) := Spec.MLKEM.KeyGen_internalC p (← vec 32 (← bytes d)) (← vec 32 (← bytes z))
    return s!"{hex ek.toList} {hex dk.toList}"
  | [.text "mlkem-encaps", set, ek, m] =>
    let p ← paramOf set.asText
    let ek ← vec _ (← bytes ek)
    let m ← vec 32 (← bytes m)
    if Spec.MLKEM.Encaps.KeyCheck p ek then
      let (K, c) := Spec.MLKEM.Encaps_internalC p ek m
      return s!"{hex K.toList} {hex c.toList}"
    else return "badkey"
  | [.text "mlkem-decaps", set, dk, c] =>
    let p ← paramOf set.asText
    let dk ← vec _ (← bytes dk)
    match Spec.MLKEM.DecapsC p dk (← vec _ (← bytes c)) with
    | some K => return hex K.toList
    | none => return "badkey"
  -- X-Wing over RFC 7748's ladder, as `x25519` runs it.
  | [.text "xwing-keygen", sk] =>
    return hex (xwing.publicKeyC (rfcx25519 · 9) (← vec 32 (← bytes sk))).toList
  | [.text "xwing-encaps", pk, eseed] =>
    match xwing.encapsulateDerandC rfcx25519 (rfcx25519 · 9) (← vec 1216 (← bytes pk)) (← vec 64 (← bytes eseed)) with
    | some (ss, ct) => return s!"{hex ss.toList} {hex ct.toList}"
    | none => return "badkey"
  | [.text "xwing-decaps", sk, ct] =>
    return hex (xwing.decapsulateC rfcx25519 (rfcx25519 · 9) (← vec 1120 (← bytes ct)) (← vec 32 (← bytes sk))).toList
  | [.text "mldsa-keygen", set, xi] =>
    let p ← mldsaOf set.asText
    match rind.spec.mldsa.keyGenInternal p rind.spec.mldsa.minBounds (← bytesN 32 xi) with
    | some (pk, sk) => return s!"{hex pk} {hex sk}"
    | none => return "none"
  | (.text "mldsa-sign") :: set :: sk :: rnd :: msg =>
    let p ← mldsaOf set.asText
    let sk ← bytesN p.skLen sk
    match ← mldsaMu (rind.spec.mldsa.skTr sk) msg with
    | some mu => return opt (rind.spec.mldsa.signMu p rind.spec.mldsa.minBounds sk mu (← bytesN 32 rnd))
    | none => return "none"
  | (.text "mldsa-verify") :: set :: pk :: sig :: msg =>
    let p ← mldsaOf set.asText
    let pk ← bytesN p.pkLen pk
    let sig ← bytesN p.sigLen sig
    -- Algorithm 3 returns false for a context longer than 255 bytes.
    match ← mldsaMu (rind.spec.mldsa.pkTr pk) msg with
    | some mu => match rind.spec.mldsa.verifyMu p rind.spec.mldsa.minBounds pk mu sig with
      | some b => return bool b
      | none => return "none"
    | none => return "0"
  | [.text "slhdsa-keygen", set, skSeed, skPrf, pkSeed] =>
    let p ← slhOf set.asText
    let (sk, pk) := slhdsa.keygenInternal p (← bytes skSeed) (← bytes skPrf) (← bytes pkSeed)
    return s!"{hex sk} {hex pk}"
  -- The internal interface signs `m` as it is, and takes no context, `-`.
  | [.text "slhdsa-sign", set, .text "internal", sk, m, .text "-", addrnd]
  | [.text "slhdsa-sign", set, .text "internal", sk, m, .raw [], addrnd] =>
    let p ← slhOf set.asText
    return hex (slhdsa.signInternal p (← bytes m) (← bytes sk) (← bytes addrnd))
  | [.text "slhdsa-sign", set, .text "external", sk, m, ctx, addrnd] =>
    let p ← slhOf set.asText
    match slhdsa.sign p (← bytes m) (← bytes ctx) (← bytes sk) (← bytes addrnd) with
    | some sig => return hex sig
    | none => return "none"
  | [.text "slhdsa-verify", set, .text "internal", pk, m, .text "-", sig]
  | [.text "slhdsa-verify", set, .text "internal", pk, m, .raw [], sig] =>
    let p ← slhOf set.asText
    return bool (slhdsa.verifyInternal p (← bytes m) (← bytes sig) (← bytes pk))
  | [.text "slhdsa-verify", set, .text "external", pk, m, ctx, sig] =>
    let p ← slhOf set.asText
    return bool (slhdsa.verify p (← bytes m) (← bytes sig) (← bytes ctx) (← bytes pk))
  | [op, a, b, x, y] =>
    rind.spec.coreModel.answer hex op.asText (toU8 (← bytes a)) (toU8 (← bytes b))
      (← nat x) (← nat y)
  | _ => throw s!"no request {args.map Arg.asText}"

def maxFrame : Nat := 128 * 1024

def lengthOf (buf : ByteArray) (offset : Nat) : Nat :=
  (List.range 4).foldl (fun n i => n + buf[offset + i]!.toNat * 256 ^ i) 0

def decode (frame : ByteArray) : Except String (List Arg) := do
  let mut offset := 0
  let mut args := #[]
  while offset < frame.size do
    if args.size == 64 then throw "too many request fields"
    if offset + 5 > frame.size then throw "truncated field header"
    let kind := frame[offset]!
    let len := lengthOf frame (offset + 1)
    let first := offset + 5
    if first + len > frame.size then throw "truncated field payload"
    let data := frame.extract first (first + len)
    let arg ← match kind with
      | 0 =>
        if len > 128 then throw "text field exceeds 128 bytes"
        match String.fromUTF8? data with
        | some s => pure (Arg.text s)
        | none => throw "invalid UTF-8 field"
      | 1 =>
        if args.isEmpty then throw "expected a text spec name"
        pure (Arg.raw (data.toList.map (·.toBitVec)))
      | _ => throw "unknown field kind"
    args := args.push arg
    offset := first + len
  return args.toList

/-- Reads up to `len` bytes, including when a pipe supplies them in pieces. -/
def readFrameBytes (input : IO.FS.Stream) (len : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  while data.size < len do
    let next ← input.read (len - data.size).toUSize
    if next.isEmpty then break
    data := data ++ next
  return data

def readRequest (input : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let header ← readFrameBytes input 4
  if header.isEmpty then return .ok none
  if header.size != 4 then return .error "truncated frame header"
  let len := lengthOf header 0
  if len == 0 || len > maxFrame then return .error s!"invalid frame length {len}"
  let data ← readFrameBytes input len
  if data.size != len then return .error "truncated frame payload"
  return .ok (some data)

def writeReply (output : IO.FS.Stream) (kind : UInt8) (body : ByteArray) : IO Unit := do
  let len := body.size + 1
  let header := (List.range 4).foldl (fun b i => b.push (UInt8.ofNat (len / 256 ^ i))) ByteArray.empty
  output.write (header.push kind ++ body)
  output.flush

def binaryLoop : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let request ← readRequest input
    let reply := do
      let some frame ← request | return none
      return some (← answer (← decode frame) (binary := true))
    match reply with
    | .ok none => return 0
    | .ok (some value) =>
      let body := value.toUTF8
      if body.size < maxFrame then
        let refusal := ["none", "offcurve", "badkey", "infinity", "panic"].contains value
        writeReply output (if refusal then 1 else 0) body
      else
        writeReply output 2 "reply exceeds frame limit".toUTF8
        return 1
    | .error e =>
      let body := e.toUTF8
      writeReply output 2 (if body.size < maxFrame then body else "invalid request".toUTF8)
      return 1
  return 0

def lineLoop : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    match answer (args.map Arg.text) with
    | .ok out => stdout.putStrLn out
    | .error e => stdout.putStrLn s!"error {e}"
    stdout.flush
  return 0


end rind.spec.server

open rind.spec.server in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] => lineLoop
  | ["--binary"] => binaryLoop
  | _ => do
    IO.eprintln "usage: spec-server [--binary]"
    return 2
