-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.HaclCurve25519
public import Rind.HaclHashSpec
public import Rind.HaclHmacHkdf
public import Rind.HaclP256
public import Rind.HpkeSpec
public import Rind.Bytes
public import Rind.Sha2Lemmas
@[expose] public section

/-!
# HACL*'s agile HPKE specification

A direct semantic transliteration of HACL* commit
`f557259007db9933442dde10aa995c1b00bd3446`'s
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Agile.HPKE.fst
and its interface `specs/Spec.Agile.HPKE.fsti`, with `dh` and `secret_to_public` from
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Agile.DH.fst.
HACL*'s ciphersuite is represented by the parameters that its specification
inspects. Its exact valid KEM domain is DHKEM(P-256, HKDF-SHA256) and DHKEM(X25519, HKDF-SHA256).
Refinement predicates are dropped, so the lengths they fix are for the caller to
keep. The PSK and authenticated modes, which rind does not offer, and the AEAD
operations are outside this file.

A KEM's functions take its hash as `H`, `B` and `hashLen`, as the key schedule's
do, and the theorems about them instantiate it with HACL*'s SHA-256
(`Rind.HaclHashSpec`), the only `kem_hash` that a valid ciphersuite has.
-/

namespace rind.haclHpke

abbrev Bytes := List Byte

/-- HACL*'s generated label literals. -/
def version : Bytes := [0x48, 0x50, 0x4b, 0x45, 0x2d, 0x76, 0x31]
def labelEaePrk : Bytes := [0x65, 0x61, 0x65, 0x5f, 0x70, 0x72, 0x6b]
def labelKem : Bytes := [0x4b, 0x45, 0x4d]
def labelHpke : Bytes := [0x48, 0x50, 0x4b, 0x45]
def labelSharedSecret : Bytes := [0x73, 0x68, 0x61, 0x72, 0x65, 0x64, 0x5f, 0x73, 0x65, 0x63, 0x72, 0x65, 0x74]
def labelPskIdHash : Bytes := [0x70, 0x73, 0x6b, 0x5f, 0x69, 0x64, 0x5f, 0x68, 0x61, 0x73, 0x68]
def labelInfoHash : Bytes := [0x69, 0x6e, 0x66, 0x6f, 0x5f, 0x68, 0x61, 0x73, 0x68]
def labelSecret : Bytes := [0x73, 0x65, 0x63, 0x72, 0x65, 0x74]
def labelKey : Bytes := [0x6b, 0x65, 0x79]
def labelBaseNonce : Bytes := [0x62, 0x61, 0x73, 0x65, 0x5f, 0x6e, 0x6f, 0x6e, 0x63, 0x65]
def labelExp : Bytes := [0x65, 0x78, 0x70]
def labelSec : Bytes := [0x73, 0x65, 0x63]
def labelDkpPrk : Bytes := [0x64, 0x6b, 0x70, 0x5f, 0x70, 0x72, 0x6b]
def labelCandidate : Bytes := [0x63, 0x61, 0x6e, 0x64, 0x69, 0x64, 0x61, 0x74, 0x65]
def labelSk : Bytes := [0x73, 0x6b]

inductive Dh
  | p256
  | curve25519

deriving DecidableEq

inductive Hash
  | sha256
  | sha384
  | sha512

deriving DecidableEq

inductive Aead
  | aes128Gcm
  | aes256Gcm
  | chacha20Poly1305
  | exportOnly

deriving DecidableEq

structure CipherSuite where
  dh : Dh
  kemHash : Hash
  aead : Aead
  hash : Hash

def validKem : Dh → Hash → Bool
  | .p256, .sha256 | .curve25519, .sha256 => true
  | _, _ => false

def validAead : Aead → Bool
  | .aes128Gcm | .aes256Gcm | .chacha20Poly1305 | .exportOnly => true

def validHash : Hash → Bool
  | .sha256 | .sha384 | .sha512 => true

def validHaclCipherSuite (cs : CipherSuite) : Bool :=
  validKem cs.dh cs.kemHash && validAead cs.aead && validHash cs.hash

/-- HACL*'s `id_kem`. -/
def idKem : Dh → Hash → Bytes
  | .p256, .sha256 => [0, 16]
  | .curve25519, .sha256 => [0, 32]
  | _, _ => []

/-- HACL*'s `id_kdf`. -/
def idKdf : Hash → Bytes
  | .sha256 => [0, 1]
  | .sha384 => [0, 2]
  | .sha512 => [0, 3]

/-- HACL*'s `id_aead`. -/
def idAead : Aead → Bytes
  | .aes128Gcm => [0, 1]
  | .aes256Gcm => [0, 2]
  | .chacha20Poly1305 => [0, 3]
  | .exportOnly => [255, 255]

/-- HACL*'s `suite_id_kem`. -/
def suiteIdKem (cs : CipherSuite) : Bytes :=
  labelKem ++ idKem cs.dh cs.kemHash

/-- HACL*'s `suite_id_hpke`. -/
def suiteIdHpke (cs : CipherSuite) : Bytes :=
  labelHpke ++ idKem cs.dh cs.kemHash ++ idKdf cs.hash ++ idAead cs.aead

/-- HACL*'s `labeled_extract`. -/
def labeledExtract (H : Bytes → Bytes) (B : Nat) (suiteId salt label ikm : Bytes) : Bytes :=
  rind.hacl.extract H B salt (version ++ suiteId ++ label ++ ikm)

/-- HACL*'s `nat_to_bytes_be`, specialized independently for HPKE lengths. -/
def natToBytesBe (len n : Nat) : Bytes :=
  (List.range len).reverse.map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- HACL*'s `labeled_expand`. -/
def labeledExpand (H : Bytes → Bytes) (B hashLen : Nat)
    (suiteId prk label info : Bytes) (len : Nat) : Bytes :=
  rind.hacl.expand H B hashLen prk
    (natToBytesBe 2 len ++ version ++ suiteId ++ label ++ info) len

/-- HACL*'s `extract_and_expand`. -/
def extractAndExpand (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (dh kemContext : Bytes) (kemKeyLen : Nat) : Bytes :=
  let eaePrk := labeledExtract H B (suiteIdKem cs) [] labelEaePrk dh
  labeledExpand H B hashLen (suiteIdKem cs) eaePrk labelSharedSecret kemContext kemKeyLen

/-! ## The KEM -/

/-- `Spec.Agile.DH.dh`. -/
noncomputable def dh (a : Dh) (s p : Bytes) : Option Bytes :=
  match a with
  | .curve25519 =>
    let output := rind.hacl.curve25519.scalarmult s p
    let isValid := !(rind.hacl.lbytesEq (rind.hacl.create 32 (rind.hacl.u8 0)) output)
    if isValid then some output else none
  | .p256 => rind.spec.hacl.ecdh p s

/-- `Spec.Agile.DH.secret_to_public`. -/
noncomputable def secretToPublic (a : Dh) (kpriv : Bytes) : Option Bytes :=
  match a with
  | .curve25519 => some (rind.hacl.curve25519.secretToPublic kpriv)
  | .p256 => rind.spec.hacl.secretToPublic kpriv

/-- HACL*'s `size_dh_key`. -/
def sizeDhKey (cs : CipherSuite) : Nat :=
  match cs.dh with
  | .curve25519 => 32
  | .p256 => 32

/-- HACL*'s `deserialize_public_key`. It drops P-256's first byte unread. -/
def deserializePublicKey (cs : CipherSuite) (pk : Bytes) : Bytes :=
  match cs.dh with
  | .curve25519 => pk
  | .p256 => rind.hacl.sub pk 1 64

/-- HACL*'s `serialize_public_key`. -/
def serializePublicKey (cs : CipherSuite) (pk : Bytes) : Bytes :=
  match cs.dh with
  | .curve25519 => pk
  | .p256 => rind.hacl.create 1 (rind.hacl.u8 4) ++ pk

/-- HACL*'s `dkp_nist_p`. It compares the candidate with the field's prime, and
`secret_to_public` then refuses one between the group's order and the prime. -/
noncomputable def dkpNistP (H : Bytes → Bytes) (B hashLen : Nat) (cs : CipherSuite)
    (dkpPrk : Bytes) (counter : BitVec 8) : Option (Bytes × Bytes) :=
  let counterbyte := rind.hacl.natToIntseqBe 1 counter.toNat
  let bytes := labeledExpand H B hashLen (suiteIdKem cs) dkpPrk labelCandidate counterbyte (sizeDhKey cs)
  let bytes := rind.hacl.map2 (· &&& ·) bytes (rind.hacl.create (sizeDhKey cs) (rind.hacl.u8 255))
  let sk := rind.hacl.natFromIntseqBe bytes
  if sk = 0 ∨ sk ≥ rind.spec.hacl.prime then
    if counter.toNat = 255 then none
    else dkpNistP H B hashLen cs dkpPrk (counter + rind.hacl.u8 1)
  else
    match secretToPublic cs.dh bytes with
    | some pk => some (bytes, serializePublicKey cs pk)
    | none =>
      if counter.toNat = 255 then none
      else dkpNistP H B hashLen cs dkpPrk (counter + rind.hacl.u8 1)
termination_by 255 - counter.toNat
decreasing_by all_goals simp only [rind.hacl.u8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- HACL*'s `derive_key_pair`. -/
noncomputable def deriveKeyPair (H : Bytes → Bytes) (B hashLen : Nat) (cs : CipherSuite)
    (ikm : Bytes) : Option (Bytes × Bytes) :=
  match cs.dh with
  | .curve25519 =>
    let dkpPrk := labeledExtract H B (suiteIdKem cs) [] labelDkpPrk ikm
    let sk := labeledExpand H B hashLen (suiteIdKem cs) dkpPrk labelSk [] (sizeDhKey cs)
    match secretToPublic cs.dh sk with
    | some pk => some (sk, serializePublicKey cs pk)
    | none => none
  | .p256 =>
    let dkpPrk := labeledExtract H B (suiteIdKem cs) [] labelDkpPrk ikm
    dkpNistP H B hashLen cs dkpPrk (rind.hacl.u8 0)

/-- HACL*'s `prepare_dh`. -/
def prepareDh (cs : CipherSuite) (dh : Bytes) : Bytes :=
  match cs.dh with
  | .curve25519 => serializePublicKey cs dh
  | .p256 => rind.hacl.sub dh 0 32

/-- HACL*'s `encap`, whose `size_kem_key` is `hashLen`. -/
noncomputable def encap (H : Bytes → Bytes) (B hashLen : Nat) (cs : CipherSuite)
    (skE pkR : Bytes) : Option (Bytes × Bytes) :=
  match secretToPublic cs.dh skE with
  | none => none
  | some pkE =>
    let enc := serializePublicKey cs pkE
    match dh cs.dh skE pkR with
    | none => none
    | some dh =>
      let pkRm := serializePublicKey cs pkR
      let kemContext := enc ++ pkRm
      let dhm := prepareDh cs dh
      let sharedSecret := extractAndExpand H B hashLen cs dhm kemContext hashLen
      some (sharedSecret, enc)

/-- HACL*'s `decap`. -/
noncomputable def decap (H : Bytes → Bytes) (B hashLen : Nat) (cs : CipherSuite)
    (enc skR : Bytes) : Option Bytes :=
  let pkE := deserializePublicKey cs enc
  match dh cs.dh skR pkE with
  | none => none
  | some dh =>
    match secretToPublic cs.dh skR with
    | none => none
    | some pkR =>
      let pkRm := serializePublicKey cs pkR
      let kemContext := enc ++ pkRm
      let dhm := prepareDh cs dh
      let sharedSecret := extractAndExpand H B hashLen cs dhm kemContext hashLen
      some sharedSecret

/-! ## The key schedule -/

/-- HACL*'s `build_context` for a mode and its two hashes. -/
def buildContext (mode pskIdHash infoHash : Bytes) : Bytes :=
  mode ++ pskIdHash ++ infoHash

/-- HACL*'s base-mode `key_schedule_core`. -/
def keyScheduleCore (H : Bytes → Bytes) (B hashLen : Nat)
    (suiteId sharedSecret info : Bytes) : Bytes × Bytes × Bytes :=
  let pskIdHash := labeledExtract H B suiteId [] labelPskIdHash []
  let infoHash := labeledExtract H B suiteId [] labelInfoHash info
  let context := buildContext [0] pskIdHash infoHash
  let secret := labeledExtract H B suiteId sharedSecret labelSecret []
  let exporterSecret := labeledExpand H B hashLen suiteId secret labelExp context hashLen
  (context, exporterSecret, secret)

/-- HACL*'s base-mode key and nonce derivation. -/
def keySchedule (H : Bytes → Bytes) (B hashLen : Nat)
    (suiteId sharedSecret info : Bytes) (keyLen nonceLen : Nat) : Bytes × Bytes × Bytes :=
  let (context, exporterSecret, secret) := keyScheduleCore H B hashLen suiteId sharedSecret info
  (labeledExpand H B hashLen suiteId secret labelKey context keyLen,
    labeledExpand H B hashLen suiteId secret labelBaseNonce context nonceLen,
    exporterSecret)

/-- HACL*'s encryption context, including the initial sequence number. -/
abbrev EncryptionContext := Bytes × Bytes × Nat × Bytes

def keyLength : Aead → Nat
  | .aes128Gcm => 16
  | .aes256Gcm => 32
  | .chacha20Poly1305 => 32
  | .exportOnly => 0

def nonceLength : Aead → Nat
  | .aes128Gcm | .aes256Gcm | .chacha20Poly1305 => 12
  | .exportOnly => 0

def keyScheduleEnd (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (suiteId sharedSecret info : Bytes) : EncryptionContext :=
  let (context, exporterSecret, secret) := keyScheduleCore H B hashLen suiteId sharedSecret info
  match cs.aead with
  | .exportOnly => ([], [], 0, exporterSecret)
  | _ =>
      (labeledExpand H B hashLen suiteId secret labelKey context (keyLength cs.aead),
       labeledExpand H B hashLen suiteId secret labelBaseNonce context (nonceLength cs.aead),
       0, exporterSecret)

/-- HACL*'s base-mode `key_schedule`, under the ciphersuite's own identifier. -/
def keyScheduleBase (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (sharedSecret info : Bytes) : EncryptionContext :=
  keyScheduleEnd H B hashLen cs (suiteIdHpke cs) sharedSecret info

/-- HACL*'s `context_export`. -/
def contextExport (H : Bytes → Bytes) (B hashLen : Nat)
    (suiteId exporterSecret exporterContext : Bytes) (len : Nat) : Bytes :=
  labeledExpand H B hashLen suiteId exporterSecret labelSec exporterContext len

/-- HACL*'s `context_compute_nonce`, specialized to the 12-byte nonce suites Rind ships. -/
def contextComputeNonce (base : Bytes) (seq : Nat) : Bytes :=
  (natToBytesBe 12 seq).zipWith (· ^^^ ·) base

/-! ## Base-mode setup

The KEM's functions take HACL*'s `kem_hash`, `KH` with block `KB` and
`kemHashLen` bytes, and the key schedule's take the KDF's, `H`. -/

/-- HACL*'s `setupBaseS`. -/
noncomputable def setupBaseS (KH : Bytes → Bytes) (KB kemHashLen : Nat) (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (skE pkR info : Bytes) : Option (Bytes × EncryptionContext) :=
  match encap KH KB kemHashLen cs skE pkR with
  | none => none
  | some (sharedSecret, enc) =>
    let encCtx := keyScheduleBase H B hashLen cs sharedSecret info
    some (enc, encCtx)

/-- HACL*'s `setupBaseR`. -/
noncomputable def setupBaseR (KH : Bytes → Bytes) (KB kemHashLen : Nat) (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (enc skR info : Bytes) : Option EncryptionContext :=
  let pkR := secretToPublic cs.dh skR
  let sharedSecret := decap KH KB kemHashLen cs enc skR
  match pkR, sharedSecret with
  | some _, some sharedSecret => some (keyScheduleBase H B hashLen cs sharedSecret info)
  | _, _ => none

/-! ## The ciphersuites of `Rind.Exec.HpkeSpec`

`Dhkem256`, `KdfId` and `AeadId` name exactly HACL*'s valid ciphersuites. -/

open rind.spec.hpke (Dhkem256 KdfId AeadId hmacSha256)

/-- The ciphersuite of three identifiers. -/
def suite (kem : Dhkem256) (kdf : KdfId) (aead : AeadId) : CipherSuite where
  dh := match kem with | .p256 => .p256 | .x25519 => .curve25519
  kemHash := .sha256
  aead := match aead with
    | .aes128Gcm => .aes128Gcm | .aes256Gcm => .aes256Gcm
    | .chacha20Poly1305 => .chacha20Poly1305 | .exportOnly => .exportOnly
  hash := match kdf with
    | .hkdfSha256 => .sha256 | .hkdfSha384 => .sha384 | .hkdfSha512 => .sha512

/-- HACL*'s hash of `kem_hash` in every ciphersuite it takes. -/
def kemSha256 : Bytes → Bytes := rind.spec.hacl.sha256Hash

namespace correspondence

 theorem version_eq : version = rind.spec.hpke.version := by decide
 theorem labelEaePrk_eq : labelEaePrk = rind.spec.hpke.labelEaePrk := by decide
 theorem labelKem_eq : labelKem = rind.spec.hpke.labelKem := by decide
 theorem labelHpke_eq : labelHpke = rind.spec.hpke.labelHpke := by decide
 theorem labelSharedSecret_eq : labelSharedSecret = rind.spec.hpke.labelSharedSecret := by decide
 theorem labelPskIdHash_eq : labelPskIdHash = rind.spec.hpke.labelPskIdHash := by decide
 theorem labelInfoHash_eq : labelInfoHash = rind.spec.hpke.labelInfoHash := by decide
 theorem labelSecret_eq : labelSecret = rind.spec.hpke.labelSecret := by decide
 theorem labelKey_eq : labelKey = rind.spec.hpke.labelKey := by decide
 theorem labelBaseNonce_eq : labelBaseNonce = rind.spec.hpke.labelBaseNonce := by decide
 theorem labelExp_eq : labelExp = rind.spec.hpke.labelExp := by decide
 theorem labelSec_eq : labelSec = rind.spec.hpke.labelSec := by decide

theorem suiteIdKem_eq (cs : CipherSuite) (hvalid : validHaclCipherSuite cs) :
    suiteIdKem cs = rind.spec.hpke.kemSuiteId (
      match cs.dh with | .p256 => 16 | .curve25519 => 32) := by
  cases cs with
  | mk dh kemHash aead hash =>
    cases dh <;> cases kemHash <;> simp [suiteIdKem, rind.spec.hpke.kemSuiteId,
      labelKem_eq, idKem, validHaclCipherSuite, validKem] at hvalid ⊢ <;> norm_num [rind.spec.hpke.i2osp2, BitVec.toBEBytes, BitVec.toLEBytes, List.range_succ]

theorem suiteIdHpke_eq (cs : CipherSuite) (hvalid : validHaclCipherSuite cs) :
    suiteIdHpke cs = rind.spec.hpke.hpkeSuiteId
      (match cs.dh with | .p256 => 16 | .curve25519 => 32)
      (match cs.hash with | .sha256 => 1 | .sha384 => 2 | .sha512 => 3)
      (match cs.aead with | .aes128Gcm => 1 | .aes256Gcm => 2 | .chacha20Poly1305 => 3 | .exportOnly => 255*256+255) := by
  cases cs with
  | mk dh kemHash aead hash =>
    cases dh <;> cases kemHash <;> cases aead <;> cases hash <;>
      simp [suiteIdHpke, rind.spec.hpke.hpkeSuiteId, labelHpke_eq,
        idKem, idKdf, idAead, validHaclCipherSuite, validKem, validAead, validHash] at hvalid ⊢ <;> norm_num [rind.spec.hpke.i2osp2, BitVec.toBEBytes, BitVec.toLEBytes, List.range_succ]

/-- HACL* and Rind labeled extraction compute the same bytes. -/
theorem labeledExtract_eq (H : Bytes → Bytes) (B : Nat)
    (suiteId salt label ikm : Bytes) :
    labeledExtract H B suiteId salt label ikm =
      rind.spec.hpke.labeledExtract (rind.spec.hmac H B) suiteId salt label ikm := by
  unfold labeledExtract rind.spec.hpke.labeledExtract
  rw [rind.hacl.correspondence.extract_eq]
  simp [version_eq]


theorem natToBytesBe_two_eq (n : Nat) :
    natToBytesBe 2 n = rind.spec.hpke.i2osp2 n := by
  rw [natToBytesBe, rind.spec.hpke.i2osp2, rind.exec.bytesBE_eq, rind.spec.toBEBytes_eq 2 rfl]
  simp [List.range_succ, BitVec.toNat_ofNat]
  constructor <;> apply BitVec.eq_of_toNat_eq
  all_goals simp
  omega

/-- HACL* and Rind labeled expansion compute the same bytes. -/
theorem labeledExpand_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (suiteId prk label info : Bytes) (len : Nat) :
    labeledExpand H B hashLen suiteId prk label info len =
      rind.spec.hpke.labeledExpand (rind.spec.hmac H B) hashLen suiteId prk label info len := by
  unfold labeledExpand rind.spec.hpke.labeledExpand
  rw [rind.hacl.correspondence.expand_eq H B hashLen hH]
  rw [natToBytesBe_two_eq, version_eq]



/-- HACL*'s base-mode context and secret agree with Rind's definitions. -/
theorem keyScheduleCore_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (suiteId sharedSecret info : Bytes) :
    keyScheduleCore H B hashLen suiteId sharedSecret info =
      (rind.spec.hpke.keyScheduleContext (rind.spec.hmac H B) suiteId info,
       rind.spec.hpke.scheduleExporterSecret (rind.spec.hmac H B) hashLen suiteId sharedSecret info,
       rind.spec.hpke.keyScheduleSecret (rind.spec.hmac H B) suiteId sharedSecret) := by
  simp only [keyScheduleCore, buildContext, rind.spec.hpke.keyScheduleContext,
    rind.spec.hpke.scheduleExporterSecret, rind.spec.hpke.keyScheduleSecret]
  rw [labeledExtract_eq, labeledExtract_eq, labeledExtract_eq]
  rw [labeledExpand_eq H B hashLen hH]
  rw [labelPskIdHash_eq, labelInfoHash_eq, labelSecret_eq, labelExp_eq]

/-- HACL*'s base-mode key, nonce, and exporter secret agree with Rind's. -/
theorem keySchedule_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (suiteId sharedSecret info : Bytes)
    (keyLen nonceLen : Nat) :
    keySchedule H B hashLen suiteId sharedSecret info keyLen nonceLen =
      (rind.spec.hpke.scheduleKey (rind.spec.hmac H B) hashLen suiteId sharedSecret info keyLen,
       rind.spec.hpke.scheduleBaseNonce (rind.spec.hmac H B) hashLen suiteId sharedSecret info nonceLen,
       rind.spec.hpke.scheduleExporterSecret (rind.spec.hmac H B) hashLen suiteId sharedSecret info) := by
  simp only [keySchedule, rind.spec.hpke.scheduleKey, rind.spec.hpke.scheduleBaseNonce,
    rind.spec.hpke.scheduleExporterSecret]
  rw [keyScheduleCore_eq H B hashLen hH suiteId sharedSecret info]
  simp only [rind.spec.hpke.scheduleExporterSecret]
  rw [labeledExpand_eq H B hashLen hH, labeledExpand_eq H B hashLen hH]
  rw [labelKey_eq, labelBaseNonce_eq]

/-- HACL*'s ciphersuite form of ExtractAndExpand agrees with Rind. -/
theorem extractAndExpand_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (cs : CipherSuite)
    (hvalid : validHaclCipherSuite cs) (dh kemContext : Bytes) (kemKeyLen : Nat)
    (hLen : kemKeyLen = hashLen) :
    extractAndExpand H B hashLen cs dh kemContext kemKeyLen =
      rind.spec.hpke.extractAndExpand (rind.spec.hmac H B) hashLen
        (match cs.dh with | .p256 => 16 | .curve25519 => 32) dh kemContext := by
  subst kemKeyLen
  simp only [extractAndExpand, rind.spec.hpke.extractAndExpand]
  rw [labeledExtract_eq, labeledExpand_eq H B hashLen hH]
  rw [suiteIdKem_eq cs hvalid, labelEaePrk_eq, labelSharedSecret_eq]

/-- The complete HACL* base-mode context agrees with Rind's schedule. -/
theorem keyScheduleEnd_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (cs : CipherSuite)
    (suiteId : Bytes) (sharedSecret info : Bytes) :
    keyScheduleEnd H B hashLen cs suiteId sharedSecret info =
      (if cs.aead = .exportOnly then ([], [], 0,
        rind.spec.hpke.scheduleExporterSecret (rind.spec.hmac H B) hashLen suiteId sharedSecret info)
       else (rind.spec.hpke.scheduleKey (rind.spec.hmac H B) hashLen suiteId sharedSecret info (keyLength cs.aead),
             rind.spec.hpke.scheduleBaseNonce (rind.spec.hmac H B) hashLen suiteId sharedSecret info (nonceLength cs.aead),
             0, rind.spec.hpke.scheduleExporterSecret (rind.spec.hmac H B) hashLen suiteId sharedSecret info)) := by
  unfold keyScheduleEnd
  rw [keyScheduleCore_eq H B hashLen hH suiteId sharedSecret info]
  cases cs with
  | mk dh kemHash aead hash =>
    cases aead <;> simp [rind.spec.hpke.scheduleKey, rind.spec.hpke.scheduleBaseNonce,
      rind.spec.hpke.scheduleExporterSecret, keyLength, nonceLength,
      labeledExpand_eq H B hashLen hH, labelKey_eq, labelBaseNonce_eq]

/-- HACL*'s `context_export` agrees with Rind's `Export`. -/
theorem contextExport_eq (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (suiteId : Bytes)
    (exporterSecret exporterContext : Bytes) (len : Nat) :
    contextExport H B hashLen suiteId exporterSecret exporterContext len =
      rind.spec.hpke.secretExport (rind.spec.hmac H B) hashLen suiteId
        exporterSecret exporterContext len := by
  unfold contextExport rind.spec.hpke.secretExport
  rw [labelSec_eq]
  exact labeledExpand_eq H B hashLen hH suiteId exporterSecret labelSec exporterContext len

/-- HACL*'s nonce construction agrees with RFC 9180's twelve-byte construction. -/
theorem contextComputeNonce_eq (base : Bytes) (seq : BitVec 64)
    (hbase : base.length = 12) :
    contextComputeNonce base seq.toNat = rind.spec.hpke.computeNonce base seq := by
  unfold contextComputeNonce rind.spec.hpke.computeNonce
  have hseq : seq.toNat < 256 ^ 8 := by
    have := seq.isLt
    norm_num [pow_succ] at *
    omega
  have hbytes : natToBytesBe 12 seq.toNat =
      List.replicate 4 0 ++ seq.toBEBytes := by
    rw [natToBytesBe, rind.spec.toBEBytes_eq 8 rfl seq]
    simp [List.range_succ]
    repeat' first | constructor | apply BitVec.eq_of_toNat_eq
    all_goals (norm_num [pow_succ] at *; omega)
  rw [hbytes]
  simp only [rind.exec.bytesBE_eq]
  apply List.ext_getElem
  · simp [hbase]
  · intro i hi hi'
    simp only [List.length_zipWith] at hi'
    rw [List.getElem_zipWith, List.getElem_zipWith]
    simpa [List.getElem_append] using (BitVec.xor_comm
      ((List.replicate 4 0 ++ seq.toBEBytes)[i]) (base[i]))


theorem suite_valid (kem : Dhkem256) (kdf : KdfId) (aead : AeadId) :
    validHaclCipherSuite (suite kem kdf aead) = true := by
  cases kem <;> cases kdf <;> cases aead <;> rfl

/-- Every ciphersuite HACL* takes is one of these. -/
theorem suite_surjective (cs : CipherSuite) (h : validHaclCipherSuite cs = true) :
    ∃ kem kdf aead, cs = suite kem kdf aead := by
  obtain ⟨dh, kemHash, aead, hash⟩ := cs
  cases kemHash
  case sha256 =>
    refine ⟨match dh with | .p256 => .p256 | .curve25519 => .x25519,
      match hash with | .sha256 => .hkdfSha256 | .sha384 => .hkdfSha384 | .sha512 => .hkdfSha512,
      match aead with
      | .aes128Gcm => .aes128Gcm | .aes256Gcm => .aes256Gcm
      | .chacha20Poly1305 => .chacha20Poly1305 | .exportOnly => .exportOnly, ?_⟩
    cases dh <;> cases aead <;> cases hash <;> rfl
  all_goals cases dh <;> simp [validHaclCipherSuite, validKem] at h

variable (kem : Dhkem256) (kdf : KdfId) (aead : AeadId)

/-- HACL* reads nothing of a P-256 key's first byte, which SEC 1 and RFC 9180 say
is a 4, though `extract_and_expand` still hashes it. -/
theorem deserialize_tag (t t' : BitVec 8) (xy : Bytes) :
    deserializePublicKey (suite .p256 kdf aead) (t :: xy) =
      deserializePublicKey (suite .p256 kdf aead) (t' :: xy) := rfl

theorem dhkem_suiteId : suiteIdKem (suite kem kdf aead) = kem.suiteId := by
  rw [suiteIdKem_eq _ (suite_valid kem kdf aead)]
  cases kem <;> rfl

theorem dhkem_scheduleSuiteId : suiteIdHpke (suite kem kdf aead) = kem.scheduleSuiteId kdf aead := by
  rw [suiteIdHpke_eq _ (suite_valid kem kdf aead)]
  cases kem <;> cases kdf <;> cases aead <;> rfl

theorem kemSha256_eq : kemSha256 = rind.spec.sha256.hash := (funext rind.spec.hacl.sha256_eq).symm

theorem kemSha256_length (x : Bytes) : (kemSha256 x).length = 32 := by
  rw [kemSha256_eq, rind.spec.sha256_hash_length]

theorem hmac_kemSha256 : rind.spec.hmac kemSha256 64 = hmacSha256 := by rw [kemSha256_eq]; rfl

/-- `Dhkem256.extractAndExpand` is HACL*'s `extract_and_expand`. -/
theorem dhkem_extractAndExpand (dh kemContext : Bytes) :
    extractAndExpand kemSha256 64 32 (suite kem kdf aead) dh kemContext 32 =
      kem.extractAndExpand dh kemContext := by
  simp only [extractAndExpand]
  rw [labeledExtract_eq, labeledExpand_eq _ _ _ kemSha256_length, dhkem_suiteId, hmac_kemSha256,
    labelEaePrk_eq, labelSharedSecret_eq]
  rfl

/-- `setupBaseR` refuses what `decap` does: `decap` derives the public key too. -/
theorem setupBaseR_eq (KH : Bytes → Bytes) (KB kemHashLen : Nat) (H : Bytes → Bytes) (B hashLen : Nat)
    (cs : CipherSuite) (enc skR info : Bytes) :
    setupBaseR KH KB kemHashLen H B hashLen cs enc skR info =
      (decap KH KB kemHashLen cs enc skR).map fun ss => keyScheduleBase H B hashLen cs ss info := by
  unfold setupBaseR decap
  dsimp only
  cases dh cs.dh skR (deserializePublicKey cs enc) <;> cases secretToPublic cs.dh skR <;> rfl

/-- `scalarValue` is HACL*'s `nat_from_intseq_be`. -/
theorem scalarValue_eq (sk : Bytes) : rind.spec.hpke.scalarValue sk = rind.hacl.natFromIntseqBe sk := by
  induction sk using List.reverseRecOn with
  | nil => rw [rind.hacl.natFromIntseqBe]; rfl
  | append_singleton l x ih =>
    rw [rind.spec.hacl.natFromIntseqBe_snoc, ← ih, rind.spec.hpke.scalarValue, List.foldl_append,
      ← rind.spec.hpke.scalarValue]
    simp [Nat.add_comm]

/-- `secret_to_public` gives a P-256 key for exactly the scalars in [1, n). -/
theorem secretToPublic_isSome (sk : Bytes) :
    (secretToPublic .p256 sk).isSome ↔
      0 < rind.hacl.natFromIntseqBe sk ∧ rind.hacl.natFromIntseqBe sk < rind.spec.n256 := by
  simp only [secretToPublic, rind.spec.hacl.secretToPublic, rind.spec.hacl.constants_eq.2.1]
  split <;> simp_all

/-- The mask 0xff that `dkp_nist_p` applies for P-256 changes nothing. -/
theorem mask_eq (b : Bytes) (n : Nat) (h : b.length = n) :
    rind.hacl.map2 (· &&& ·) b (rind.hacl.create n (rind.hacl.u8 255)) = b := by
  subst h
  rw [rind.hacl.map2, rind.spec.rsa.hacl_createi]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have h : (rind.hacl.u8 255) = BitVec.allOnes 8 := by decide
    simp [rind.hacl.index, rind.hacl.create, h, List.getD_eq_getElem?_getD, hi']
    exact BitVec.and_allOnes

/-- One attempt of `Dhkem256.deriveScalar` for P-256. -/
def attempt (prk : Bytes) (i : Nat) : Option Bytes :=
  let sk := rind.spec.hpke.labeledExpand hmacSha256 32 Dhkem256.p256.suiteId prk
    (rind.spec.hpke.ascii ['c','a','n','d','i','d','a','t','e']) [BitVec.ofNat 8 i] 32
  if 0 < rind.spec.hpke.scalarValue sk ∧ rind.spec.hpke.scalarValue sk < rind.spec.n256 then some sk else none

theorem hkdfExpand_length (prk info : Bytes) :
    (rind.spec.hkdfExpand hmacSha256 32 prk info 32).length = 32 := by
  simp [rind.spec.hkdfExpand, hmacSha256, rind.spec.hmac, rind.spec.sha256_hash_length]

theorem labeledExpand_length (prk label info : Bytes) :
    (rind.spec.hpke.labeledExpand hmacSha256 32 Dhkem256.p256.suiteId prk label info 32).length = 32 :=
  hkdfExpand_length _ _

/-- A secret key with the public key HACL* derives from it. -/
noncomputable def withPublic (cs : CipherSuite) (sk : Bytes) : Option (Bytes × Bytes) :=
  (secretToPublic cs.dh sk).map fun pk => (sk, serializePublicKey cs pk)

/-- `dkp_nist_p` from `counter` is the first accepted attempt from there. -/
theorem dkpNistP_eq (prk : Bytes) : ∀ n i, i + n = 256 → 0 < n →
    dkpNistP kemSha256 64 32 (suite .p256 kdf aead) prk (BitVec.ofNat 8 i) =
      ((List.range' i n).findSome? (attempt prk)).bind (withPublic (suite .p256 kdf aead))
  | 0, _, _, h => absurd h (by decide)
  | n + 1, i, hi, _ => by
    have hc : (BitVec.ofNat 8 i).toNat = i := by simp; omega
    have hsk : rind.hacl.map2 (· &&& ·)
        (labeledExpand kemSha256 64 32 (suiteIdKem (suite .p256 kdf aead)) prk labelCandidate
          (rind.hacl.natToIntseqBe 1 (BitVec.ofNat 8 i).toNat) 32)
        (rind.hacl.create 32 (rind.hacl.u8 255)) =
        rind.spec.hpke.labeledExpand hmacSha256 32 Dhkem256.p256.suiteId prk
          (rind.spec.hpke.ascii ['c','a','n','d','i','d','a','t','e']) [BitVec.ofNat 8 i] 32 := by
      rw [labeledExpand_eq _ _ _ kemSha256_length, dhkem_suiteId, hmac_kemSha256]
      rw [show labelCandidate = rind.spec.hpke.ascii ['c','a','n','d','i','d','a','t','e'] by decide]
      rw [mask_eq _ _ (labeledExpand_length _ _ _), hc]
      congr 1
      simp only [rind.hacl.natToIntseqBe, rind.hacl.create, List.replicate_one, List.nil_append, rind.hacl.u8]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    rw [dkpNistP, List.range'_succ, List.findSome?_cons]
    simp only [show sizeDhKey (suite .p256 kdf aead) = 32 from rfl, hsk, attempt, scalarValue_eq]
    generalize rind.spec.hpke.labeledExpand hmacSha256 32 Dhkem256.p256.suiteId prk
      (rind.spec.hpke.ascii ['c','a','n','d','i','d','a','t','e']) [BitVec.ofNat 8 i] 32 = sk
    have hs := secretToPublic_isSome sk
    have hlt : rind.spec.n256 < rind.spec.hacl.prime := by
      rw [rind.spec.hacl.constants_eq.1]; decide
    have hnext : (if (BitVec.ofNat 8 i).toNat = 255 then none
        else dkpNistP kemSha256 64 32 (suite .p256 kdf aead) prk (BitVec.ofNat 8 i + rind.hacl.u8 1)) =
        ((List.range' (i + 1) n).findSome? (attempt prk)).bind (withPublic (suite .p256 kdf aead)) := by
      rw [hc]
      split
      · obtain rfl : n = 0 := by omega
        rfl
      · rw [show BitVec.ofNat 8 i + rind.hacl.u8 1 = BitVec.ofNat 8 (i + 1) from (BitVec.ofNat_add ..).symm]
        exact dkpNistP_eq prk n (i + 1) (by omega) (by omega)
    rw [hnext, show (suite .p256 kdf aead).dh = .p256 from rfl]
    by_cases hr : 0 < rind.hacl.natFromIntseqBe sk ∧ rind.hacl.natFromIntseqBe sk < rind.spec.n256
    · obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp (hs.mpr hr)
      rw [ite_eq_right (by omega), hpk]
      simp [hr, withPublic, show (suite .p256 kdf aead).dh = .p256 from rfl, hpk]
    · have hpk : secretToPublic .p256 sk = none := by
        rw [← Option.not_isSome_iff_eq_none, hs]; exact hr
      simp only [hpk, ite_self, hr, ↓reduceIte]

/-- HACL*'s `derive_key_pair` gives the scalar of `Dhkem256.deriveScalar` and
its public key, and fails exactly when that does. -/
theorem dhkem_deriveKeyPair (ikm : Bytes) :
    deriveKeyPair kemSha256 64 32 (suite kem kdf aead) ikm =
      (kem.deriveScalar ikm).bind (withPublic (suite kem kdf aead)) := by
  have hprk : labeledExtract kemSha256 64 (suiteIdKem (suite kem kdf aead)) [] labelDkpPrk ikm =
      rind.spec.hpke.labeledExtract hmacSha256 kem.suiteId []
        (rind.spec.hpke.ascii ['d','k','p','_','p','r','k']) ikm := by
    rw [labeledExtract_eq, dhkem_suiteId, hmac_kemSha256]; rfl
  cases kem with
  | p256 =>
    simp only [deriveKeyPair, show (suite .p256 kdf aead).dh = .p256 from rfl, hprk]
    rw [show rind.hacl.u8 0 = BitVec.ofNat 8 0 from rfl, dkpNistP_eq _ _ _ 256 0 rfl (by decide),
      ← List.range_eq_range']
    rfl
  | x25519 =>
    simp only [deriveKeyPair, show (suite .x25519 kdf aead).dh = .curve25519 from rfl, hprk]
    rw [labeledExpand_eq _ _ _ kemSha256_length, dhkem_suiteId, hmac_kemSha256]
    rfl

theorem deriveScalar_public {ikm sk : Bytes} (h : kem.deriveScalar ikm = some sk) :
    (withPublic (suite kem kdf aead) sk).isSome := by
  cases kem with
  | x25519 => rfl
  | p256 =>
    obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
    simp only [scalarValue_eq] at hi
    split at hi
    · rename_i hr
      cases hi
      simpa [withPublic, show (suite .p256 kdf aead).dh = .p256 from rfl] using (secretToPublic_isSome _).mpr hr
    · cases hi

/-- The secret key alone: HACL*'s and rind's agree, failures included. -/
theorem dhkem_deriveScalar (ikm : Bytes) :
    (deriveKeyPair kemSha256 64 32 (suite kem kdf aead) ikm).map Prod.fst = kem.deriveScalar ikm := by
  rw [dhkem_deriveKeyPair]
  cases h : kem.deriveScalar ikm with
  | none => rfl
  | some sk =>
    obtain ⟨⟨sk', pk⟩, hp⟩ := Option.isSome_iff_exists.mp (deriveScalar_public kem kdf aead h)
    have : sk' = sk := by
      simp only [withPublic, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, h, _⟩ := hp
      exact h.symm
    rw [Option.bind_some, hp, this]; rfl

/-- HACL*'s export-only `key_schedule`: no key, no nonce, and the exporter
secret under rind's suite identifier with AEAD 0xffff. -/
theorem exportOnly_keySchedule (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (sharedSecret info : Bytes) :
    keyScheduleBase H B hashLen (suite kem kdf .exportOnly) sharedSecret info =
      ([], [], 0, rind.spec.hpke.scheduleExporterSecret (rind.spec.hmac H B) hashLen
        (kem.scheduleSuiteId kdf .exportOnly) sharedSecret info) := by
  rw [keyScheduleBase, keyScheduleEnd_eq H B hashLen hH, dhkem_scheduleSuiteId]
  rfl

/-- HACL*'s `context_export` under the ciphersuite's own identifier. -/
theorem suite_contextExport (H : Bytes → Bytes) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (exporterSecret exporterContext : Bytes) (len : Nat) :
    contextExport H B hashLen (suiteIdHpke (suite kem kdf aead)) exporterSecret exporterContext len =
      rind.spec.hpke.secretExport (rind.spec.hmac H B) hashLen (kem.scheduleSuiteId kdf aead)
        exporterSecret exporterContext len := by
  rw [contextExport_eq H B hashLen hH, dhkem_scheduleSuiteId]

/-! ## The general definitions at the same identifiers -/

theorem kemSuiteId_dhkem : rind.spec.hpke.kemSuiteId kem.id = kem.suiteId := rfl

theorem hpkeSuiteId_dhkem :
    rind.spec.hpke.hpkeSuiteId kem.id kdf.id aead.id = kem.scheduleSuiteId kdf aead := rfl

theorem extractAndExpand_dhkem (dh kemContext : Bytes) :
    rind.spec.hpke.extractAndExpand hmacSha256 32 kem.id dh kemContext =
      kem.extractAndExpand dh kemContext := rfl

theorem deriveNist_p256 (ikm : Bytes) :
    rind.spec.hpke.deriveNist hmacSha256 32 16 32 rind.spec.n256 ikm = Dhkem256.p256.deriveScalar ikm := rfl

theorem deriveX25519_x25519 (ikm : Bytes) :
    some (rind.spec.hpke.deriveX25519 hmacSha256 ikm) = Dhkem256.x25519.deriveScalar ikm := rfl

end correspondence
end rind.haclHpke
