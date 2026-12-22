-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.HaclHmacHkdf
public import Rind.HpkeSpec
public import Rind.Bytes
@[expose] public section

/-!
# HACL*'s agile HPKE specification

A direct semantic transliteration of HACL* commit
`f557259007db9933442dde10aa995c1b00bd3446`'s
`specs/Spec.Agile.HPKE.fst` and its interface `specs/Spec.Agile.HPKE.fsti`. HACL*'s ciphersuite is represented by the
parameters that its specification inspects. Its exact valid KEM domain is DHKEM(P-256, HKDF-SHA256) and DHKEM(X25519, HKDF-SHA256). Refinement predicates and the
DHKEM and AEAD operations are outside this key-schedule boundary.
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

/-- HACL*'s `context_export`. -/
def contextExport (H : Bytes → Bytes) (B hashLen : Nat)
    (suiteId exporterSecret exporterContext : Bytes) (len : Nat) : Bytes :=
  labeledExpand H B hashLen suiteId exporterSecret labelSec exporterContext len

/-- HACL*'s `context_compute_nonce`, specialized to the 12-byte nonce suites Rind ships. -/
def contextComputeNonce (base : Bytes) (seq : Nat) : Bytes :=
  (natToBytesBe 12 seq).zipWith (· ^^^ ·) base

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
  simp only [Prod.fst, Prod.snd, rind.spec.hpke.scheduleExporterSecret]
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


end correspondence
end rind.haclHpke
