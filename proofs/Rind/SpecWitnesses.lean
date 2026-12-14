module
public import Rind.HypothesisWitness
public import Rind.Der.EcdsaSig
public import Rind.Der.Keys
public import Rind.Der.PanicFree
public import Rind.RistrettoCodec
@[expose] public section

open Aeneas.Std rind.spec

namespace rind.witness

theorem derToFixed : hypotheses_of% rind.der.der_to_fixed_correct :=
  ⟨(Array.repeat 0#usize 0#u8).to_slice, (Array.repeat 64#usize 0#u8).to_slice,
    32, by decide, by decide, trivial⟩

open curve25519 in
theorem ristrettoDecode : hypotheses_of% ristretto255.decode_with_invsqrt := by
  let v : ZMod p := -d - 1
  exact ⟨Unit, fun _ _ => (), 0, (sqrtRatioM1 1 v).2, by simp [v], trivial⟩

open curve25519 in
theorem ristrettoEncode : hypotheses_of% ristretto255.encode_even := by
  let P : edwards.Point := 0
  have even : Even P := ⟨0, by simp [P]⟩
  exact ⟨P, even, 1, (sqrtRatioM1 1 0).2, one_ne_zero, by simp [P], trivial⟩

theorem ristrettoSqrtRatio : hypotheses_of% ristretto255.sqrt_ratio_m1 :=
  ⟨1, 1, trivial⟩

theorem ristrettoMap : hypotheses_of% ristretto255.map_extended :=
  ⟨0, trivial⟩

/-! ## DER decoders

The kernel checks each encoding up to its parsed fields. Rewriting those
fields before the OID comparison avoids evaluating derived equality. -/

open rind.der

private def derBytes (l : List Nat) : List U8 := l.map fun n => ⟨BitVec.ofNat 8 n⟩

/-- `SubjectPublicKeyInfo` with the EC public key OID, no parameters, and a
one-byte key. -/
private abbrev spki : List U8 :=
  derBytes [0x30, 0x0e, 0x30, 0x09, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x03, 0x01, 0x00]

/-- `RSAPublicKey` with modulus 1 and exponent 3. -/
private abbrev rsaPub : List U8 := derBytes [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x03]

/-- `ECPrivateKey` with a two-byte key and no curve or public key. -/
private abbrev ecPk : List U8 := derBytes [0x30, 0x07, 0x02, 0x01, 0x01, 0x04, 0x02, 0x01, 0x02]

private theorem spki_some : (readSpki spki).isSome := by decide +kernel
private theorem rsaPub_some : (pkcs1Components rsaPub).isSome := by decide +kernel
private theorem ecPk_some : (decodeSec1 prime256v1Oid ecPk).isSome := by decide +kernel

theorem derReadSpki : hypotheses_of% rind.der.readSpki_der :=
  ⟨spki, _, (Option.some_get spki_some).symm, trivial⟩

theorem derPkcs1Components : hypotheses_of% rind.der.pkcs1Components_der :=
  ⟨rsaPub, _, _, (Option.some_get rsaPub_some).symm, trivial⟩

theorem derDecodeSec1 : hypotheses_of% rind.der.decodeSec1_der :=
  ⟨prime256v1Oid, ecPk, _, _, (Option.some_get ecPk_some).symm, trivial⟩

private abbrev ecOak : OakV := ⟨0, ecPublicKeyOid, some (.oid prime256v1Oid), ecPk, none, none⟩
private abbrev mlOak : OakV := ⟨0, mlDsa44Oid, none, encMlDsa (.seed []), none, none⟩

private abbrev rsaPriv : RsaPrivV :=
  ⟨[55#u8], [3#u8], [27#u8], [5#u8], [11#u8], [3#u8], [7#u8], [1#u8]⟩
private abbrev rsaOak : OakV := ⟨0, rsaEncryptionOid, some .null, encRsaPriv rsaPriv, none, none⟩

private theorem readEc : readOak (encOak ecOak) = some ecOak := by with_unfolding_all rfl
private theorem readMl : readOak (encOak mlOak) = some mlOak := by with_unfolding_all rfl
private theorem readRsa : readOak (encOak rsaOak) = some rsaOak := by with_unfolding_all rfl
private theorem readPriv : privateComponents (encRsaPriv rsaPriv) = some rsaPriv := by with_unfolding_all rfl

theorem derDecodeSec1Pkcs8 : hypotheses_of% rind.der.decodeSec1Pkcs8_der := by
  refine ⟨prime256v1Oid, encOak ecOak, [1#u8, 2#u8], none, ?_, trivial⟩
  rw [decodeSec1Pkcs8, decodePkcs8, readEc]
  simp [ecOak]
  with_unfolding_all rfl

theorem derPrivate : hypotheses_of% rind.der.privateComponents_der :=
  ⟨_, _, readPriv, trivial⟩

theorem derPkcs8Private : hypotheses_of% rind.der.pkcs8PrivateComponents_der := by
  refine ⟨encOak rsaOak, rsaPriv, ?_, trivial⟩
  rw [pkcs8PrivateComponents, decodePkcs8, readRsa]
  simpa [rsaOak] using readPriv

theorem derMlDsa : hypotheses_of% rind.der.decodeMlDsa_der := by
  refine ⟨mlDsa44Oid, encOak mlOak, .seed [], none, ?_, trivial⟩
  rw [decodeMlDsa, decodePkcs8, readMl]
  simp [mlOak]
  with_unfolding_all rfl

theorem derDecodeSpki : hypotheses_of% rind.der.decodeSpki_der := by
  have h : readSpki spki = some ((ecPublicKeyOid, none), []) := by with_unfolding_all rfl
  exact ⟨ecPublicKeyOid, spki, [], by simp [decodeSpki, h], trivial⟩

private abbrev emptyInput := (Array.repeat 0#usize 0#u8).to_slice

theorem derBytesInput : hypotheses_of% rind.der.decode_rsa_public_key_panic_free :=
  ⟨emptyInput, trivial⟩

theorem derWithOid : hypotheses_of% rind.der.sec1_decode_panic_free :=
  ⟨emptyInput, prime256v1Oid, trivial⟩

theorem derWithAlgorithms : hypotheses_of% rind.der.spki_decode_panic_free :=
  ⟨emptyInput, (Array.repeat 1#usize prime256v1Oid).to_slice, none, trivial⟩

theorem derFixedBuffer : hypotheses_of% rind.der.der_to_fixed_panic_free :=
  ⟨emptyInput, (Array.repeat 64#usize 0#u8).to_slice, 32, by decide, trivial⟩

end rind.witness
