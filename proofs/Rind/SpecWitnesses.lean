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

Each witness is a short encoding the kernel decodes. `decodeSec1Pkcs8_der`
keeps its exception: from a module, the kernel does not reduce the derived
`ObjectId` equality its OID check needs. -/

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
