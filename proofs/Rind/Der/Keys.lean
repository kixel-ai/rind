module
public import Rind.Der.Oid
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# DER key containers

The key containers rind loads, through the translation every target links,
`Rind.Der.Funs`: SEC 1's `ECPrivateKey` (RFC 5915), alone or in PKCS#8's
`OneAsymmetricKey` (RFC 5958), as `sec1::decode` and `decode_pkcs8` read
them; a `SubjectPublicKeyInfo` (RFC 5280), as `spki::decode` reads it; and an
RSA public key, PKCS#1's `RSAPublicKey` (RFC 8017) alone or in a
`SubjectPublicKeyInfo`, as `rsa::pkcs1_components` and `spki_components` read
it; and an RSA private key, PKCS#1's `RSAPrivateKey` alone or in PKCS#8, as
`rsa::private_components` and `pkcs8_private_components` read it. The last
section covers ML-DSA private keys in PKCS#8 (RFC 9881). The translation's
usizes are Aeneas's, of either width.

The first part states each function as a pure reader over byte lists, built
on `EcdsaSig.lean`'s `readLen`, `readTlv`, and `readInt`: each returns `ok`
on every input, so no input panics or diverges, and its work is a fixed
number of steps over the input, with no loop but `ObjectId::is_one_of`'s over
the algorithms its caller names. The second states DER, X.690's distinguished encoding, of each
container as an encoder, and proves that what each reader accepts is exactly
that encoding of the container it parses, whose fields hold what it returns,
so no container is accepted in an encoding other than DER's: the minimal
lengths and integers `EcdsaSig.lean` proves, no trailing octets at any level,
a BIT STRING with no unused bits, an empty NULL, and the algorithm, its
parameters, and the curve compared whole. A PKCS#8 document's `attributes`,
which rind skips as aws-lc does, are opaque octets under their tag and
length. One EC key still has several such containers, since SEC 1's curve
and public key are optional and PKCS#8 adds `attributes`.
-/

namespace rind.der

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

/-! ## Readers -/

/-- `der::read_bit_string`: contents whose first octet, the count of
unused bits, is 0, and the octets after it. -/
def readBits (tag : U8) (l : List U8) : Option (List U8 × List U8) :=
  match readTlv tag l with
  | some (b :: c, t) => if b.val = 0 then some (c, t) else none
  | _ => none

/-- `der::read_oid`: an OBJECT IDENTIFIER of at most 16 content octets,
kept as given. -/
def readOid (l : List U8) : Option (high.asn1.ObjectId × List U8) :=
  match readTlv 6#u8 l with
  | some (c, t) => if c.length ≤ 16 then some (mkOid c, t) else none
  | none => none

/-- A NULL with no contents. -/
def readNull (l : List U8) : Option (Unit × List U8) :=
  match readTlv 5#u8 l with
  | some ([], t) => some ((), t)
  | _ => none

/-- An `Any`, by the octets each variant keeps. -/
inductive AnyV where
  | null
  | int (c : List U8)
  | octets (c : List U8)
  | bits (c : List U8)
  | oid (o : high.asn1.ObjectId)
  deriving DecidableEq

/-- `der::read_any`: one of the five types its first octet tags. -/
def readAny (l : List U8) : Option (AnyV × List U8) :=
  match l with
  | [] => none
  | b :: _ =>
    if b = 5#u8 then
      match readNull l with | some (_, t) => some (.null, t) | none => none
    else if b = 2#u8 then
      match readInt l with | some (c, t) => some (.int c, t) | none => none
    else if b = 4#u8 then
      match readTlv 4#u8 l with | some (c, t) => some (.octets c, t) | none => none
    else if b = 3#u8 then
      match readBits 3#u8 l with | some (c, t) => some (.bits c, t) | none => none
    else if b = 6#u8 then
      match readOid l with | some (c, t) => some (.oid c, t) | none => none
    else none

/-- An algorithm's parameters: absent exactly when nothing is left. -/
def readOptAny (l : List U8) : Option (Option AnyV × List U8) :=
  match l with
  | [] => some (none, [])
  | _ :: _ =>
    match readAny l with
    | some (v, t) => some (some v, t)
    | none => none

/-- `der::read_algorithm`: a SEQUENCE of an OBJECT IDENTIFIER and,
if anything follows it, one `Any`, its parameters. -/
def readAlgId (l : List U8) : Option ((high.asn1.ObjectId × Option AnyV) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readOid body with
    | some (o, r) =>
      match readOptAny r with
      | some (p, []) => some ((o, p), t)
      | _ => none
    | none => none
  | none => none

/-- An optional tagged field: what `inner` reads if the next octet is `tag`,
otherwise absent, reading nothing. -/
def readCtx {α : Type} (tag : U8) (inner : List U8 → Option (α × List U8)) (l : List U8) :
    Option (Option α × List U8) :=
  match l with
  | b :: _ =>
    if b = tag then
      match inner l with
      | some (v, t) => some (some v, t)
      | none => none
    else some (none, l)
  | [] => some (none, [])

/-- An EXPLICIT tag: contents of exactly one value `inner` reads. -/
def readExplicit {α : Type} (tag : U8) (inner : List U8 → Option (α × List U8))
    (l : List U8) : Option (α × List U8) :=
  match readTlv tag l with
  | some (body, t) =>
    match inner body with
    | some (v, []) => some (v, t)
    | _ => none
  | none => none

/-- A version: an INTEGER of one content octet among `vals`,
all below 128. -/
def readEnum (vals : List Nat) (l : List U8) : Option (Nat × List U8) :=
  match readInt l with
  | some ([b], t) => if b.val ∈ vals then some (b.val, t) else none
  | _ => none

/-- The fields of RFC 5915's `ECPrivateKey` rind keeps: the private key's
octets, and the curve's and the public key's, where present. -/
structure EcPkV where
  key : List U8
  curve : Option high.asn1.ObjectId
  pub : Option (List U8)

/-- What `R`, a value's reader, makes of a document: one value, with nothing
after it. -/
def whole {α : Type} (R : List U8 → Option (α × List U8)) (l : List U8) : Option α :=
  match R l with
  | some (v, []) => some v
  | _ => none

/-- `sec1::read`: a SEQUENCE of version 1, the private key's OCTET
STRING, an `[0] EXPLICIT` curve, and an `[1] EXPLICIT` public key's BIT
STRING, the last two optional. -/
def readEcPkT (l : List U8) : Option (EcPkV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [1] body with
    | some (_, r1) =>
      match readTlv 4#u8 r1 with
      | some (k, r2) =>
        match readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r2 with
        | some (c, r3) =>
          match readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3 with
          | some (pb, []) => some (⟨k, c, pb⟩, t)
          | _ => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `sec1::read` of a whole document. -/
def readEcPk : List U8 → Option EcPkV := whole readEcPkT

/-- The fields of RFC 5958's `OneAsymmetricKey`. -/
structure OakV where
  version : Nat
  alg : high.asn1.ObjectId
  params : Option AnyV
  key : List U8
  attrs : Option (List U8)
  pub : Option (List U8)

/-- `pkcs8::read`: a SEQUENCE of version 0 or 1, the
`AlgorithmIdentifier`, the private key's OCTET STRING, `[0] IMPLICIT`
attributes, opaque octets, and an `[1] IMPLICIT` public key's BIT STRING,
the last two optional. -/
def readOakT (l : List U8) : Option (OakV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [0, 1] body with
    | some (v, r1) =>
      match readAlgId r1 with
      | some ((a, p), r2) =>
        match readTlv 4#u8 r2 with
        | some (k, r3) =>
          match readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with
          | some (ats, r4) =>
            match readCtx 0x81#u8 (readBits 0x81#u8) r4 with
            | some (pb, []) => some (⟨v, a, p, k, ats, pb⟩, t)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `pkcs8::read` of a whole document. -/
def readOak : List U8 → Option OakV := whole readOakT

/-- `spki::parse`: a SEQUENCE of the `AlgorithmIdentifier`
and the key's BIT STRING. -/
def readSpkiT (l : List U8) :
    Option (((high.asn1.ObjectId × Option AnyV) × List U8) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readAlgId body with
    | some (a, r) =>
      match readBits 3#u8 r with
      | some (k, []) => some ((a, k), t)
      | _ => none
    | none => none
  | none => none

/-- `spki::parse` of a whole document. -/
def readSpki : List U8 → Option ((high.asn1.ObjectId × Option AnyV) × List U8) := whole readSpkiT

/-- The integers of PKCS#1's `RSAPrivateKey` (RFC 8017), by each INTEGER's
contents: the modulus, the public and private exponents, the two primes,
their CRT exponents, and the CRT coefficient. -/
structure RsaPrivV where
  n : List U8
  e : List U8
  d : List U8
  p : List U8
  q : List U8
  dp : List U8
  dq : List U8
  qi : List U8

/-- `rsa::read_private`: a SEQUENCE of a version, 0 or 1, and eight
INTEGERs. -/
def readRsaPrivT (l : List U8) : Option ((Nat × RsaPrivV) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [0, 1] body with
    | some (v, r0) =>
      match readInt r0 with
      | some (n, r1) =>
        match readInt r1 with
        | some (e, r2) =>
          match readInt r2 with
          | some (d, r3) =>
            match readInt r3 with
            | some (p, r4) =>
              match readInt r4 with
              | some (q, r5) =>
                match readInt r5 with
                | some (dp, r6) =>
                  match readInt r6 with
                  | some (dq, r7) =>
                    match readInt r7 with
                    | some (qi, []) => some ((v, ⟨n, e, d, p, q, dp, dq, qi⟩), t)
                    | _ => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `rsa::read_private` of a whole document. -/
def readRsaPriv : List U8 → Option (Nat × RsaPrivV) := whole readRsaPrivT

/-! ## The translation

`asn1::der`'s functions, and those `spki`, `pkcs8`, `sec1`, `rsa`, and
`ml_dsa` build on them, make of their input what the same readers do. -/

/-- `ObjectId::from_contents`: at most 16 octets, kept as given. -/
theorem from_contents_spec (body : Slice U8) :
    high.asn1.ObjectId.from_contents body ⦃ r => match r with
      | .Ok o => body.val.length ≤ 16 ∧ o = mkOid body.val
      | .Err _ => ¬ body.val.length ≤ 16 ⦄ := by
  unfold high.asn1.ObjectId.from_contents
  step as ⟨s, back, hs, hback⟩
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  have hsl : s.val = List.replicate 16 0#u8 := by simp [hs]
  by_cases hl : body.val.length ≤ 16
  · have hl' : (Slice.len body).val ≤ s.length := by simp [Slice.length, hsl, hl]
    simp only [hl', ↓reduceIte, bind_ok, core.slice.Slice.copy_from_slice]
    have hslen : s.val.length = 16 := by simp [hsl]
    have hc : ∀ h, (Slice.from (List.take body.val.length s.val) h).len = body.len := by
      intro h; apply UScalar.eq_of_val_eq; simp [hslen, hl]
    simp [hback, Array.from_slice]
    simp only [hc, ↓reduceIte, bind_ok]
    simp [hslen]
    exact ⟨hl, (mkOid_eq hl _ _ (by rw [Array.from_val, hsl, setSlice_zeros hl]) (by simp)).symm⟩
  · have hl' : ¬ body.val.length ≤ s.val.length := by simp [hsl, hl]
    simp [hl', hl]

/-- What an `Any` keeps of each variant. -/
def anyV : high.asn1.Any → AnyV
  | .Null => .null
  | .Integer c => .int c.val
  | .OctetString c => .octets c.val
  | .BitString c => .bits c.val
  | .ObjectId o => .oid o

theorem readInt_minimal {l c t : List U8} (h : readInt l = some (c, t)) : minimalInt c = true := by
  unfold readInt at h
  split at h
  · split_ifs at h with hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hm
  · simp at h

theorem derUInt_lt_two {x : Nat} (hx : x < 2) : derUInt x = [byte x] := by
  interval_cases x
  · simp [derUInt, beMin]
  · norm_num [derUInt, beMin, Nat.digits_of_lt]

theorem read_octet_string_spec (input : Slice U8) :
    high.asn1.der.read_octet_string input ⦃ x => Takes (readTlv 4#u8) (·.val) input.val x ⦄ := by
  simp only [high.asn1.der.read_octet_string, high.asn1.Tag.OCTET_STRING]
  exact read_tlv_spec 4#u8 input

theorem read_bit_string_spec (tag : U8) (input : Slice U8) :
    high.asn1.der.read_bit_string tag input
      ⦃ x => Takes (readBits tag) (·.val) input.val x ⦄ := by
  unfold high.asn1.der.read_bit_string
  step with read_tlv_spec tag input as ⟨r, h⟩
  rcases r with ⟨c, rest⟩ | e
  · simp only [Takes] at h
    rcases hc : c.val with _ | ⟨b, t⟩
    · simp [split_first_nil hc, core.option.Option.ok_or, Takes, readBits, h, hc]
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      by_cases hb : b.val = 0 <;>
        simp [hs, core.option.Option.ok_or, Takes, readBits, h, hc, hb, hsv]
  · simp_all [Takes, readBits]

theorem read_oid_spec (input : Slice U8) :
    high.asn1.der.read_oid input ⦃ x => Takes readOid id input.val x ⦄ := by
  simp only [high.asn1.der.read_oid, high.asn1.Tag.OBJECT_ID]
  step with read_tlv_spec 6#u8 input as ⟨r, h⟩
  rcases r with ⟨c, rest⟩ | e
  · simp only [Takes] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with from_contents_spec c as ⟨r, hr⟩
    rcases r <;> simp_all [Takes, readOid]
  · simp_all [Takes, readOid]

theorem read_any_spec (input : Slice U8) :
    high.asn1.der.read_any input ⦃ x => Takes readAny anyV input.val x ⦄ := by
  simp only [high.asn1.der.read_any, high.asn1.Tag.NULL, high.asn1.Tag.BIT_STRING]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [split_first_nil hp, core.option.Option.ok_or, Takes, readAny]
  · obtain ⟨s, hs, hsv⟩ := split_first_cons hp
    simp [hs, core.option.Option.ok_or]
    split
    · step with read_tlv_spec 5#u8 input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e
      · rcases hc : c.val with _ | ⟨x, t⟩ <;>
          simp_all +decide [Takes, readAny, readNull, anyV]
      · simp_all +decide [Takes, readAny, readNull]
    · step with read_int_spec input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e <;> simp_all +decide [Takes, readAny, anyV]
    · step with read_octet_string_spec input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e <;> simp_all +decide [Takes, readAny, anyV]
    · step with read_bit_string_spec 3#u8 input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e <;> simp_all +decide [Takes, readAny, anyV]
    · step with read_oid_spec input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e <;> simp_all +decide [Takes, readAny, anyV]
    · have e5 : b ≠ 5#u8 := by rintro rfl; simp_all +decide
      have e2 : b ≠ 2#u8 := by rintro rfl; simp_all +decide
      have e4 : b ≠ 4#u8 := by rintro rfl; simp_all +decide
      have e3 : b ≠ 3#u8 := by rintro rfl; simp_all +decide
      have e6 : b ≠ 6#u8 := by rintro rfl; simp_all +decide
      simp [Takes, readAny, e5, e2, e4, e3, e6]

/-- What rind keeps of an `AlgorithmIdentifier`. -/
def algV (a : high.asn1.der.Algorithm) : high.asn1.ObjectId × Option AnyV :=
  (a.oid, a.parameters.map anyV)

theorem read_algorithm_spec (input : Slice U8) :
    high.asn1.der.read_algorithm input ⦃ x => Takes readAlgId algV input.val x ⦄ := by
  unfold high.asn1.der.read_algorithm
  step with read_seq_spec input as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [Takes] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_oid_spec body as ⟨r, h2⟩
    rcases r with ⟨o, rest⟩ | e
    · simp only [Takes] at h2
      rcases hr : rest.val with _ | ⟨y, ys⟩
      · simp_all [core.slice.Slice.is_empty, Slice.length, Takes, readAlgId, readOptAny, algV]
      · simp [hr]
        step with read_any_spec rest as ⟨r, h3⟩
        rcases r with ⟨a, rest'⟩ | e
        · simp only [bind_ok, end_eq]
          rcases hr' : rest'.val with _ | ⟨z, zs⟩ <;>
            simp_all [Takes, readAlgId, readOptAny, algV]
        · simp_all [Takes, readAlgId, readOptAny]
    · simp_all [Takes, readAlgId]
  · simp_all [Takes, readAlgId]

theorem spki_read_spec (der : Slice U8) :
    high.spki.parse der ⦃ r => match r with
      | .Ok (a, k) => readSpki der.val = some (algV a, k.val)
      | .Err _ => readSpki der.val = none ⦄ := by
  simp only [high.spki.parse, high.asn1.Tag.BIT_STRING]
  step with read_seq_spec der as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_algorithm_spec body as ⟨r, h2⟩
    rcases r with ⟨a, rest⟩ | e
    · simp only [bind_ok]
      step with read_bit_string_spec 3#u8 rest as ⟨r, h3⟩
      rcases r with ⟨k, rest'⟩ | e
      · simp only [bind_ok, end_eq]
        rcases hr' : rest'.val with _ | ⟨z, zs⟩ <;> rcases ha : after.val with _ | ⟨y, ys⟩ <;>
          simp_all [Takes, readSpki, whole, readSpkiT]
      · simp_all [Takes, readSpki, whole, readSpkiT]
    · simp_all [Takes, readSpki, whole, readSpkiT]
  · simp_all [Takes, readSpki, whole, readSpkiT]

theorem attributes_eq : high.pkcs8.ATTRIBUTES = 0xa0#u8 := by
  simp only [high.pkcs8.ATTRIBUTES, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED]
  decide

theorem public_key_eq : high.pkcs8.PUBLIC_KEY = 0x81#u8 := by
  simp only [high.pkcs8.PUBLIC_KEY, high.asn1.Tag.CONTEXT_SPECIFIC]
  decide

theorem read_version_spec (input : Slice U8) :
    high.asn1.der.read_version input
      ⦃ x => Takes (readEnum [0, 1]) (fun v2 => if v2 then 1 else 0) input.val x ⦄ := by
  unfold high.asn1.der.read_version
  step with read_int_spec input as ⟨r, h⟩
  rcases r with ⟨c, rest⟩ | e
  · simp only [Takes] at h
    have hm := readInt_minimal h
    rcases hc : c.val with _ | ⟨b, t⟩
    · simp [hc, minimalInt] at hm
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      by_cases hb : 1 < b.val
      · have h0 : ¬ (b.val = 0 ∨ b.val = 1) := by omega
        rcases t with _ | ⟨y, ys⟩ <;>
          simp [hs, core.option.Option.ok_or, hb, Takes, readEnum, h, hc, h0]
      · have hb' : b.val = 0 ∨ b.val = 1 := by omega
        rcases t with _ | ⟨y, ys⟩
        · rcases hb' with h0 | h1
          · have : b = 0#u8 := UScalar.eq_of_val_eq h0
            simp_all [core.option.Option.ok_or, core.slice.Slice.is_empty, Slice.length, Takes, readEnum]
          · have : b = 1#u8 := UScalar.eq_of_val_eq h1
            simp_all [core.option.Option.ok_or, core.slice.Slice.is_empty, Slice.length, Takes, readEnum]
        · simp [hs, core.option.Option.ok_or, hb, core.slice.Slice.is_empty, Slice.length, hsv, Takes,
            readEnum, h, hc]
  · simp_all [Takes, readEnum]

theorem skip_attributes_spec (input : Slice U8) :
    high.pkcs8.skip_attributes input ⦃ r => match r with
      | .Ok rest => ∃ ats, readCtx 0xa0#u8 (readTlv 0xa0#u8) input.val = some (ats, rest.val)
      | .Err _ => readCtx 0xa0#u8 (readTlv 0xa0#u8) input.val = none ⦄ := by
  unfold high.pkcs8.skip_attributes
  simp only [attributes_eq, core.slice.Slice.first, bind_ok]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [readCtx, hp]
  · by_cases hb : b = 0xa0#u8
    · subst hb
      simp only [List.head?_cons, ↓reduceIte]
      step with read_tlv_spec 0xa0#u8 input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e <;> simp_all [Takes, readCtx]
    · simp [hb, readCtx, hp]

theorem read_public_key_spec (input : Slice U8) :
    high.pkcs8.read_public_key input ⦃ r => match r with
      | .Ok pub => readCtx 0x81#u8 (readBits 0x81#u8) input.val = some (pub.map (·.val), [])
      | .Err _ => ∀ pub, readCtx 0x81#u8 (readBits 0x81#u8) input.val ≠ some (pub, []) ⦄ := by
  unfold high.pkcs8.read_public_key
  simp only [public_key_eq, core.slice.Slice.first, bind_ok]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [readCtx]
  · by_cases hb : b = 0x81#u8
    · subst hb
      simp only [List.head?_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step with read_bit_string_spec 0x81#u8 input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e
      · rcases hr : rest.val with _ | ⟨y, ys⟩ <;> simp_all [end_eq, Takes, readCtx]
      · simp_all [Takes, readCtx]
    · have hb' : ¬ b.val = (0x81#u8).val := fun h => hb (UScalar.eq_of_val_eq h)
      simp [hb, readCtx]

/-- What rind keeps of a `OneAsymmetricKey` whose attributes, which it skips,
are `ats`. -/
def keyV (k : high.pkcs8.Key) (ats : Option (List U8)) : OakV :=
  ⟨if k.v2 then 1 else 0, k.algorithm.oid, k.algorithm.parameters.map anyV, k.private_key.val,
    ats, k.public_key.map (·.val)⟩

theorem pkcs8_read_spec (der : Slice U8) :
    high.pkcs8.read der ⦃ r => match r with
      | .Ok k => ∃ ats, readOak der.val = some (keyV k ats)
      | .Err _ => readOak der.val = none ⦄ := by
  unfold high.pkcs8.read
  step with read_seq_spec der as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_version_spec body as ⟨r, h1⟩
    rcases r with ⟨v2, r1⟩ | e
    · simp only [bind_ok]
      step with read_algorithm_spec r1 as ⟨r, h2⟩
      rcases r with ⟨a, r2⟩ | e
      · simp only [bind_ok]
        step with read_octet_string_spec r2 as ⟨r, h3⟩
        rcases r with ⟨key, r3⟩ | e
        · simp only [bind_ok]
          step with skip_attributes_spec r3 as ⟨r, h4⟩
          rcases r with r4 | e
          · obtain ⟨ats, h4⟩ := h4
            simp only [bind_ok]
            step with read_public_key_spec r4 as ⟨r, h5⟩
            rcases r with pub | e
            · simp only [bind_ok, end_eq]
              rcases ha : after.val with _ | ⟨y, ys⟩ <;>
                simp_all [Takes, readOak, whole, readOakT, algV, keyV]
            · simp only at h5
              rcases hc : readCtx 0x81#u8 (readBits 0x81#u8) r4.val with _ | ⟨pb, _ | ⟨z, zs⟩⟩ <;>
                simp_all [Takes, readOak, whole, readOakT, algV]
          · simp_all [Takes, readOak, whole, readOakT, algV]
        · simp_all [Takes, readOak, whole, readOakT, algV]
      · simp_all [Takes, readOak, whole, readOakT]
    · simp_all [Takes, readOak, whole, readOakT]
  · simp_all [Takes, readOak, whole, readOakT]

/-! ## Key decoders -/

theorem into_key_err (e : error.KeyFormatError) :
    core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromKeyFormatError e =
      ok (.KeyRejected e) := rfl

/-- `[u8] == [u8]`. -/
theorem bytes_eq_spec (s t : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t ⦃ b => b = decide (s.val = t.val) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s t
    (fun x y => by simp [liftFun2]))
  intro b hb
  rw [Slice.eq_iff] at hb
  cases b <;> simp_all

/-- `asn1::same_any`: its first argument, and whether the two are equal, as
`anyV` sees them. -/
theorem same_any_spec (a b : Option high.asn1.Any) :
    high.asn1.same_any a b ⦃ r => r = (a, decide (a.map anyV = b.map anyV)) ⦄ := by
  unfold high.asn1.same_any
  rcases a with _ | a <;> rcases b with _ | b <;> simp
  · cases a <;> simp
  cases a <;> cases b <;> simp [anyV]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with oid_eq_spec as ⟨r, hr⟩; simp [hr]

theorem oid_clone_spec (o : high.asn1.ObjectId) :
    high.asn1.ObjectId.Insts.CoreCloneClone.clone o ⦃ o' => o' = o ⦄ := by
  unfold high.asn1.ObjectId.Insts.CoreCloneClone.clone
  step*
  simp only [lift, core.clone.impls.CloneUsize.clone, bind_ok, WP.spec_ok]
  rw [← a_post]

/-- `pkcs8::Key::decode`: a PKCS#8 document of one of `algs` with parameters
`params`, with no public key if it is of version 1 (RFC 5208's). -/
def decodePkcs8 (algs : List high.asn1.ObjectId) (params : Option AnyV) (l : List U8) :
    Option OakV :=
  match readOak l with
  | some k =>
    if (k.version = 0 → k.pub = none) ∧ k.alg ∈ algs ∧ k.params = params then some k else none
  | none => none

theorem pkcs8_parse_spec (der : Slice U8) :
    high.pkcs8.Key.parse der ⦃ r => match r with
      | .Ok k => ∃ ats, readOak der.val = some (keyV k ats)
      | .Err _ => readOak der.val = none ⦄ := by
  unfold high.pkcs8.Key.parse
  step with pkcs8_read_spec der as ⟨r, hr⟩
  rcases r with k | e
  · simpa using hr
  · simpa [error.Error.Insts.CoreConvertFromKeyFormatError.from] using hr

theorem pkcs8_decode_spec (slice : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    high.pkcs8.Key.decode slice algorithms parameters ⦃ r => match r with
      | .Ok k => ∃ ats, decodePkcs8 algorithms.val (parameters.map anyV) slice.val = some (keyV k ats)
      | .Err _ => decodePkcs8 algorithms.val (parameters.map anyV) slice.val = none ⦄ := by
  unfold high.pkcs8.Key.decode
  step with pkcs8_parse_spec slice as ⟨r, hr⟩
  rcases r with k | e
  · obtain ⟨ats, hd⟩ := hr
    obtain ⟨v2, ⟨ka, kp⟩, kk, pub⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases v2 <;> cases pub <;>
      simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    on_goal 2 => simp [decodePkcs8, hd, keyV]
    all_goals
      step with is_one_of_spec ka algorithms.val algorithms rfl as ⟨b, hb⟩
      subst hb
      by_cases hm : ka ∈ algorithms.val
      · simp only [hm, decide_true, ite_true]
        step with same_any_spec kp parameters as ⟨r, hr⟩
        subst_vars
        by_cases hp : r.map anyV = parameters.map anyV
        · simp [hp, decodePkcs8, hd, keyV, hm]
        · simp [hp, decodePkcs8, hd, keyV, hm]
      · simp [hm, decodePkcs8, hd, keyV]
  · simp [decodePkcs8, hr]

theorem sec1_curve_eq : high.sec1.CURVE = 0xa0#u8 := by
  simp only [high.sec1.CURVE, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED]
  decide

theorem sec1_public_key_eq : high.sec1.PUBLIC_KEY = 0xa1#u8 := by
  simp only [high.sec1.PUBLIC_KEY, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED]
  decide

theorem read_curve_spec (input : Slice U8) :
    high.sec1.read_curve input
      ⦃ x => Takes (readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid)) id input.val x ⦄ := by
  unfold high.sec1.read_curve
  simp only [sec1_curve_eq, core.slice.Slice.first, bind_ok]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [Takes, readCtx, hp]
  · by_cases hb : b = 0xa0#u8
    · subst hb
      simp only [List.head?_cons, ↓reduceIte]
      step with read_tlv_spec 0xa0#u8 input as ⟨r, h⟩
      rcases r with ⟨body, rest⟩ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with read_oid_spec body as ⟨r, h2⟩
        rcases r with ⟨o, inner⟩ | e
        · rcases hi : inner.val with _ | ⟨y, ys⟩ <;>
            simp_all [end_eq, Takes, readCtx, readExplicit]
        · simp_all [Takes, readCtx, readExplicit]
      · simp_all [Takes, readCtx, readExplicit]
    · simp [hb, Takes, readCtx, hp]

theorem sec1_read_public_key_spec (input : Slice U8) :
    high.sec1.read_public_key input ⦃ r => match r with
      | .Ok pub => readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) input.val =
          some (pub.map (·.val), [])
      | .Err _ => ∀ pub, readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) input.val ≠
          some (pub, []) ⦄ := by
  unfold high.sec1.read_public_key
  simp only [sec1_public_key_eq, core.slice.Slice.first, bind_ok, high.asn1.Tag.BIT_STRING]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [readCtx]
  · by_cases hb : b = 0xa1#u8
    · subst hb
      simp only [List.head?_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step with read_tlv_spec 0xa1#u8 input as ⟨r, h⟩
      rcases r with ⟨body, rest⟩ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with read_bit_string_spec 3#u8 body as ⟨r, h2⟩
        rcases r with ⟨k, inner⟩ | e
        · rcases hi : inner.val with _ | ⟨y, ys⟩ <;> rcases hr : rest.val with _ | ⟨z, zs⟩ <;>
            simp_all [end_eq, Takes, readCtx, readExplicit]
        · simp_all [Takes, readCtx, readExplicit]
      · simp_all [Takes, readCtx, readExplicit]
    · have hb' : ¬ b.val = (0xa1#u8).val := fun h => hb (UScalar.eq_of_val_eq h)
      simp [hb, readCtx]

/-- Version 1 alone is what `read_version` calls version 1. -/
theorem readEnum_one (l : List U8) :
    readEnum [1] l = match readEnum [0, 1] l with
      | some (v, t) => if v = 1 then some (v, t) else none
      | none => none := by
  unfold readEnum
  rcases readInt l with _ | ⟨_ | ⟨b, _ | ⟨c, cs⟩⟩, t⟩ <;> simp
  by_cases h1 : b.val = 1
  · simp [h1]
  · by_cases h0 : b.val = 0 <;> simp [h0, h1]

theorem sec1_read_spec (der : Slice U8) :
    high.sec1.read der ⦃ r => match r with
      | .Ok (c, d) => readEcPk der.val = some ⟨d.private_key.val, c, d.public_key.map (·.val)⟩
      | .Err _ => readEcPk der.val = none ⦄ := by
  unfold high.sec1.read
  step with read_seq_spec der as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_version_spec body as ⟨r, h1⟩
    rcases r with ⟨v1, r1⟩ | e
    · rcases v1 with _ | _
      · simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
      · simp only [uncurry_apply_pair, bind_ok, ↓reduceIte]
        step with read_octet_string_spec r1 as ⟨r, h2⟩
        rcases r with ⟨key, r2⟩ | e
        · simp only [bind_ok]
          step with read_curve_spec r2 as ⟨r, h3⟩
          rcases r with ⟨c, r3⟩ | e
          · simp only [bind_ok]
            step with sec1_read_public_key_spec r3 as ⟨r, h4⟩
            rcases r with pub | e
            · simp only [bind_ok, end_eq]
              rcases ha : after.val with _ | ⟨y, ys⟩ <;>
                simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
            · simp only at h4
              rcases hc : readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3.val with
                _ | ⟨pb, _ | ⟨z, zs⟩⟩ <;>
                simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
          · simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
        · simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
    · simp_all [Takes, readEcPk, whole, readEcPkT, readEnum_one]
  · simp_all [Takes, readEcPk, whole, readEcPkT]

/-- `sec1::decode`: an `ECPrivateKey` naming `curve` or no curve, as its
private key's octets and its public key's, if it has one. -/
def decodeSec1 (curve : high.asn1.ObjectId) (l : List U8) :
    Option (List U8 × Option (List U8)) :=
  match readEcPk l with
  | some k => if k.curve = none ∨ k.curve = some curve then some (k.key, k.pub) else none
  | none => none

theorem sec1_decode_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode der curve ⦃ r => match r with
      | .Ok d => decodeSec1 curve der.val = some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => decodeSec1 curve der.val = none ⦄ := by
  unfold high.sec1.decode
  step with sec1_read_spec der as ⟨r, hr⟩
  rcases r with ⟨c, d⟩ | e
  · simp only at hr
    rcases c with _ | x
    · simp [decodeSec1, hr]
    · step with oid_eq_spec x curve as ⟨b, hb⟩
      subst hb
      by_cases hc : x = curve <;>
        simp [hc, decodeSec1, hr, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only at hr
    simp [decodeSec1, hr, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `sec1::decode_pkcs8`: a PKCS#8 `id-ecPublicKey` key on `curve` whose
private key is an `ECPrivateKey` (`decodeSec1`), with no public key outside it. -/
def decodeSec1Pkcs8 (curve : high.asn1.ObjectId) (l : List U8) :
    Option (List U8 × Option (List U8)) :=
  match decodePkcs8 [ecPublicKeyOid] (some (.oid curve)) l with
  | some k => if k.pub = none then decodeSec1 curve k.key else none
  | none => none

theorem sec1_decode_pkcs8_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode_pkcs8 der curve ⦃ r => match r with
      | .Ok d => decodeSec1Pkcs8 curve der.val = some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => decodeSec1Pkcs8 curve der.val = none ⦄ := by
  unfold high.sec1.decode_pkcs8
  step with id_ecPublicKey_spec as ⟨oi, hoi⟩
  step*
  step with oid_clone_spec curve as ⟨oi1, hoi1⟩
  step with pkcs8_decode_spec der s (some (high.asn1.Any.ObjectId oi1)) as ⟨r, hr⟩
  have hs : s.val = [ecPublicKeyOid] := by rw [s_post, hoi]; rfl
  rw [hs, hoi1] at hr
  rcases r with k | e
  · obtain ⟨ats, hr⟩ := hr
    obtain ⟨v2, ka, kk, o1⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases o1 with _ | pb
    · simp [high.pkcs8.Key.v1_private_key]
      step with sec1_decode_spec kk curve as ⟨r2, hr2⟩
      rcases r2 with d | e2 <;> simp_all [decodeSec1Pkcs8, keyV, anyV]
    · simp_all [high.pkcs8.Key.v1_private_key, decodeSec1Pkcs8, keyV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [decodeSec1Pkcs8, anyV]

/-- `spki::decode`: a `SubjectPublicKeyInfo` of one of `algs` with parameters
`params`, as its key's octets. -/
def decodeSpki (algs : List high.asn1.ObjectId) (params : Option AnyV) (l : List U8) :
    Option (List U8) :=
  match readSpki l with
  | some ((a, p), k) => if a ∈ algs ∧ p = params then some k else none
  | none => none

theorem spki_decode_spec (der : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    high.spki.decode der algorithms parameters ⦃ r => match r with
      | .Ok s => decodeSpki algorithms.val (parameters.map anyV) der.val = some s.val
      | .Err _ => decodeSpki algorithms.val (parameters.map anyV) der.val = none ⦄ := by
  unfold high.spki.decode
  step with spki_read_spec der as ⟨r, hd⟩
  rcases r with ⟨⟨ka, kp⟩, kb⟩ | e
  · simp only at hd
    step with is_one_of_spec ka algorithms.val algorithms rfl as ⟨b, hb⟩
    subst hb
    by_cases hm : ka ∈ algorithms.val
    · simp only [hm, decide_true, ite_true]
      step with same_any_spec kp parameters as ⟨r, hr⟩
      subst hr
      by_cases hp : kp.map anyV = parameters.map anyV
      · simp [hp, decodeSpki, hd, algV, hm]
      · simp [hp, decodeSpki, hd, algV, hm, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [hm, decodeSpki, hd, algV, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only at hd
    simp [decodeSpki, hd, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `rsa::pkcs1_components`: an `RSAPublicKey`'s modulus and public exponent,
neither negative. -/
def pkcs1Components (l : List U8) : Option (List U8 × List U8) :=
  match readSig l with
  | some (n, e) => if isNeg n = false ∧ isNeg e = false then some (n, e) else none
  | none => none

theorem pkcs1_components_spec (bytes : Slice U8) :
    high.rsa.pkcs1_components bytes ⦃ r => match r with
      | .Ok p => pkcs1Components bytes.val = some (p.1.val, p.2.val)
      | .Err _ => pkcs1Components bytes.val = none ⦄ := by
  unfold high.rsa.pkcs1_components
  step with read_int_pair_spec bytes as ⟨r, hr⟩
  rcases r with ⟨n, e⟩ | e
  · simp only at hr
    by_cases hn : isNeg n.val <;> by_cases he : isNeg e.val <;>
      simp [is_negative_eq, hn, he, pkcs1Components, hr,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [pkcs1Components, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `rsa::spki_components`: an RSA `SubjectPublicKeyInfo` (`rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa`, with NULL or absent parameters) whose key is
an `RSAPublicKey` (`pkcs1Components`). -/
def spkiComponents (l : List U8) : Option (List U8 × List U8) :=
  match readSpki l with
  | some ((a, p), k) =>
    if a ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] ∧ (p = none ∨ p = some .null) then
      pkcs1Components k
    else none
  | none => none

theorem spki_components_spec (bytes : Slice U8) :
    high.rsa.spki_components bytes ⦃ r => match r with
      | .Ok p => spkiComponents bytes.val = some (p.1.val, p.2.val)
      | .Err _ => spkiComponents bytes.val = none ⦄ := by
  unfold high.rsa.spki_components
  step with spki_read_spec bytes as ⟨r, hd⟩
  rcases r with ⟨⟨ka, kp⟩, kb⟩ | e
  · simp only at hd
    step with rsaEncryption_spec as ⟨o1, h1⟩
    step with id_RSAES_OAEP_spec as ⟨o2, h2⟩
    step with id_ea_rsa_spec as ⟨o3, h3⟩
    subst h1 h2 h3
    step*
    step with is_one_of_spec ka [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] s
      (by rw [s_post]; rfl) as ⟨b, hb⟩
    subst hb
    by_cases hm : ka ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid]
    · simp only [hm, decide_true, ite_true]
      rcases kp with _ | _ | c | c | c | oi
      · step with pkcs1_components_spec kb as ⟨r2, hr2⟩
        rcases r2 with p | e2 <;> simp_all [spkiComponents, algV]
      · step with pkcs1_components_spec kb as ⟨r2, hr2⟩
        rcases r2 with p | e2 <;> simp_all [spkiComponents, algV, anyV]
      all_goals simp_all [spkiComponents, algV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      simp_all [spkiComponents, algV, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only at hd
    simp [spkiComponents, hd, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- A computation that meets a post returns a value meeting it. -/
private theorem spec_ok_exists {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- `rsa::sign_bit`: an INTEGER's sign bit, 1 if its first content octet's
top bit is set. -/
theorem sign_bit_eq (x : Slice U8) :
    high.rsa.sign_bit x = ok (if isNeg x.val then 1#u8 else 0#u8) := by
  unfold high.rsa.sign_bit
  rcases h : x.val with _ | ⟨b, t⟩
  · simp [core.slice.Slice.first, h, isNeg]
  · have key : ∀ y : BitVec 8, y >>> 7 = (if 128 ≤ y.toNat then 1#8 else 0#8) := by decide
    obtain ⟨z, hz, -, hzbv⟩ := spec_ok_exists (U8.ShiftRight_IScalar_spec b 7#i32 (by scalar_tac)
      (by scalar_tac))
    have h7 : (7#i32 : I32).toNat = 7 := rfl
    have hb : b >>> 7#i32 = ok (if 128 ≤ b.val then 1#u8 else 0#u8) := by
      rw [hz]
      congr 1
      rw [UScalar.eq_equiv_bv_eq, hzbv, h7, key b.bv]
      by_cases hc : 128 ≤ b.val <;> simp [hc]
    simp [core.slice.Slice.first, h, isNeg, hb]

/-- A byte widened to a word, as `private_components` reveals its sign bits,
is zero exactly when the byte is. -/
theorem from_u8_ne_zero (x : U8) :
    (core.convert.num.FromU64U8.from x != 0#u64) = (x != 0#u8) := by
  have h : (core.convert.num.FromU64U8.from x).val = x.val := by
    show (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.bv.isLt; omega)
  by_cases hx : x.val = 0
  · have h0 : x = 0#u8 := UScalar.eq_of_val_eq (by simpa using hx)
    have h1 : core.convert.num.FromU64U8.from x = 0#u64 := UScalar.eq_of_val_eq (by simp [h, hx])
    rw [h1, h0]
    rfl
  · have h0 : x ≠ 0#u8 := fun he => hx (by simp [he])
    have h1 : core.convert.num.FromU64U8.from x ≠ 0#u64 := fun he => hx (by rw [← h, he]; rfl)
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h0]

/-- `rsa::private_components`: an `RSAPrivateKey` of version 0, two-prime,
whose integers are all nonnegative. -/
def privateComponents (l : List U8) : Option RsaPrivV :=
  match readRsaPriv l with
  | some (v, k) =>
    if v = 0 ∧ isNeg k.n = false ∧ isNeg k.e = false ∧ isNeg k.d = false ∧ isNeg k.p = false ∧
        isNeg k.q = false ∧ isNeg k.dp = false ∧ isNeg k.dq = false ∧ isNeg k.qi = false then
      some k
    else none
  | none => none

/-- What `private_components` returns, by each slice's bytes. -/
def componentsV (c : high.rsa.Components) : RsaPrivV :=
  ⟨c.n.val, c.e.val, c.d.val, c.p.val, c.q.val, c.dp.val, c.dq.val, c.qi.val⟩

theorem read_private_spec (der : Slice U8) :
    high.rsa.read_private der ⦃ r => match r with
      | .Ok (multi, c) => readRsaPriv der.val = some (if multi then 1 else 0, componentsV c)
      | .Err _ => readRsaPriv der.val = none ⦄ := by
  unfold high.rsa.read_private
  step with read_seq_spec der as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_version_spec body as ⟨r, h0⟩
    rcases r with ⟨multi, r0⟩ | e
    · simp only [bind_ok]
      step with read_int_spec r0 as ⟨r, h1⟩
      rcases r with ⟨n, r1⟩ | e
      · simp only [bind_ok]
        step with read_int_spec r1 as ⟨r, h2⟩
        rcases r with ⟨e, r2⟩ | e
        · simp only [bind_ok]
          step with read_secret_int_spec r2 as ⟨r, h3⟩
          rcases r with ⟨d, r3⟩ | e
          · simp only [bind_ok]
            step with read_secret_int_spec r3 as ⟨r, h4⟩
            rcases r with ⟨p, r4⟩ | e
            · simp only [bind_ok]
              step with read_secret_int_spec r4 as ⟨r, h5⟩
              rcases r with ⟨q, r5⟩ | e
              · simp only [bind_ok]
                step with read_secret_int_spec r5 as ⟨r, h6⟩
                rcases r with ⟨dp, r6⟩ | e
                · simp only [bind_ok]
                  step with read_secret_int_spec r6 as ⟨r, h7⟩
                  rcases r with ⟨dq, r7⟩ | e
                  · simp only [bind_ok]
                    step with read_secret_int_spec r7 as ⟨r, h8⟩
                    rcases r with ⟨qi, r8⟩ | e
                    · simp only [bind_ok, end_eq]
                      rcases hr : r8.val with _ | ⟨z, zs⟩ <;> rcases ha : after.val with _ | ⟨y, ys⟩ <;>
                        simp_all [Takes, readRsaPriv, whole, readRsaPrivT, componentsV]
                    · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
                  · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
                · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
              · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
            · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
          · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
        · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
      · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
    · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]
  · simp_all [Takes, readRsaPriv, whole, readRsaPrivT]

theorem private_components_spec (bytes : Slice U8) :
    high.rsa.private_components bytes ⦃ r => match r with
      | .Ok c => privateComponents bytes.val = some (componentsV c)
      | .Err _ => privateComponents bytes.val = none ⦄ := by
  unfold high.rsa.private_components
  step with read_private_spec bytes as ⟨r, hd⟩
  rcases r with ⟨multi, c⟩ | e
  · simp only at hd
    simp only [is_negative_eq, sign_bit_eq, bind_ok, lift, low.ct.into_public, from_u8_ne_zero]
    rcases multi with _ | _ <;>
      simp [privateComponents, hd, componentsV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    split_ifs <;> simp_all
  · simp only at hd
    simp [privateComponents, hd, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `rsa::pkcs8_private_components`: a PKCS#8 document of `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with NULL parameters and no public key,
whose private key is an `RSAPrivateKey` (`privateComponents`). -/
def pkcs8PrivateComponents (l : List U8) : Option RsaPrivV :=
  match decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with
  | some k => if k.pub = none then privateComponents k.key else none
  | none => none

theorem pkcs8_private_components_spec (bytes : Slice U8) :
    high.rsa.pkcs8_private_components bytes ⦃ r => match r with
      | .Ok c => pkcs8PrivateComponents bytes.val = some (componentsV c)
      | .Err _ => pkcs8PrivateComponents bytes.val = none ⦄ := by
  unfold high.rsa.pkcs8_private_components
  step with rsaEncryption_spec as ⟨o1, h1⟩
  step with id_RSAES_OAEP_spec as ⟨o2, h2⟩
  step with id_ea_rsa_spec as ⟨o3, h3⟩
  subst h1 h2 h3
  step*
  step with pkcs8_decode_spec bytes s (some (high.asn1.Any.Null)) as ⟨r, hr⟩
  have hs : s.val = [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] := by rw [s_post]; rfl
  rw [hs] at hr
  rcases r with k | e
  · obtain ⟨ats, hr⟩ := hr
    obtain ⟨v2, ka, kk, o1⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases o1 with _ | pb
    · simp [high.pkcs8.Key.v1_private_key]
      step with private_components_spec kk as ⟨r2, hr2⟩
      rcases r2 with c | e2 <;> simp_all [pkcs8PrivateComponents, keyV, anyV]
    · simp_all [high.pkcs8.Key.v1_private_key, pkcs8PrivateComponents, keyV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [pkcs8PrivateComponents, anyV]

/-! ## DER

Each reader accepts only X.690's DER encoding of what it returns: an input it
accepts is the encoder's output for that value, followed by the rest it
returns. Each encoder writes minimal lengths (`derTlv`), so with the minimal
INTEGERs the readers check, no two inputs read as the same value. -/

/-- A BIT STRING with no unused bits, of octets `c`. -/
def encBits (tag : U8) (c : List U8) : List U8 := derTlv tag (0#u8 :: c)

/-- An OBJECT IDENTIFIER. -/
def encOid (o : high.asn1.ObjectId) : List U8 := derTlv 6#u8 (oidBytes o)

/-- An `Any`. -/
def encAny : AnyV → List U8
  | .null => derTlv 5#u8 []
  | .int c => derTlv 2#u8 c
  | .octets c => derTlv 4#u8 c
  | .bits c => encBits 3#u8 c
  | .oid o => encOid o

/-- An `Any`'s DER constraint beyond its encoding: an INTEGER's contents are
minimal. -/
def AnyV.Der : AnyV → Prop
  | .int c => minimalInt c = true
  | _ => True

/-- An optional field, written only when present. -/
def encOpt {α : Type} (e : α → List U8) : Option α → List U8
  | some v => e v
  | none => []

/-- An `AlgorithmIdentifier`. -/
def encAlgId (o : high.asn1.ObjectId) (p : Option AnyV) : List U8 :=
  derTlv 48#u8 (encOid o ++ encOpt encAny p)

/-- A version below 128. -/
def encEnum (n : Nat) : List U8 := derTlv 2#u8 [byte n]

/-- An `ECPrivateKey`. -/
def encEcPk (k : EcPkV) : List U8 :=
  derTlv 48#u8 (encEnum 1 ++ derTlv 4#u8 k.key ++
    encOpt (fun o => derTlv 0xa0#u8 (encOid o)) k.curve ++
    encOpt (fun c => derTlv 0xa1#u8 (encBits 3#u8 c)) k.pub)

/-- A `OneAsymmetricKey`, its attributes' contents as given. -/
def encOak (k : OakV) : List U8 :=
  derTlv 48#u8 (encEnum k.version ++ encAlgId k.alg k.params ++ derTlv 4#u8 k.key ++
    encOpt (derTlv 0xa0#u8) k.attrs ++ encOpt (encBits 0x81#u8) k.pub)

/-- A `SubjectPublicKeyInfo`. -/
def encSpki (v : (high.asn1.ObjectId × Option AnyV) × List U8) : List U8 :=
  derTlv 48#u8 (encAlgId v.1.1 v.1.2 ++ encBits 3#u8 v.2)

/-- An `RSAPublicKey` of modulus `n` and public exponent `e`. -/
def encRsaPub (n e : Nat) : List U8 := derTlv 48#u8 (derTlv 2#u8 (derUInt n) ++ derTlv 2#u8 (derUInt e))

/-- A two-prime `RSAPrivateKey`, version 0, of the integers whose values its
fields hold big-endian, each as a nonnegative INTEGER. -/
def encRsaPriv (k : RsaPrivV) : List U8 :=
  derTlv 48#u8 (encEnum 0 ++ derTlv 2#u8 (derUInt (beNat k.n)) ++ derTlv 2#u8 (derUInt (beNat k.e)) ++
    derTlv 2#u8 (derUInt (beNat k.d)) ++ derTlv 2#u8 (derUInt (beNat k.p)) ++
    derTlv 2#u8 (derUInt (beNat k.q)) ++ derTlv 2#u8 (derUInt (beNat k.dp)) ++
    derTlv 2#u8 (derUInt (beNat k.dq)) ++ derTlv 2#u8 (derUInt (beNat k.qi)))

theorem readBits_sound {tag : U8} {l c t : List U8} (h : readBits tag l = some (c, t)) :
    l = encBits tag c ++ t := by
  unfold readBits at h
  rcases hr : readTlv tag l with _ | ⟨_ | ⟨b, c'⟩, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hb, rfl, rfl⟩ := h
  have hb0 : b = 0#u8 := UScalar.eq_of_val_eq (by simpa using hb)
  rw [(readTlv_sound hr).1, hb0]; rfl

theorem readOid_sound {l t : List U8} {o : high.asn1.ObjectId} (h : readOid l = some (o, t)) :
    l = encOid o ++ t := by
  unfold readOid at h
  rcases hr : readTlv 6#u8 l with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hc, rfl, rfl⟩ := h
  rw [(readTlv_sound hr).1, encOid, oidBytes_mkOid hc]

theorem readInt_sound {l c t : List U8} (h : readInt l = some (c, t)) :
    l = derTlv 2#u8 c ++ t ∧ minimalInt c = true := by
  unfold readInt at h
  rcases hr : readTlv 2#u8 l with _ | ⟨c', t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hm, rfl, rfl⟩ := h
  exact ⟨(readTlv_sound hr).1, hm⟩

theorem readAny_sound {l t : List U8} {v : AnyV} (h : readAny l = some (v, t)) :
    l = encAny v ++ t ∧ v.Der := by
  unfold readAny at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
  simp only at h
  split_ifs at h
  · rcases hr : readNull (b :: l') with _ | ⟨u, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    unfold readNull at hr
    rcases hn : readTlv 5#u8 (b :: l') with _ | ⟨_ | ⟨x, c⟩, t''⟩ <;> rw [hn] at hr <;> simp at hr
    subst hr
    exact ⟨(readTlv_sound hn).1, trivial⟩
  · rcases hr : readInt (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact readInt_sound hr
  · rcases hr : readTlv 4#u8 (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(readTlv_sound hr).1, trivial⟩
  · rcases hr : readBits 3#u8 (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨readBits_sound hr, trivial⟩
  · rcases hr : readOid (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨readOid_sound hr, trivial⟩

theorem readOptAny_sound {l t : List U8} {p : Option AnyV} (h : readOptAny l = some (p, t)) :
    l = encOpt encAny p ++ t ∧ ∀ v, p = some v → v.Der := by
  unfold readOptAny at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encOpt]
  · rcases hr : readAny (b :: l') with _ | ⟨v, t'⟩ <;> simp only [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hd⟩ := readAny_sound hr
    exact ⟨he, by simpa using hd⟩

theorem readAlgId_sound {l t : List U8} {o : high.asn1.ObjectId} {p : Option AnyV}
    (h : readAlgId l = some ((o, p), t)) :
    l = encAlgId o p ++ t ∧ ∀ v, p = some v → v.Der := by
  unfold readAlgId at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases ho : readOid body with _ | ⟨o', r⟩ <;> rw [ho] at h <;> simp only at h
  · simp at h
  rcases hp : readOptAny r with _ | ⟨p', _ | ⟨x, xs⟩⟩ <;> rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨hpe, hpd⟩ := readOptAny_sound hp
  refine ⟨?_, hpd⟩
  rw [(readTlv_sound hr).1, readOid_sound ho, hpe, encAlgId]
  simp

theorem readCtx_sound {α : Type} {tag : U8} {inner : List U8 → Option (α × List U8)}
    {e : α → List U8} (hi : ∀ l v t, inner l = some (v, t) → l = e v ++ t)
    {l t : List U8} {v : Option α} (h : readCtx tag inner l = some (v, t)) :
    l = encOpt e v ++ t := by
  unfold readCtx at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp only at h
    split_ifs at h
    · rcases hr : inner (b :: l') with _ | ⟨x, t'⟩ <;> rw [hr] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi _ _ _ hr
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem readExplicit_sound {α : Type} {tag : U8} {inner : List U8 → Option (α × List U8)}
    {e : α → List U8} (hi : ∀ l v t, inner l = some (v, t) → l = e v ++ t)
    {l t : List U8} {v : α} (h : readExplicit tag inner l = some (v, t)) :
    l = derTlv tag (e v) ++ t := by
  unfold readExplicit at h
  rcases hr : readTlv tag l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hb : inner body with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hb] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  rw [(readTlv_sound hr).1, hi _ _ _ hb, List.append_nil]

theorem readEnum_sound {vals : List Nat} {l t : List U8} {n : Nat}
    (h : readEnum vals l = some (n, t)) : l = encEnum n ++ t ∧ n ∈ vals := by
  unfold readEnum at h
  rcases hr : readInt l with _ | ⟨_ | ⟨b, _ | ⟨b', bs⟩⟩, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hm, rfl, rfl⟩ := h
  exact ⟨by rw [(readInt_sound hr).1, encEnum, byte_of_val], hm⟩

theorem whole_sound {α : Type} {R : List U8 → Option (α × List U8)} {e : α → List U8}
    (hR : ∀ l v t, R l = some (v, t) → l = e v ++ t) {l : List U8} {v : α}
    (h : whole R l = some v) : l = e v := by
  unfold whole at h
  rcases hr : R l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using hR _ _ _ hr

theorem readEcPkT_sound {l t : List U8} {k : EcPkV} (h : readEcPkT l = some (k, t)) :
    l = encEcPk k ++ t := by
  unfold readEcPkT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hv : readEnum [1] body with _ | ⟨n, r1⟩ <;> rw [hv] at h <;> simp only at h
  · simp at h
  rcases hk : readTlv 4#u8 r1 with _ | ⟨key, r2⟩ <;> rw [hk] at h <;> simp only at h
  · simp at h
  rcases hc : readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r2 with _ | ⟨c, r3⟩ <;>
    rw [hc] at h <;> simp only at h
  · simp at h
  rcases hp : readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3 with
    _ | ⟨pb, _ | ⟨y, ys⟩⟩ <;> rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hve, hvn⟩ := readEnum_sound hv
  simp only [List.mem_singleton] at hvn
  subst hvn
  have hce := readCtx_sound (e := fun o => derTlv 0xa0#u8 (encOid o))
    (fun l v t h => readExplicit_sound (fun l v t h => readOid_sound h) h) hc
  have hpe := readCtx_sound (e := fun c => derTlv 0xa1#u8 (encBits 3#u8 c))
    (fun l v t h => readExplicit_sound (fun l v t h => readBits_sound h) h) hp
  rw [(readTlv_sound hr).1, hve, (readTlv_sound hk).1, hce, hpe, encEcPk]
  simp

theorem readOakT_sound {l t : List U8} {k : OakV} (h : readOakT l = some (k, t)) :
    l = encOak k ++ t ∧ ∀ v, k.params = some v → v.Der := by
  unfold readOakT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hv : readEnum [0, 1] body with _ | ⟨n, r1⟩ <;> rw [hv] at h <;> simp only at h
  · simp at h
  rcases ha : readAlgId r1 with _ | ⟨⟨a, p⟩, r2⟩ <;> rw [ha] at h <;> simp only at h
  · simp at h
  rcases hk : readTlv 4#u8 r2 with _ | ⟨key, r3⟩ <;> rw [hk] at h <;> simp only at h
  · simp at h
  rcases hat : readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with _ | ⟨ats, r4⟩ <;>
    rw [hat] at h <;> simp only at h
  · simp at h
  rcases hp : readCtx 0x81#u8 (readBits 0x81#u8) r4 with _ | ⟨pb, _ | ⟨y, ys⟩⟩ <;>
    rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hae, had⟩ := readAlgId_sound ha
  have hate := readCtx_sound (e := derTlv 0xa0#u8) (fun l v t h => (readTlv_sound h).1) hat
  have hpe := readCtx_sound (e := encBits 0x81#u8) (fun l v t h => readBits_sound h) hp
  refine ⟨?_, had⟩
  rw [(readTlv_sound hr).1, (readEnum_sound hv).1, hae, (readTlv_sound hk).1, hate, hpe, encOak]
  simp

theorem readSpkiT_sound {l t : List U8} {v : (high.asn1.ObjectId × Option AnyV) × List U8}
    (h : readSpkiT l = some (v, t)) :
    l = encSpki v ++ t ∧ ∀ a, v.1.2 = some a → a.Der := by
  unfold readSpkiT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases ha : readAlgId body with _ | ⟨⟨a, p⟩, r⟩ <;> rw [ha] at h <;> simp only at h
  · simp at h
  rcases hk : readBits 3#u8 r with _ | ⟨k, _ | ⟨y, ys⟩⟩ <;> rw [hk] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hae, had⟩ := readAlgId_sound ha
  refine ⟨?_, had⟩
  rw [(readTlv_sound hr).1, hae, readBits_sound hk, encSpki]
  simp

/-- An `ECPrivateKey` rind reads is the DER encoding of what it read. -/
theorem readEcPk_der {l : List U8} {k : EcPkV} (h : readEcPk l = some k) : l = encEcPk k :=
  whole_sound (fun _ _ _ h => readEcPkT_sound h) h

/-- A PKCS#8 document rind reads is the DER encoding of what it read. -/
theorem readOak_der {l : List U8} {k : OakV} (h : readOak l = some k) :
    l = encOak k ∧ ∀ v, k.params = some v → v.Der := by
  unfold readOak whole at h
  rcases hr : readOakT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using readOakT_sound hr

/-- A `SubjectPublicKeyInfo` rind reads is the DER encoding of what it read. -/
theorem readSpki_der {l : List U8} {v : (high.asn1.ObjectId × Option AnyV) × List U8}
    (h : readSpki l = some v) : l = encSpki v ∧ ∀ a, v.1.2 = some a → a.Der := by
  unfold readSpki whole at h
  rcases hr : readSpkiT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using readSpkiT_sound hr

/-- An RSA public key `pkcs1_components` reads is the DER encoding of its
modulus and exponent, as nonnegative INTEGERs. -/
theorem pkcs1Components_der {l n e : List U8} (h : pkcs1Components l = some (n, e)) :
    l = encRsaPub (beNat n) (beNat e) := by
  unfold pkcs1Components at h
  rcases hr : readSig l with _ | ⟨n', e'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  obtain ⟨hn, he⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold readSig at hr
  rcases ht : readTlv 48#u8 l with _ | ⟨body, _ | ⟨y, ys⟩⟩ <;> rw [ht] at hr <;> simp only at hr
  all_goals try simp at hr
  rcases h1 : readInt body with _ | ⟨r, t1⟩ <;> rw [h1] at hr <;> simp only at hr
  · simp at hr
  rcases h2 : readInt t1 with _ | ⟨s, _ | ⟨z, zs⟩⟩ <;> rw [h2] at hr <;> simp at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hb1, hm1⟩ := readInt_sound h1
  obtain ⟨hb2, hm2⟩ := readInt_sound h2
  rw [(readTlv_sound ht).1, hb1, hb2, encRsaPub, ← derUInt_of_minimal hm1 hn,
    ← derUInt_of_minimal hm2 he]
  simp

/-- An `RSAPrivateKey` `private_components` reads is the DER encoding of a
two-prime key of the integers it returns, all nonnegative. -/
theorem privateComponents_der {l : List U8} {k : RsaPrivV} (h : privateComponents l = some k) :
    l = encRsaPriv k := by
  unfold privateComponents at h
  rcases hr : readRsaPriv l with _ | ⟨v, k'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨rfl, hn, he, hd, hp, hq, hdp, hdq, hqi⟩ := hc
  unfold readRsaPriv whole at hr
  rcases ht : readRsaPrivT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [ht] at hr <;> simp at hr
  subst hr
  unfold readRsaPrivT at ht
  rcases hb : readTlv 48#u8 l with _ | ⟨body, t⟩ <;> rw [hb] at ht <;> simp only at ht
  · simp at ht
  rcases hv : readEnum [0, 1] body with _ | ⟨v, r0⟩ <;> rw [hv] at ht <;> simp only at ht
  · simp at ht
  rcases h1 : readInt r0 with _ | ⟨n, r1⟩ <;> rw [h1] at ht <;> simp only at ht
  · simp at ht
  rcases h2 : readInt r1 with _ | ⟨e, r2⟩ <;> rw [h2] at ht <;> simp only at ht
  · simp at ht
  rcases h3 : readInt r2 with _ | ⟨d, r3⟩ <;> rw [h3] at ht <;> simp only at ht
  · simp at ht
  rcases h4 : readInt r3 with _ | ⟨p, r4⟩ <;> rw [h4] at ht <;> simp only at ht
  · simp at ht
  rcases h5 : readInt r4 with _ | ⟨q, r5⟩ <;> rw [h5] at ht <;> simp only at ht
  · simp at ht
  rcases h6 : readInt r5 with _ | ⟨dp, r6⟩ <;> rw [h6] at ht <;> simp only at ht
  · simp at ht
  rcases h7 : readInt r6 with _ | ⟨dq, r7⟩ <;> rw [h7] at ht <;> simp only at ht
  · simp at ht
  rcases h8 : readInt r7 with _ | ⟨qi, _ | ⟨z, zs⟩⟩ <;> rw [h8] at ht <;> simp at ht
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ht
  obtain ⟨hve, -⟩ := readEnum_sound hv
  obtain ⟨hb1, hm1⟩ := readInt_sound h1
  obtain ⟨hb2, hm2⟩ := readInt_sound h2
  obtain ⟨hb3, hm3⟩ := readInt_sound h3
  obtain ⟨hb4, hm4⟩ := readInt_sound h4
  obtain ⟨hb5, hm5⟩ := readInt_sound h5
  obtain ⟨hb6, hm6⟩ := readInt_sound h6
  obtain ⟨hb7, hm7⟩ := readInt_sound h7
  obtain ⟨hb8, hm8⟩ := readInt_sound h8
  simp only at hn he hd hp hq hdp hdq hqi
  rw [(readTlv_sound hb).1, hve, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, encRsaPriv]
  simp only
  rw [← derUInt_of_minimal hm1 hn, ← derUInt_of_minimal hm2 he, ← derUInt_of_minimal hm3 hd,
    ← derUInt_of_minimal hm4 hp, ← derUInt_of_minimal hm5 hq, ← derUInt_of_minimal hm6 hdp,
    ← derUInt_of_minimal hm7 hdq, ← derUInt_of_minimal hm8 hqi]
  simp

/-- What `pkcs8_private_components` accepts is DER but for its `attributes`,
whose contents are opaque octets: a `OneAsymmetricKey` of `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with NULL parameters and no public key,
whose private key is the DER `RSAPrivateKey` of the integers it returns. -/
theorem pkcs8PrivateComponents_der {l : List U8} {k : RsaPrivV}
    (h : pkcs8PrivateComponents l = some k) :
    ∃ o, l = encOak o ∧ o.alg ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] ∧
      o.params = some .null ∧ o.pub = none ∧ o.key = encRsaPriv k := by
  unfold pkcs8PrivateComponents at h
  rcases hp : decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with _ | o <;>
    rw [hp] at h <;> simp only at h
  · simp at h
  split_ifs at h with hpub
  unfold decodePkcs8 at hp
  rcases ho : readOak l with _ | o' <;> rw [ho] at hp <;> simp only at hp
  · simp at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨o', (readOak_der ho).1, hc.2.1, hc.2.2, hpub, privateComponents_der h⟩

/-- What `sec1::decode` accepts is DER: an `ECPrivateKey` on `curve`, or
naming none, holding the private key `sk` and public key `pk` it returns. -/
theorem decodeSec1_der {curve : high.asn1.ObjectId} {l sk : List U8} {pk : Option (List U8)}
    (h : decodeSec1 curve l = some (sk, pk)) :
    ∃ e, l = encEcPk e ∧ (e.curve = none ∨ e.curve = some curve) ∧ e.key = sk ∧ e.pub = pk := by
  unfold decodeSec1 at h
  rcases he : readEcPk l with _ | e <;> rw [he] at h <;> simp only at h
  · simp at h
  split_ifs at h with hcurve
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨e, readEcPk_der he, hcurve, rfl, rfl⟩

/-- What `sec1::decode_pkcs8` accepts is DER: a `OneAsymmetricKey` of
`id-ecPublicKey` with parameters `curve` and no public key, whose private key
is an `ECPrivateKey` on `curve`, or naming none, holding the private key `sk`
and public key `pk` it returns. -/
theorem decodeSec1Pkcs8_der {curve : high.asn1.ObjectId} {l sk : List U8} {pk : Option (List U8)}
    (h : decodeSec1Pkcs8 curve l = some (sk, pk)) :
    ∃ k e, l = encOak k ∧ k.alg = ecPublicKeyOid ∧ k.params = some (.oid curve) ∧ k.pub = none ∧
      k.key = encEcPk e ∧ (e.curve = none ∨ e.curve = some curve) ∧ e.key = sk ∧ e.pub = pk := by
  unfold decodeSec1Pkcs8 at h
  rcases hp : decodePkcs8 [ecPublicKeyOid] (some (.oid curve)) l with _ | k <;> rw [hp] at h <;>
    simp only at h
  · simp at h
  split_ifs at h with hpub
  unfold decodePkcs8 at hp
  rcases ho : readOak l with _ | k' <;> rw [ho] at hp <;> simp only at hp
  · simp at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  obtain ⟨e, he, hcurve, rfl, rfl⟩ := decodeSec1_der h
  exact ⟨k', e, (readOak_der ho).1, by simpa using hc.2.1, hc.2.2, hpub, he, hcurve, rfl, rfl⟩

/-! ## RFC 9881 private keys -/

/-- The three alternatives of RFC 9881's ML-DSA-PrivateKey. -/
inductive MlDsaV where
  | seed (ξ : List U8)
  | expanded (sk : List U8)
  | both (ξ sk : List U8)

/-- The two OCTET STRINGs must exhaust the SEQUENCE. -/
def readBoth (l : List U8) : Option (MlDsaV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readTlv 4#u8 body with
    | some (ξ, rest) =>
      match readTlv 4#u8 rest with
      | some (sk, []) => some (.both ξ sk, t)
      | _ => none
    | _ => none
  | _ => none

/-- The seed alone has the primitive context-specific tag [0]. -/
def readMlDsa (l : List U8) : Option (MlDsaV × List U8) :=
  match l with
  | [] => none
  | b :: _ =>
    if b = 128#u8 then
      match readTlv 128#u8 l with | some (ξ, t) => some (.seed ξ, t) | none => none
    else if b = 4#u8 then
      match readTlv 4#u8 l with | some (sk, t) => some (.expanded sk, t) | none => none
    else if b = 48#u8 then readBoth l else none

/-- RFC 9881 in OneAsymmetricKey with absent parameters. -/
def decodeMlDsa (oid : high.asn1.ObjectId) (l : List U8) : Option (MlDsaV × Option (List U8)) :=
  match decodePkcs8 [oid] none l with
  | some k => (whole readMlDsa k.key).map (·, k.pub)
  | none => none

/-- The CHOICE's contents. -/
def mlDsaV : high.signature.ml_dsa.PrivateKey → MlDsaV
  | .Seed ξ => .seed ξ.val
  | .Expanded sk => .expanded sk.val
  | .Both ξ sk => .both ξ.val sk.val

theorem read_private_key_spec (input : Slice U8) :
    high.signature.ml_dsa.read_private_key input ⦃ r => match r with
      | .Ok k => whole readMlDsa input.val = some (mlDsaV k)
      | .Err _ => whole readMlDsa input.val = none ⦄ := by
  have htag : high.signature.ml_dsa.SEED = 128#u8 := by
    simp only [high.signature.ml_dsa.SEED, high.asn1.Tag.CONTEXT_SPECIFIC]
  simp only [high.signature.ml_dsa.read_private_key, htag]
  rcases hp : input.val with _ | ⟨b, l⟩
  · simp [split_first_nil hp, core.option.Option.ok_or, whole, readMlDsa]
  · obtain ⟨s, hs, hsv⟩ := split_first_cons hp
    simp [hs, core.option.Option.ok_or]
    split
    · step with read_tlv_spec 128#u8 input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e
      · rcases hr : rest.val with _ | ⟨y, ys⟩ <;>
          simp_all +decide [end_eq, Takes, whole, readMlDsa, mlDsaV]
      · simp_all +decide [Takes, whole, readMlDsa]
    · step with read_octet_string_spec input as ⟨r, h⟩
      rcases r with ⟨c, rest⟩ | e
      · rcases hr : rest.val with _ | ⟨y, ys⟩ <;>
          simp_all +decide [end_eq, Takes, whole, readMlDsa, mlDsaV]
      · simp_all +decide [Takes, whole, readMlDsa]
    · step with read_seq_spec input as ⟨r, h⟩
      rcases r with ⟨body, after⟩ | e
      · simp only [bind_ok]
        step with read_octet_string_spec body as ⟨r, h2⟩
        rcases r with ⟨ξ, r2⟩ | e
        · simp only [bind_ok]
          step with read_octet_string_spec r2 as ⟨r, h3⟩
          rcases r with ⟨sk, r3⟩ | e
          · simp only [bind_ok, end_eq]
            rcases hr : r3.val with _ | ⟨y, ys⟩ <;> rcases ha : after.val with _ | ⟨z, zs⟩ <;>
              simp_all +decide [Takes, whole, readMlDsa, readBoth, mlDsaV]
          · simp_all +decide [Takes, whole, readMlDsa, readBoth]
        · simp_all +decide [Takes, whole, readMlDsa, readBoth]
      · simp_all +decide [Takes, whole, readMlDsa, readBoth]
    · have e128 : b ≠ 128#u8 := by rintro rfl; simp_all +decide
      have e4 : b ≠ 4#u8 := by rintro rfl; simp_all +decide
      have e48 : b ≠ 48#u8 := by rintro rfl; simp_all +decide
      simp [whole, readMlDsa, e128, e4, e48]

/-- `pkcs8::decode_curve`: a PKCS#8 document of RFC 8410's algorithm `oid`,
with absent parameters, whose private key is a second, complete DER document,
an OCTET STRING: its octets, and the public key's, if there is one. -/
def decodeCurve (oid : high.asn1.ObjectId) (l : List U8) : Option (List U8 × Option (List U8)) :=
  match decodePkcs8 [oid] none l with
  | some k => (whole (readTlv 4#u8) k.key).map (·, k.pub)
  | none => none

theorem decode_curve_spec (der : Slice U8) (oid : high.asn1.ObjectId) :
    high.pkcs8.decode_curve der oid ⦃ r => match r with
      | .Ok (k, pub) => decodeCurve oid der.val = some (k.val, pub.map (·.val))
      | .Err _ => decodeCurve oid der.val = none ⦄ := by
  unfold high.pkcs8.decode_curve
  step as ⟨s, hs⟩
  step with pkcs8_decode_spec der s none as ⟨r, hr⟩
  have h : s.val = [oid] := by rw [hs]; rfl
  rw [h] at hr
  rcases r with k | e
  · obtain ⟨ats, hr⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.pkcs8.Key.into_parts,
      uncurry_apply_pair, high.pkcs8.read_curve_private_key]
    step with read_octet_string_spec k.private_key as ⟨r2, h2⟩
    rcases r2 with ⟨c, rest⟩ | e
    · simp only [bind_ok, end_eq]
      rcases hc : rest.val with _ | ⟨y, ys⟩ <;>
        simp_all [decodeCurve, keyV, Takes, whole, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp_all [decodeCurve, keyV, Takes, whole, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [decodeCurve]

theorem ml_dsa_decode_pkcs8_spec (der : Slice U8) (oid : high.asn1.ObjectId) :
    high.signature.ml_dsa.decode_pkcs8 der oid ⦃ r => match r with
      | .Ok (k, pub) => decodeMlDsa oid der.val = some (mlDsaV k, pub.map (·.val))
      | .Err _ => decodeMlDsa oid der.val = none ⦄ := by
  unfold high.signature.ml_dsa.decode_pkcs8
  step as ⟨s, hs⟩
  step with pkcs8_decode_spec der s none as ⟨r, hr⟩
  have h : s.val = [oid] := by rw [hs]; rfl
  rw [h] at hr
  rcases r with k | e
  · obtain ⟨ats, hr⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.pkcs8.Key.into_parts,
      uncurry_apply_pair]
    step with read_private_key_spec k.private_key as ⟨r2, hr2⟩
    rcases r2 <;>
      simp_all [decodeMlDsa, keyV, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [decodeMlDsa]

/-- Inner DER bytes, independent of the outer PKCS#8 version and attributes. -/
def encMlDsa : MlDsaV → List U8
  | .seed ξ => derTlv 128#u8 ξ
  | .expanded sk => derTlv 4#u8 sk
  | .both ξ sk => derTlv 48#u8 (derTlv 4#u8 ξ ++ derTlv 4#u8 sk)

theorem readMlDsa_sound {l t : List U8} {v : MlDsaV} (h : readMlDsa l = some (v, t)) :
    l = encMlDsa v ++ t := by
  rcases l with _ | ⟨b, l⟩
  · simp [readMlDsa] at h
  simp only [readMlDsa] at h
  split_ifs at h
  · rcases hr : readTlv 128#u8 (b :: l) with _ | ⟨ξ, r⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (readTlv_sound hr).1
  · rcases hr : readTlv 4#u8 (b :: l) with _ | ⟨sk, r⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (readTlv_sound hr).1
  · unfold readBoth at h
    rcases he : readTlv 48#u8 (b :: l) with _ | ⟨body, r⟩ <;> rw [he] at h <;> simp only at h
    · simp at h
    rcases hs : readTlv 4#u8 body with _ | ⟨ξ, rest⟩ <;> rw [hs] at h <;> simp only at h
    · simp at h
    rcases hk : readTlv 4#u8 rest with _ | ⟨sk, _ | ⟨y, ys⟩⟩ <;> rw [hk] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(readTlv_sound he).1, (readTlv_sound hs).1, (readTlv_sound hk).1, List.append_nil, encMlDsa]

/-- Successful decoding accounts for every byte of both DER layers. -/
theorem decodeMlDsa_der {oid : high.asn1.ObjectId} {l : List U8} {v : MlDsaV} {pub : Option (List U8)}
    (h : decodeMlDsa oid l = some (v, pub)) :
    ∃ k, l = encOak k ∧ k.alg = oid ∧ k.params = none ∧ (k.version = 0 → k.pub = none) ∧
      k.key = encMlDsa v ∧ k.pub = pub := by
  unfold decodeMlDsa decodePkcs8 at h
  rcases ho : readOak l with _ | k <;> rw [ho] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, hv, rfl, rfl⟩ := h
  exact ⟨k, (readOak_der ho).1, by simpa using hc.2.1, hc.2.2, hc.1,
    whole_sound (fun _ _ _ h => readMlDsa_sound h) hv, rfl⟩

/-! ## RFC 9881 public keys -/

theorem ml_dsa_decode_spki_spec (der : Slice U8) (oid : high.asn1.ObjectId) :
    high.signature.ml_dsa.decode_spki der oid ⦃ r => match r with
      | .Ok s => decodeSpki [oid] none der.val = some s.val
      | .Err _ => decodeSpki [oid] none der.val = none ⦄ := by
  unfold high.signature.ml_dsa.decode_spki
  step as ⟨s, hs⟩
  have h : s.val = [oid] := by rw [hs]; rfl
  step with spki_decode_spec der s none as ⟨r, hr⟩
  rw [h] at hr
  rcases r <;> simpa using hr

/-- What `decodeSpki` accepts for one algorithm with absent parameters is
exactly that `SubjectPublicKeyInfo`'s DER around the key it returns. -/
theorem decodeSpki_der {oid : high.asn1.ObjectId} {l k : List U8}
    (h : decodeSpki [oid] none l = some k) : l = encSpki ((oid, none), k) := by
  unfold decodeSpki at h
  rcases hr : readSpki l with _ | ⟨⟨a, p⟩, k'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [List.mem_singleton] at hc
  obtain ⟨rfl, rfl⟩ := hc
  cases h
  exact (readSpki_der hr).1

end rind.der
