import Rind.Der.EcdsaSig
open Aeneas Aeneas.Std Result rind.spec

/-!
# DER key containers

The key containers rind loads, through the translation every target links,
`Rind.Der.Funs`: SEC 1's `ECPrivateKey` (RFC 5915), alone or in PKCS#8's
`OneAsymmetricKey` (RFC 5958), as `sec1::decode` and `decode_pkcs8` read
them; a `SubjectPublicKeyInfo` (RFC 5280), as `spki::decode` reads it; and an
RSA public key, PKCS#1's `RSAPublicKey` (RFC 8017) alone or in a
`SubjectPublicKeyInfo`, as `rsa::pkcs1_components` and `spki_components` read
it. Its usizes are Aeneas's, of either width.

The first part states each function as a pure reader over byte lists, built
on `EcdsaSig.lean`'s `readLen`, `readTlv`, and `readInt`: each returns `ok`
on every input, so no input panics or diverges, and its work is a fixed
number of steps over the input, with no loop but `ObjectId::is_one_of`'s over
the algorithms its caller names and `Integer::into_usize`'s over at most a
usize's bytes. The second states DER, X.690's distinguished encoding, of each
container as an encoder, and proves that what each reader accepts is exactly
that encoding of what it returns, so no two encodings of a key are accepted:
the minimal lengths and integers `EcdsaSig.lean` proves, no trailing octets
at any level, a BIT STRING with no unused bits, an empty NULL, and the
algorithm, its parameters, and the curve compared whole. A PKCS#8 document's
`attributes`, which rind skips as aws-lc does, are opaque octets under their
tag and length.
-/

namespace rind.der

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

/-! ## Readers -/

deriving instance DecidableEq for high.asn1.ObjectId

/-- The `ObjectId` rind keeps for content octets `c`, at most 16 of them:
`c` padded with zeros, and its length. -/
def mkOid (c : List U8) : high.asn1.ObjectId :=
  { buf := Array.from ((c ++ List.replicate 16 0#u8).take 16) (by simp)
    used := UScalar.ofNat (min c.length 16) (by simp [UScalar.cMax, UScalar.rMax]; right; decide) }

theorem mkOid_eq {c : List U8} (hc : c.length ≤ 16) (b : Std.Array U8 16#usize) (u : Usize)
    (hb : b.val = c ++ List.replicate (16 - c.length) 0#u8) (hu : u.val = c.length) :
    mkOid c = { buf := b, used := u } := by
  simp only [mkOid, high.asn1.ObjectId.mk.injEq]
  constructor
  · apply Std.Array.ext
    rw [Array.from_val, hb, List.take_append, List.take_of_length_le hc, List.take_replicate,
      Nat.min_eq_left (by omega)]
  · apply UScalar.eq_of_val_eq
    simp [hu, Nat.min_eq_left hc]

theorem setSlice_zeros {c : List U8} (hc : c.length ≤ 16) :
    (List.replicate 16 0#u8).setSlice! 0 c = c ++ List.replicate (16 - c.length) 0#u8 := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero,
    Nat.min_eq_left hc, List.take_of_length_le (le_refl _), Nat.zero_add, List.drop_replicate]

theorem mkOid_inj {c d : List U8} (hc : c.length ≤ 16) (hd : d.length ≤ 16) :
    mkOid c = mkOid d ↔ c = d := by
  constructor
  · intro h
    have hb := congrArg (fun o => o.buf.val.take o.used.val) h
    simp only [mkOid, Array.from_val, UScalar.ofNat, UScalar.ofNatCore_val_eq] at hb
    simpa [List.take_take, Nat.min_eq_left hc, Nat.min_eq_left hd, List.take_append_of_le_length] using hb
  · rintro rfl; rfl


/-- `BitString::parse_with_tag`: contents whose first octet, the count of
unused bits, is 0, and the octets after it. -/
def readBits (tag : U8) (l : List U8) : Option (List U8 × List U8) :=
  match readTlv tag l with
  | some (b :: c, t) => if b.val = 0 then some (c, t) else none
  | _ => none

/-- `ObjectId::parse`: an OBJECT IDENTIFIER of at most 16 content octets,
kept as given. -/
def readOid (l : List U8) : Option (high.asn1.ObjectId × List U8) :=
  match readTlv 6#u8 l with
  | some (c, t) => if c.length ≤ 16 then some (mkOid c, t) else none
  | none => none

/-- `Null::parse`: a NULL with no contents. -/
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

/-- `Any::parse`: one of the five types its first octet tags. -/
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

/-- `Option<Any>::parse`: absent exactly when nothing is left. -/
def readOptAny (l : List U8) : Option (Option AnyV × List U8) :=
  match l with
  | [] => some (none, [])
  | _ :: _ =>
    match readAny l with
    | some (v, t) => some (some v, t)
    | none => none

/-- `AlgorithmIdentifier::parse`: a SEQUENCE of an OBJECT IDENTIFIER and,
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

/-- `Context::parse_with_tag`: what `inner` reads if the next octet is `tag`,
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

/-- An `asn1_enum!`'s `parse`: an INTEGER of one content octet among `vals`,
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

/-- `EcPrivateKey::from_bytes`: a SEQUENCE, with nothing after it, of
version 1, the private key's OCTET STRING, an `[0] EXPLICIT` curve, and an
`[1] EXPLICIT` public key's BIT STRING, the last two optional. -/
def readEcPk (l : List U8) : Option EcPkV :=
  match readTlv 48#u8 l with
  | some (body, []) =>
    match readEnum [1] body with
    | some (_, r1) =>
      match readTlv 4#u8 r1 with
      | some (k, r2) =>
        match readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r2 with
        | some (c, r3) =>
          match readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3 with
          | some (pb, []) => some ⟨k, c, pb⟩
          | _ => none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- The fields of RFC 5958's `OneAsymmetricKey`. -/
structure OakV where
  version : Nat
  alg : high.asn1.ObjectId
  params : Option AnyV
  key : List U8
  attrs : Option (List U8)
  pub : Option (List U8)

/-- `OneAsymmetricKey::from_bytes`: a SEQUENCE, with nothing after it, of
version 0 or 1, the `AlgorithmIdentifier`, the private key's OCTET STRING,
`[0] IMPLICIT` attributes, opaque octets, and an `[1] IMPLICIT` public key's
BIT STRING, the last two optional. -/
def readOak (l : List U8) : Option OakV :=
  match readTlv 48#u8 l with
  | some (body, []) =>
    match readEnum [0, 1] body with
    | some (v, r1) =>
      match readAlgId r1 with
      | some ((a, p), r2) =>
        match readTlv 4#u8 r2 with
        | some (k, r3) =>
          match readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with
          | some (ats, r4) =>
            match readCtx 0x81#u8 (readBits 0x81#u8) r4 with
            | some (pb, []) => some ⟨v, a, p, k, ats, pb⟩
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- `SubjectPublicKeyInfo::from_bytes`: a SEQUENCE, with nothing after it,
of the `AlgorithmIdentifier` and the key's BIT STRING. -/
def readSpki (l : List U8) : Option ((high.asn1.ObjectId × Option AnyV) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, []) =>
    match readAlgId body with
    | some (a, r) =>
      match readBits 3#u8 r with
      | some (k, []) => some (a, k)
      | _ => none
    | none => none
  | _ => none

/-! ## The translation -/

theorem split_first_nil {T : Type} {s : Slice T} (h : s.val = []) :
    core.slice.Slice.split_first s = ok none := by
  unfold core.slice.Slice.split_first
  split <;> rename_i h' <;> simp_all

/-- A parser's result `x` on input `l` is what reader `R` makes of `l`, the
value seen through `f`: the same value and rest when it parses, and a
refusal when it does not. -/
def Reads {T α : Type} (R : List U8 → Option (α × List U8)) (f : T → α) (l : List U8)
    (x : core.result.Result T high.asn1.Error × high.asn1.Parser) : Prop :=
  match x.1 with
  | .Ok v => R l = some (f v, x.2.input.val)
  | .Err _ => R l = none

theorem octets_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.OctetString.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readTlv tag) (·.octets.val) p.input.val x ⦄ := by
  unfold high.asn1.OctetString.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e <;> simp_all [Reads]

theorem setof_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.SetOf.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readTlv tag) (·.elements.val) p.input.val x ⦄ := by
  unfold high.asn1.SetOf.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e <;> simp_all [Reads]

theorem bits_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.BitString.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readBits tag) (·.octets.val) p.input.val x ⦄ := by
  unfold high.asn1.BitString.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    rcases hb : body.val with _ | ⟨b, c⟩
    · simp [split_first_nil hb, Reads, readBits, h1, hb]
    · obtain ⟨t, ht, htv⟩ := split_first_cons hb
      simp [ht]
      split
      · rename_i hm
        simp_all [Reads, readBits]
        rfl
      · rename_i hm
        have hb0 : b.val ≠ 0 := fun h => hm (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp_all [Reads, readBits]
  · simp_all [Reads, readBits]

theorem null_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.Null.Insts.RindHighAsn1Type p
      ⦃ x => Reads readNull (fun _ => ()) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.Null.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.NULL, bind_ok, high.asn1.Null.Insts.RindHighAsn1Type.parse_with_tag]
  step with take_spec p 5#u8 as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    rcases hb : body.val with _ | ⟨b, c⟩
    · simp [core.slice.Slice.is_empty, Slice.length, hb, Reads, readNull, h1]
    · simp [core.slice.Slice.is_empty, Slice.length, hb, Reads, readNull, h1]
  · simp_all [Reads, readNull]

theorem oid_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.ObjectId.Insts.RindHighAsn1Type p
      ⦃ x => Reads readOid id p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.ObjectId.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.OBJECT_ID, bind_ok, high.asn1.ObjectId.Insts.RindHighAsn1Type.parse_with_tag]
  step with take_spec p 6#u8 as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, back, hs, hback⟩
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
    have hsl : s.val = List.replicate 16 0#u8 := by simp [hs]
    by_cases hl : body.val.length ≤ 16
    · have hl' : (Slice.len body).val ≤ s.length := by simp [Slice.length, hsl, hl]
      simp only [hl', ↓reduceIte, bind_ok, core.slice.Slice.copy_from_slice]
      have hslen : s.val.length = 16 := by simp [hsl]
      simp [hback, Array.from_slice, Reads, readOid, h1, hl, -List.replicate_succ]
      have hc : ∀ h, (Slice.from (List.take body.val.length s.val) h).len = body.len := by
        intro h; apply UScalar.eq_of_val_eq; simp [hslen, hl]
      simp only [hc, ↓reduceIte, bind_ok]
      simp [hslen, -List.replicate_succ]
      exact mkOid_eq hl _ _ (by rw [Array.from_val, hsl, setSlice_zeros hl]) (by simp)
    · have hl' : ¬ body.val.length ≤ s.val.length := by simp [hsl, hl]
      simp [hl', Reads, readOid, h1, hl]
  · simp_all [Reads, readOid]

theorem int_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.Integer.Insts.RindHighAsn1Type p
      ⦃ x => Reads readInt (·.twos_complement.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, bind_ok]
  apply WP.spec_mono (integer_parse_spec p)
  rintro ⟨r, q⟩ h
  rcases r <;> simpa [Reads] using h

theorem octets_default_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.OctetString.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readTlv 4#u8) (·.octets.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.OctetString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.OCTET_STRING, bind_ok]
  exact octets_spec p 4#u8

theorem bits_default_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.BitString.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readBits 3#u8) (·.octets.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.BitString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.BIT_STRING, bind_ok]
  exact bits_spec p 3#u8

/-- What an `Any` keeps of each variant. -/
def anyV : high.asn1.Any → AnyV
  | .Null _ => .null
  | .Integer i => .int i.twos_complement.val
  | .OctetString o => .octets o.octets.val
  | .BitString b => .bits b.octets.val
  | .ObjectId o => .oid o

theorem any_spec (p : high.asn1.Parser) (t : U8) :
    high.asn1.Any.Insts.RindHighAsn1Type.parse_with_tag p t
      ⦃ x => Reads readAny anyV p.input.val x ⦄ := by
  unfold high.asn1.Any.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readAny, hp]
  · simp [List.head?]
    split
    · step with null_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with int_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with octets_default_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with bits_default_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with oid_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · have e5 : b ≠ 5#u8 := by rintro rfl; simp_all +decide
      have e2 : b ≠ 2#u8 := by rintro rfl; simp_all +decide
      have e4 : b ≠ 4#u8 := by rintro rfl; simp_all +decide
      have e3 : b ≠ 3#u8 := by rintro rfl; simp_all +decide
      have e6 : b ≠ 6#u8 := by rintro rfl; simp_all +decide
      simp [Reads, readAny, e5, e2, e4, e3, e6]

theorem opt_any_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default
        (core.option.Option.Insts.RindHighAsn1Type high.asn1.Any.Insts.RindHighAsn1Type) p
      ⦃ x => Reads readOptAny (Option.map anyV) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, core.option.Option.Insts.RindHighAsn1Type.TAG,
    high.asn1.Any.Insts.RindHighAsn1Type.TAG, bind_ok,
    core.option.Option.Insts.RindHighAsn1Type.parse_with_tag, high.asn1.Parser.left]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · have h0 : ¬ Slice.len p.input > 0#usize := by scalar_tac
    simp [h0, Reads, readOptAny, hp]
  · have h0 : Slice.len p.input > 0#usize := by scalar_tac
    simp only [h0, ↓reduceIte]
    step with any_spec p 0#u8 as ⟨r, p1, h1⟩
    rcases r <;> simp_all [Reads, readOptAny]

theorem algid_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type p
      ⦃ x => Reads readAlgId (fun a => (a.algorithm, a.parameters.map anyV)) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default,
    high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with oid_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with o | e
    · step with opt_any_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with a | e
      · rcases hp3 : p3.input.val with _ | ⟨y, ys⟩ <;>
          simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readAlgId]
      · simp_all [Reads, readAlgId]
    · simp_all [Reads, readAlgId]
  · simp_all [Reads, readAlgId]

theorem ctx_implicit_spec {T α : Type} (ID : U8) (inst : high.asn1.Type T)
    (R : List U8 → Option (α × List U8)) (f : T → α) (tag : U8) (p : high.asn1.Parser)
    (hi : inst.parse_with_tag p tag ⦃ x => Reads R f p.input.val x ⦄) :
    high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag ID false inst p tag
      ⦃ x => Reads (readCtx tag R) (fun c => Option.map f c.1) p.input.val x ⦄ := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readCtx, hp]
  · by_cases hb : tag = b
    · subst hb
      simp [List.head?, high.asn1.Tag.acceptable]
      step with hi as ⟨r, p1, h1⟩
      rcases r <;> simp_all [Reads, readCtx]
    · simp [List.head?, high.asn1.Tag.acceptable, hb, Reads, readCtx, Ne.symm hb, hp]

theorem ctx_explicit_spec {T α : Type} (ID : U8) (inst : high.asn1.Type T)
    (R : List U8 → Option (α × List U8)) (f : T → α) (tag : U8) (p : high.asn1.Parser)
    (hi : ∀ q : high.asn1.Parser, inst.parse q ⦃ x => Reads R f q.input.val x ⦄) :
    high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag ID true inst p tag
      ⦃ x => Reads (readCtx tag (readExplicit tag R)) (fun c => Option.map f c.1) p.input.val x ⦄ := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readCtx, hp]
  · by_cases hb : tag = b
    · subst hb
      simp [List.head?, high.asn1.Tag.acceptable, high.asn1.Parser.descend]
      step with take_spec p tag as ⟨x1, h1⟩
      obtain ⟨r, p1⟩ := x1
      rcases r with ⟨tg, body⟩ | e
      · simp only at h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
        step with hi { input := body } as ⟨r2, p2, h2⟩
        rcases r2 with v | e
        · rcases hp2 : p2.input.val with _ | ⟨y, ys⟩ <;>
            simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readCtx, readExplicit]
        · simp_all [Reads, readCtx, readExplicit]
      · simp_all [Reads, readCtx, readExplicit]
    · simp [List.head?, high.asn1.Tag.acceptable, hb, Reads, readCtx, Ne.symm hb, hp]

theorem ctx_tag_ecpk_curve :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 0#u8 true high.asn1.ObjectId.Insts.RindHighAsn1Type
      = ok 0xa0#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp [high.asn1.Tag.context, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED, lift]
  decide

theorem ctx_tag_ecpk_pub :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 1#u8 true high.asn1.BitString.Insts.RindHighAsn1Type
      = ok 0xa1#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp [high.asn1.Tag.context, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED, lift]
  decide

theorem ctx_tag_oak_attrs :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 0#u8 false high.asn1.SetOf.Insts.RindHighAsn1Type
      = ok 0xa0#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp only [high.asn1.Tag.context, high.asn1.Tag.constructed, high.asn1.Tag.CONTEXT_SPECIFIC,
    high.asn1.Tag.CONSTRUCTED, high.asn1.SetOf.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SET, lift,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp_all +decide
  · simp +decide

theorem ctx_tag_oak_pub :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 1#u8 false high.asn1.BitString.Insts.RindHighAsn1Type
      = ok 0x81#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp only [high.asn1.Tag.context, high.asn1.Tag.constructed, high.asn1.Tag.CONTEXT_SPECIFIC,
    high.asn1.Tag.CONSTRUCTED, high.asn1.BitString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.BIT_STRING, lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp_all +decide
  · simp +decide

end rind.der
