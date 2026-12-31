-- Copyright 2015--2019 INRIA and Microsoft Corporation
-- SPDX-License-Identifier: Apache-2.0

module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-!
# DER from EverParse's ASN1*

A transliteration of the definitions rind's key and signature theorems need from
EverParse's formalization of X.690's DER in F*, ASN1* (Ni, Delignat-Lavaud,
Fournet, Ramananandro and Swamy, CPP 2023), at
https://github.com/project-everest/everparse/tree/de81a0f33893b61309ee78c583f47bf35b7648e8/src/ASN1,
over its parser combinators in `src/lowparse` there. Each definition names the
F* it restates, and keeps its steps.

A parser reads a value from the front of its input, and says how many bytes it
read. There, each is indexed by a kind and carries a proof that no two inputs
give one value; here, both are left out, as are casts, `weaken`, and the
`squash` arguments, none of which changes what a parser returns. A `U32.t` is
a `Nat`: every one here is below 2^32 as F* proves. A sequence's items are the
`PLAIN` and `OPTION` ones only, without `DEFAULT`, and hold their parsers
rather than a syntax the interpreter turns into those parsers.
-/

namespace rind.spec.everparse

abbrev Bytes := List U8

/-! ## `LowParse.Tot.*` -/

/-- `bare_parser`: a value and the number of bytes consumed. -/
abbrev Parser (α : Type) := Bytes → Option (α × Nat)

variable {α β γ : Type}

/-- `parse_ret`. -/
def parseRet (v : α) : Parser α := fun _ => some (v, 0)

/-- `fail_parser`. -/
def failParser : Parser α := fun _ => none

/-- `parse_empty`. -/
def parseEmpty : Parser Unit := parseRet ()

/-- `parse_u8`. -/
def parseU8 : Parser U8
  | [] => none
  | b :: _ => some (b, 1)

/-- `parse_all_bytes`. -/
def parseAllBytes : Parser Bytes := fun b => some (b, b.length)

/-- `and_then`. -/
def andThen (p : Parser α) (q : α → Parser β) : Parser β := fun b =>
  match p b with
  | some (v, l) =>
    match q v (b.drop l) with
    | some (w, m) => some (w, l + m)
    | none => none
  | none => none

/-- `parse_synth`. -/
def parseSynth (p : Parser α) (f : α → β) : Parser β := fun b =>
  match p b with
  | some (v, l) => some (f v, l)
  | none => none

/-- `nondep_then`. -/
def nondepThen (p : Parser α) (q : Parser β) : Parser (α × β) :=
  andThen p fun v => parseSynth q fun w => (v, w)

/-- `parse_filter`. -/
def parseFilter (p : Parser α) (f : α → Bool) : Parser α := fun b =>
  match p b with
  | some (v, l) => if f v then some (v, l) else none
  | none => none

/-- `parse_list`: values until the input ends, each of at least one byte. -/
def parseList (p : Parser α) (b : Bytes) : Option (List α × Nat) :=
  if _ : b.length = 0 then some ([], 0)
  else
    match p b with
    | none => none
    | some (v, n) =>
      if _ : n = 0 then none
      else
        match parseList p (b.drop n) with
        | some (vs, m) => some (v :: vs, n + m)
        | none => none
termination_by b.length
decreasing_by simp only [List.length_drop]; omega

/-- `parse_defaultable`: the default, if there is one, for an empty input. -/
def parseDefaultable (d : Option α) (p : Parser α) : Parser α := fun b =>
  match d with
  | none => p b
  | some v => if b.length = 0 then some (v, 0) else p b

/-- `parse_vlgen_weak`: a length, then a value of exactly that many bytes. -/
def parseVlgenWeak (pk : Parser Nat) (p : Parser α) : Parser α := fun b =>
  match pk b with
  | none => none
  | some (len, sz) =>
    if b.length < sz + len then none
    else
      match p ((b.drop sz).take len) with
      | some (x, consumed) => if consumed = len then some (x, sz + len) else none
      | none => none

/-- `FStar.Endianness.be_to_n`. -/
def beToN (b : Bytes) : Nat := b.foldl (fun n x => x.val + 256 * n) 0

/-- `parse_bounded_integer`: `sz` big-endian bytes. -/
def parseBoundedInteger (sz : Nat) : Parser Nat := fun b =>
  if b.length < sz then none else some (beToN (b.take sz), sz)

/-- `der_length_payload_size_of_tag`. -/
def derLengthPayloadSizeOfTag (x : U8) : Nat :=
  if x.val ≤ 128 ∨ x.val = 255 then 0 else x.val - 128

/-- `parse_der_length_payload32_bare`. -/
def parseDerLengthPayload32 (x : U8) : Parser Nat := fun b =>
  if x.val < 128 then some (x.val, 0)
  else if x.val = 128 ∨ x.val = 255 then none
  else if x.val = 129 then
    match parseU8 b with
    | none => none
    | some (z, consumed) => if z.val < 128 then none else some (z.val, consumed)
  else
    match parseBoundedInteger (x.val - 128) b with
    | none => none
    | some (z, consumed) =>
      if z ≥ 2 ^ (8 * (x.val - 128 - 1)) then some (z, consumed) else none

/-! ## `ASN1.Spec.LengthU32` -/

/-- `parse_asn1_length_u32_t`, which is `parse_bounded_der_length32` from 0,
whose payload is 0 bytes, to 4294967295, whose payload is 4. -/
def parseAsn1Length : Parser Nat := fun b =>
  match parseU8 b with
  | none => none
  | some (x, consumed) =>
    if derLengthPayloadSizeOfTag x ≤ 4 then
      match parseDerLengthPayload32 x (b.drop consumed) with
      | some (y, m) => if y ≤ 4294967295 then some (y, consumed + m) else none
      | none => none
    else none

/-! ## `ASN1.Base` and `ASN1.Spec.IdentifierU32` -/

/-- `asn1_id_class_t`. -/
inductive Class where
  | universal | application | contextSpecific | «private»
  deriving DecidableEq

/-- `asn1_id_flag_t`. -/
inductive Flag where
  | primitive | constructed
  deriving DecidableEq

/-- `asn1_id_t`. -/
structure Id where
  cls : Class
  flag : Flag
  value : Nat
  deriving DecidableEq

/-- `decode_asn1_identifier_class'`. -/
def decodeClass (buf : U8) : Class :=
  match buf.val / 2 ^ 6 with
  | 0 => .universal
  | 1 => .application
  | 2 => .contextSpecific
  | _ => .private

/-- `decode_asn1_identifier_flag'`. -/
def decodeFlag (buf : U8) : Flag :=
  if buf.val / 2 ^ 5 % 2 = 0 then .primitive else .constructed

/-- `update_state`: `state << 7 | b`, for a `b` below 128. -/
def updateState (state b : Nat) : Nat := state * 2 ^ 7 + b

/-- `parse_asn1_identifier_loop`, at `3 - i` there: `parse_asn1_identifier_tail`
at 0, and `parse_asn1_identifier_loop'` above. -/
def parseIdentifierLoop : Nat → Nat → U8 → Parser Nat
  | 0, state, buf =>
    if buf.val < 128 then
      if state < 2 ^ (32 - 7) then parseRet (updateState state buf.val) else failParser
    else failParser
  | i + 1, state, buf =>
    if buf.val < 128 then parseRet (updateState state buf.val)
    else andThen parseU8 (parseIdentifierLoop i (updateState state (buf.val - 128)))

/-- `parse_asn1_identifier_head'`. -/
def parseIdentifierHead' (state : Nat) : Parser Nat :=
  andThen parseU8 (parseIdentifierLoop 3 state)

/-- `parse_asn1_identifier_head`. -/
def parseIdentifierHead (buf : U8) : Parser Nat :=
  if buf.val < 128 then (if buf.val < 31 then failParser else parseRet buf.val)
  else if buf.val - 128 = 0 then failParser
  else parseIdentifierHead' (buf.val - 128)

/-- `parse_asn1_identifier_head_alt`. -/
def parseIdentifierHeadAlt (buf : U8) : Parser Nat :=
  if buf.val < 128 then parseRet buf.val
  else if buf.val - 128 = 0 then failParser
  else parseIdentifierHead' (buf.val - 128)

/-- `parse_asn1_identifier_first'`. -/
def parseIdentifierFirst' (b : Nat) : Parser Nat :=
  if b < 31 then parseRet b else andThen parseU8 parseIdentifierHead

/-- `parse_asn1_identifier_first`. -/
def parseIdentifierFirst (buf : U8) : Parser Id :=
  parseSynth (parseIdentifierFirst' (buf.val % 32)) (Id.mk (decodeClass buf) (decodeFlag buf))

/-- `parse_asn1_identifier_U32`. -/
def parseIdentifierU32 : Parser Id := andThen parseU8 parseIdentifierFirst

/-- `parse_asn1_identifier_U32_alt`. -/
def parseIdentifierU32Alt : Parser Nat := andThen parseU8 parseIdentifierHeadAlt

/-! ## `ASN1.Spec.Content.*` -/

/-- `asn1_bitstring_t`. -/
structure BitString where
  unused : Nat
  bytes : Bytes
  deriving DecidableEq

/-- `filter_asn1_bitstring_payload`. -/
def filterBitStringPayload (u : Nat) (b : Bytes) : Bool :=
  if u = 0 then true
  else match b.getLast? with
    | some last => last.val % 2 ^ u = 0
    | none => false

/-- `parse_asn1_bitstring`. -/
def parseBitString : Parser BitString :=
  andThen (parseFilter parseU8 fun u => decide (u.val ≤ 7)) fun u =>
    parseSynth (parseFilter parseAllBytes (filterBitStringPayload u.val)) (BitString.mk u.val)

/-- `parse_asn1_null`. -/
def parseNull : Parser Unit := parseEmpty

/-- `parse_asn1_octetstring`. -/
def parseOctetString : Parser Bytes := parseAllBytes

/-- `decode_OIDU32_head`. -/
def decodeOidHead (buf : U8) : Nat × Nat :=
  if buf.val < 40 then (0, buf.val)
  else if buf.val < 80 then (1, buf.val - 40)
  else (2, buf.val - 80)

/-- `parse_asn1_OIDU32`. -/
def parseOid : Parser (List Nat) :=
  parseSynth (nondepThen parseU8 (parseList parseIdentifierU32Alt)) fun (buf, tl) =>
    (decodeOidHead buf).1 :: (decodeOidHead buf).2 :: tl

/-- `valid_unsigned_repr`. -/
def validUnsignedRepr : Bytes → Bool
  | [] => false
  | [_] => true
  | c0 :: c1 :: _ => !((c0.val = 0 && c1.val < 128) || (c0.val = 255 && 127 < c1.val))

/-- `mk_integer'`. -/
def mkInteger (b : Bytes) : Int :=
  if beToN b < 2 ^ (8 * b.length - 1) then beToN b else beToN b - 2 ^ (8 * b.length)

/-- `parse_untagged_bounded_integer`. -/
def parseUntaggedBoundedInteger (bound : Nat) : Parser Int := fun b =>
  if b.length > bound then none
  else if validUnsignedRepr b then some (mkInteger b, b.length)
  else none

/-! ## `ASN1.Spec.ILC` -/

/-- `parse_asn1_LC`. -/
def parseLC (p : Parser α) : Parser α := parseVlgenWeak parseAsn1Length p

/-- `parse_asn1_ILC`. -/
def parseILC (id : Id) (p : Parser α) : Parser α :=
  parseSynth (nondepThen (parseFilter parseIdentifierU32 fun id' => id' = id) (parseLC p)) Prod.snd

/-- `parse_asn1_ILC_twin`. -/
def parseILCTwin (id : Id) (p : Parser α) (id' : Id) : Parser α :=
  if id = id' then parseLC p else failParser

/-- `parse_asn1_anyILC_twin`. -/
def parseAnyILCTwin (id : Id) : Parser (Id × Bytes) :=
  nondepThen (parseRet id) (parseLC parseOctetString)

/-! ## `ASN1.Spec.Choice` -/

/-- `make_gen_choice_strong_payload_parser`. A choice's value there carries its
identifier; here, `lp`'s parsers give one type, whose values tell which it was. -/
def parseChoicePayloadStrong : List (Id × Parser α) → Id → Parser α
  | [], _ => failParser
  | (id', p) :: tl, id => if id = id' then p else parseChoicePayloadStrong tl id

/-- `make_asn1_choice_parser`: `parse_tagged_union` of the identifier. -/
def parseChoice (lp : List (Id × Parser α)) : Parser α :=
  andThen parseIdentifierU32 (parseChoicePayloadStrong lp)

/-! ## `ASN1.Spec.Sequence` -/

/-- `gen_decorated_parser_twin`: the identifiers a field may start with, and
its parser after its identifier. -/
inductive Item : Type 1 where
  | plain (α : Type) (s : Id → Bool) (fp : Id → Parser α)
  | option (α : Type) (s : Id → Bool) (fp : Id → Parser α)

/-- `asn1_decorated_t`. -/
@[reducible] def Item.T : Item → Type
  | .plain α _ _ => α
  | .option α _ _ => Option α

/-- `asn1_sequence_t`. -/
@[reducible] def SequenceT : List Item → Type
  | [] => Unit
  | [hd] => hd.T
  | hd :: hd' :: tl => hd.T × SequenceT (hd' :: tl)

/-- `generate_defaultable_item`. -/
def defaultItem : (item : Item) → Option item.T
  | .plain _ _ _ => none
  | .option _ _ _ => some none

/-- `generate_defaultable_items`. -/
def defaultItems : (items : List Item) → Option (SequenceT items)
  | [] => some ()
  | [hd] => defaultItem hd
  | hd :: hd' :: tl =>
    match defaultItem hd, defaultItems (hd' :: tl) with
    | some v, some vs => some (v, vs)
    | _, _ => none

/-- `parse_asn1_sequence_item_twin`. -/
def parseItemTwin : (item : Item) → Id → Parser item.T
  | .plain _ _ fp, id => fp id
  | .option _ _ fp, id => parseSynth (fp id) some

/-- The identifier `make_asn1_sequence_parser''` passes on: one already read,
or the next. -/
def parseState : Option Id → Parser Id
  | some id => parseRet id
  | none => parseIdentifierU32

/-- `make_asn1_sequence_parser'`: `make_asn1_sequence_parser_guard` over
`make_asn1_sequence_parser_body_twin`. -/
def parseSequence' : (items : List Item) → Option Id → Parser (SequenceT items)
  | [], none => parseEmpty
  | [], some _ => failParser
  | [hd], st =>
    parseDefaultable (if st = none then defaultItems [hd] else none)
      (andThen (parseState st) (parseItemTwin hd))
  | .plain α s fp :: hd' :: tl, st =>
    parseDefaultable (if st = none then defaultItems (.plain α s fp :: hd' :: tl) else none)
      (andThen (parseState st) fun id =>
        if s id then nondepThen (fp id) (parseSequence' (hd' :: tl) none)
        else failParser)
  | .option α s fp :: hd' :: tl, st =>
    parseDefaultable (if st = none then defaultItems (.option α s fp :: hd' :: tl) else none)
      (andThen (parseState st) fun id =>
        if s id then nondepThen (parseSynth (fp id) some) (parseSequence' (hd' :: tl) none)
        else nondepThen (parseRet none) (parseSequence' (hd' :: tl) (some id)))

/-- `make_asn1_sequence_parser`. -/
def parseSequence (items : List Item) : Parser (SequenceT items) := parseSequence' items none

/-! ## `ASN1.Spec.Any` -/

/-- `make_gen_choice_with_fallback_weak_payload_parser`. The parsers of all of
`supported` give one type here. -/
def parseChoicePayload (fb : Parser γ) : List (List Nat × Parser β) → List Nat → Parser (β ⊕ γ)
  | [], _ => parseSynth fb .inr
  | (id', p) :: tl, id => if id = id' then parseSynth p .inl else parseChoicePayload fb tl id

/-! ## `ASN1.Syntax` and `ASN1.X509` -/

/-- `integer_id`, `bitstring_id`, `octetstring_id`, `null_id`, `oid_id`, `sequence_id`. -/
def integerId : Id := ⟨.universal, .primitive, 2⟩
def bitStringId : Id := ⟨.universal, .primitive, 3⟩
def octetStringId : Id := ⟨.universal, .primitive, 4⟩
def nullId : Id := ⟨.universal, .primitive, 5⟩
def oidId : Id := ⟨.universal, .primitive, 6⟩
def sequenceId : Id := ⟨.universal, .constructed, 16⟩

/-- A `PLAIN` or `OPTION` field of `ASN1_ILC id`. -/
def plainILC (id : Id) (p : Parser α) : Item := .plain α (fun id' => id' = id) (parseILCTwin id p)
def optionILC (id : Id) (p : Parser α) : Item := .option α (fun id' => id' = id) (parseILCTwin id p)

/-- `asn1_any_oid_with_fallback`'s contents, `ASN1_ANY_DEFINED_BY` of an OID
after no other field. -/
def parseAnyOidWithFallback (supported : List (List Nat × Parser β)) (fb : Parser γ) :
    Parser (List Nat × (β ⊕ γ)) :=
  andThen (parseILC oidId parseOid) fun id =>
    parseSynth (parseChoicePayload fb supported id) fun x => (id, x)

/-- `option_NULL_parameters`. -/
@[reducible] def optionNullParameters : List Item := [optionILC nullId parseNull]

/-- `ignoreUnknownCrypto`: any one value, or none. -/
@[reducible] def ignoreUnknownCrypto : List Item := [.option (Id × Bytes) (fun _ => true) parseAnyILCTwin]

/-- `algorithmIdentifier`'s contents, for any `supported_algorithms`. -/
def algorithmIdentifier (supported : List (List Nat × Parser β)) :
    Parser (List Nat × (β ⊕ Option (Id × Bytes))) :=
  parseAnyOidWithFallback supported (parseSequence ignoreUnknownCrypto)

/-- `subjectPublicKeyInfo`. -/
def subjectPublicKeyInfo (supported : List (List Nat × Parser β)) :
    Parser ((List Nat × (β ⊕ Option (Id × Bytes))) × BitString) :=
  parseILC sequenceId (parseSequence
    [plainILC sequenceId (algorithmIdentifier supported), plainILC bitStringId parseBitString])

end rind.spec.everparse
