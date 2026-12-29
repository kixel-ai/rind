module
public import Rind.Der.Encode
public import Rind.EverParseDer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# SPKI and RFC 8410's PKCS#8 against EverParse's DER

The readers `Rind.Der` states for `spki::decode` and `pkcs8::decode_curve`
accept, for an algorithm whose parameters are absent, what EverParse's ASN1*
parsers (`Rind.EverParseDer`) accept with the same OID and values, and return
the same keys (`decodeSpki_everparse`, `decodeCurve_everparse`), on every
input below 65536 bytes.

EverParse has RFC 5280's `SubjectPublicKeyInfo` itself. It has no PKCS#8, so
`oneAsymmetricKey` below is RFC 5958's schema over EverParse's syntax, and is
rind's own. What both narrow, as aws-lc does, the theorems say: a key's BIT
STRING has no unused bits, and an `attributes` field is opaque. Rind reads no
length above 65535, where EverParse reads up to 2^32 - 1.
-/

namespace rind.der
open rind.spec.everparse

variable {α β γ : Type}

/-! ## Reading on -/

/-- What `p` reads, and what it leaves. -/
def run (p : Parser α) (b : List U8) : Option (α × List U8) :=
  match p b with
  | some (v, k) => some (v, b.drop k)
  | none => none

/-- `p` consumes no more than its input: `consumed_length`. -/
def Within (p : Parser α) : Prop := ∀ b v k, p b = some (v, k) → k ≤ b.length

theorem run_whole {p : Parser α} (hp : Within p) (b : List U8) (v : α) :
    p b = some (v, b.length) ↔ run p b = some (v, []) := by
  unfold run
  rcases h : p b with _ | ⟨w, k⟩
  · simp
  · have := hp _ _ _ h
    simp only [Option.some.injEq, Prod.mk.injEq, List.drop_eq_nil_iff]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, by omega⟩

@[simp] theorem run_ret (v : α) (b : List U8) : run (parseRet v) b = some (v, b) := rfl
@[simp] theorem run_fail (b : List U8) : run (failParser : Parser α) b = none := rfl
@[simp] theorem run_u8_nil : run parseU8 [] = none := rfl
@[simp] theorem run_u8 (x : U8) (b : List U8) : run parseU8 (x :: b) = some (x, b) := rfl
@[simp] theorem run_bytes (b : List U8) : run parseAllBytes b = some (b, []) := by
  simp [run, parseAllBytes]

theorem run_andThen (p : Parser α) (q : α → Parser β) (b : List U8) :
    run (andThen p q) b = match run p b with
      | some (v, t) => run (q v) t
      | none => none := by
  unfold run andThen
  rcases p b with _ | ⟨v, k⟩
  · rfl
  · dsimp only
    rcases q v (b.drop k) with _ | ⟨w, m⟩ <;> simp [List.drop_drop]

theorem run_synth (p : Parser α) (f : α → β) (b : List U8) :
    run (parseSynth p f) b = match run p b with
      | some (v, t) => some (f v, t)
      | none => none := by
  unfold run parseSynth
  rcases p b with _ | ⟨v, k⟩ <;> rfl

theorem run_filter (p : Parser α) (f : α → Bool) (b : List U8) :
    run (parseFilter p f) b = match run p b with
      | some (v, t) => if f v then some (v, t) else none
      | none => none := by
  unfold run parseFilter
  rcases p b with _ | ⟨v, k⟩
  · rfl
  · dsimp only
    cases f v <;> rfl

theorem run_nondep (p : Parser α) (q : Parser β) (b : List U8) :
    run (nondepThen p q) b = match run p b with
      | some (v, t) =>
        (match run q t with
        | some (w, t) => some ((v, w), t)
        | none => none)
      | none => none := by
  rw [nondepThen, run_andThen]
  rcases run p b with _ | ⟨v, t⟩ <;> simp [run_synth]

theorem run_defaultable (d : Option α) (p : Parser α) (b : List U8) :
    run (parseDefaultable d p) b = match d, b with
      | some v, [] => some (v, [])
      | _, _ => run p b := by
  unfold run parseDefaultable
  rcases d with _ | v <;> rcases b with _ | ⟨x, b⟩ <;> simp

theorem within_ret (v : α) : Within (parseRet v) := by simp [Within, parseRet]
theorem within_fail : Within (failParser : Parser α) := by simp [Within, failParser]
theorem within_bytes : Within parseAllBytes := by
  intro b v k h; simp [parseAllBytes] at h; omega
theorem within_u8 : Within parseU8 := by
  intro b v k h; rcases b <;> simp [parseU8] at h ⊢; omega

theorem Within.andThen {p : Parser α} {q : α → Parser β} (hp : Within p) (hq : ∀ v, Within (q v)) :
    Within (andThen p q) := by
  intro b v k h
  unfold everparse.andThen at h
  rcases h1 : p b with _ | ⟨w, l⟩ <;> rw [h1] at h <;> simp only at h
  · simp at h
  rcases h2 : q w (b.drop l) with _ | ⟨x, m⟩ <;> rw [h2] at h <;> simp at h
  have := hp _ _ _ h1
  have := hq _ _ _ _ h2
  simp at this
  omega

theorem Within.synth {p : Parser α} (hp : Within p) (f : α → β) : Within (parseSynth p f) := by
  intro b v k h
  unfold parseSynth at h
  rcases h1 : p b with _ | ⟨w, l⟩ <;> rw [h1] at h <;> simp at h
  have := hp _ _ _ h1
  omega

theorem Within.filter {p : Parser α} (hp : Within p) (f : α → Bool) : Within (parseFilter p f) := by
  intro b v k h
  unfold parseFilter at h
  rcases h1 : p b with _ | ⟨w, l⟩ <;> rw [h1] at h <;> simp at h
  have := hp _ _ _ h1
  omega

theorem Within.nondep {p : Parser α} {q : Parser β} (hp : Within p) (hq : Within q) :
    Within (nondepThen p q) := hp.andThen fun _ => hq.synth _

theorem within_list {p : Parser α} (hp : Within p) : Within (parseList p) := by
  intro b
  induction hn : b.length using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    intro v k h
    rw [parseList] at h
    split at h
    · simp at h; omega
    rcases h1 : p b with _ | ⟨w, l⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    split at h
    · simp at h
    have hl := hp _ _ _ h1
    rcases h2 : parseList p (b.drop l) with _ | ⟨x, m⟩ <;> rw [h2] at h <;> simp at h
    have := ih _ (by simp; omega) (b.drop l) rfl _ _ h2
    simp at this
    omega

theorem within_vlgen (pk : Parser Nat) (p : Parser α) : Within (parseVlgenWeak pk p) := by
  intro b v k h
  unfold parseVlgenWeak at h
  repeat' split at h
  all_goals simp at h
  omega

/-! ## Lengths -/

theorem beToN_eq (b : List U8) : beToN b = beNat b := by
  unfold beToN beNat leNat
  rw [← List.foldr_reverse, Nat.ofDigits_eq_foldr]
  simp [List.foldl_map]

theorem readLen_everparse {b t : List U8} {n : Nat} (h : readLen b = some (n, t)) :
    ∃ sz, parseAsn1Length b = some (n, sz) ∧ sz ≤ b.length ∧ b.drop sz = t := by
  rcases b with _ | ⟨x, b⟩
  · simp [readLen] at h
  unfold readLen at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · cases h
    have : x.val ≤ 128 := by omega
    have : x.val ≤ 4294967295 := by omega
    exact ⟨1, by simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, *], by simp, by simp⟩
  · rcases b with _ | ⟨y, b⟩ <;> simp only at h
    · simp at h
    split_ifs at h with h4
    cases h
    have : y.val ≤ 4294967295 := by scalar_tac
    exact ⟨2, by simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, *], by simp, by simp⟩
  · rcases b with _ | ⟨y, _ | ⟨z, b⟩⟩ <;> simp only at h
    · simp at h
    · simp at h
    split_ifs at h with h4
    cases h
    have e : beToN [y, z] = y.val * 256 + z.val := by simp [beToN]; omega
    have h5 : ¬ y.val * 256 + z.val < 256 := h4
    have : y.val * 256 + z.val ≤ 4294967295 := by scalar_tac
    have e1 : 256 ≤ beToN [y, z] := by omega
    have e2 : beToN [y, z] ≤ 4294967295 := by omega
    exact ⟨3, by simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32,
      parseBoundedInteger, h3, e1, e2]; exact e, by simp, by simp⟩

theorem readLen_none_everparse {b : List U8} (h : readLen b = none) (hb : b.length < 65536)
    {n sz : Nat} (hp : parseAsn1Length b = some (n, sz)) : b.length < sz + n := by
  rcases b with _ | ⟨x, b⟩
  · simp [parseAsn1Length, parseU8] at hp
  unfold readLen at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · rcases b with _ | ⟨y, b⟩ <;> simp only at h
    · simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, h2] at hp
    split_ifs at h with h4
    simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, h2, h4] at hp
  · rcases b with _ | ⟨y, _ | ⟨z, b⟩⟩ <;> simp only at h
    · simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, h3,
        parseBoundedInteger] at hp
    · simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, h3,
        parseBoundedInteger] at hp
    split_ifs at h with h4
    have e : beToN [y, z] = y.val * 256 + z.val := by simp [beToN]; omega
    have h5 : ¬ 256 ≤ y.val * 256 + z.val := by omega
    simp [parseAsn1Length, parseU8, derLengthPayloadSizeOfTag, parseDerLengthPayload32, h3,
      parseBoundedInteger, e, h5] at hp
  · simp only [parseAsn1Length, parseU8, parseDerLengthPayload32, h1, h2, ite_false,
      List.drop_succ_cons, List.drop_zero] at hp
    split_ifs at hp with h5 h6
    · rcases h7 : parseBoundedInteger (x.val - 128) b with _ | ⟨z, m⟩ <;> rw [h7] at hp <;>
        simp only at hp
      · simp at hp
      split_ifs at hp with h8
      simp at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      have h9 : 2 ≤ x.val - 128 - 1 := by omega
      have : 2 ^ 16 ≤ 2 ^ (8 * (x.val - 128 - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at hb ⊢
      omega

theorem run_LC (p : Parser α) (hp : Within p) (b : List U8) (hb : b.length < 65536) :
    run (parseLC p) b = match readLen b with
      | some (n, t) =>
        if n ≤ t.length then
          match run p (t.take n) with
          | some (v, []) => some (v, t.drop n)
          | _ => none
        else none
      | none => none := by
  unfold parseLC
  rcases h : readLen b with _ | ⟨n, t⟩
  · rcases h1 : parseAsn1Length b with _ | ⟨n, sz⟩
    · simp [run, parseVlgenWeak, h1]
    · have := readLen_none_everparse h hb h1
      simp [run, parseVlgenWeak, h1, this]
  · obtain ⟨sz, h1, hs, rfl⟩ := readLen_everparse h
    simp only [List.length_drop]
    by_cases hn : n ≤ b.length - sz
    · have h2 : ¬ b.length < sz + n := by omega
      simp only [run, parseVlgenWeak, h1, h2, hn, ite_true, ite_false]
      rcases h3 : p ((b.drop sz).take n) with _ | ⟨v, k⟩
      · rfl
      · have hk := hp _ _ _ h3
        simp only [List.length_take, List.length_drop] at hk
        by_cases hkn : k = n
        · subst hkn
          have : (List.take k (List.drop sz b)).drop k = [] := by simp
          simp [List.drop_drop]
        · have : (List.take n (List.drop sz b)).drop k ≠ [] := by
            simp only [ne_eq, List.drop_eq_nil_iff, List.length_take, List.length_drop]; omega
          rcases h4 : (List.take n (List.drop sz b)).drop k with _ | ⟨x, xs⟩
          · exact absurd h4 this
          · simp only [hkn, ite_false, h4]
    · have h2 : b.length < sz + n := by omega
      simp [run, parseVlgenWeak, h1, h2, hn]

/-! ## Identifiers -/

/-- The identifier of a tag octet, in the low form. -/
def tagId (tag : U8) : Id := ⟨decodeClass tag, decodeFlag tag, tag.val % 32⟩

theorem loop_ge (i : Nat) : ∀ (s : Nat) (x : U8) (b t : List U8) (v : Nat),
    1 ≤ s → run (parseIdentifierLoop i s x) b = some (v, t) → 128 ≤ v := by
  induction i with
  | zero =>
    intro s x b t v hs h
    unfold parseIdentifierLoop updateState at h
    split_ifs at h <;> simp at h
    omega
  | succ i ih =>
    intro s x b t v hs h
    unfold parseIdentifierLoop at h
    split_ifs at h
    · simp [updateState] at h; omega
    · rw [run_andThen] at h
      rcases b with _ | ⟨y, b⟩ <;> simp at h
      exact ih _ _ _ _ _ (by unfold updateState; omega) h

theorem run_ident_nil : run parseIdentifierU32 [] = none := by
  simp [parseIdentifierU32, run_andThen]

theorem run_ident_low (x : U8) (b : List U8) (hx : x.val % 32 < 31) :
    run parseIdentifierU32 (x :: b) = some (tagId x, b) := by
  simp [parseIdentifierU32, run_andThen, parseIdentifierFirst, run_synth, parseIdentifierFirst', hx, tagId]

theorem run_ident_high (x : U8) (b t : List U8) (id : Id) (hx : ¬ x.val % 32 < 31)
    (h : run parseIdentifierU32 (x :: b) = some (id, t)) : 31 ≤ id.value := by
  simp only [parseIdentifierU32, run_andThen, run_u8, parseIdentifierFirst, run_synth,
    parseIdentifierFirst', hx, ite_false] at h
  rcases b with _ | ⟨y, b⟩ <;> simp only [run_u8, run_u8_nil] at h
  · simp at h
  unfold parseIdentifierHead at h
  split_ifs at h <;> (try simp only [run_ret, run_fail] at h) <;> try simp at h
  · obtain ⟨rfl, -⟩ := h; dsimp only; omega
  · rw [parseIdentifierHead', run_andThen] at h
    rcases b with _ | ⟨z, b⟩ <;> simp only [run_u8, run_u8_nil] at h
    · simp at h
    rcases h1 : run (parseIdentifierLoop 3 (y.val - 128) z) b with _ | ⟨v, t'⟩ <;> rw [h1] at h <;> simp at h
    have := loop_ge _ _ _ _ _ _ (by omega) h1
    obtain ⟨rfl, -⟩ := h
    simp only; omega

theorem tagId_inj {x y : U8} (h : tagId x = tagId y) : x = y := by
  have hx := u8_lt x
  have hy := u8_lt y
  simp only [tagId, decodeClass, decodeFlag, Id.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : x.val / 2 ^ 6 = y.val / 2 ^ 6 := by
    have a : x.val / 2 ^ 6 < 4 := by omega
    have b : y.val / 2 ^ 6 < 4 := by omega
    generalize x.val / 2 ^ 6 = m at *
    generalize y.val / 2 ^ 6 = n at *
    interval_cases m <;> interval_cases n <;> simp_all
  have e2 : x.val / 2 ^ 5 % 2 = y.val / 2 ^ 5 % 2 := by
    split_ifs at h2 <;> omega
  apply UScalar.eq_of_val_eq
  omega

/-- What starts with the tag octet's identifier is what starts with it. -/
theorem run_ident_iff (tag : U8) (ht : tag.val % 32 < 31) (x : U8) (b t : List U8) :
    run parseIdentifierU32 (x :: b) = some (tagId tag, t) ↔ x = tag ∧ b = t := by
  by_cases hx : x.val % 32 < 31
  · rw [run_ident_low x b hx]
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact and_congr_left fun _ => ⟨tagId_inj, fun h => by rw [h]⟩
  · constructor
    · intro h
      have := run_ident_high x b t _ hx h
      simp only [tagId] at this
      omega
    · rintro ⟨rfl, -⟩; exact absurd ht hx

/-- `parse_asn1_ILC` is `readTlv`, then its contents read whole. -/
theorem run_ILC (tag : U8) (ht : tag.val % 32 < 31) (p : Parser α) (hp : Within p) (b : List U8)
    (hb : b.length < 65536) :
    run (parseILC (tagId tag) p) b = match readTlv tag b with
      | some (c, t) =>
        (match run p c with
        | some (v, []) => some (v, t)
        | _ => none)
      | none => none := by
  rw [parseILC, run_synth, run_nondep, run_filter]
  rcases b with _ | ⟨x, b⟩
  · simp [run_ident_nil, readTlv]
  have hb' : b.length < 65536 := by simp at hb; omega
  by_cases hx : x = tag
  · subst hx
    rw [run_ident_low x b ht]
    simp only [decide_true, ite_true, run_LC p hp b hb', readTlv]
    rcases readLen b with _ | ⟨n, t⟩
    · rfl
    · by_cases hn : n ≤ t.length
      · simp only [hn, ite_true]
        rcases run p (t.take n) with _ | ⟨v, _ | ⟨y, ys⟩⟩ <;> rfl
      · simp [hn]
  · simp only [readTlv, hx, ite_false]
    rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id, t⟩
    · rfl
    · have : id ≠ tagId tag := by
        rintro rfl
        exact hx ((run_ident_iff tag ht x b t).mp h).1
      simp [this]

theorem within_loop (i : Nat) : ∀ s x, Within (parseIdentifierLoop i s x) := by
  induction i with
  | zero => intro s x; unfold parseIdentifierLoop; split_ifs <;> first | exact within_ret _ | exact within_fail
  | succ i ih =>
    intro s x
    unfold parseIdentifierLoop
    split_ifs
    · exact within_ret _
    · exact within_u8.andThen fun _ => ih _ _

theorem within_ident : Within parseIdentifierU32 := by
  have head : ∀ x, Within (parseIdentifierHead x) := by
    intro x
    unfold parseIdentifierHead parseIdentifierHead'
    split_ifs <;> first | exact within_ret _ | exact within_fail | exact within_u8.andThen fun _ => within_loop _ _ _
  refine within_u8.andThen fun x => Within.synth ?_ _
  unfold parseIdentifierFirst'
  split_ifs
  · exact within_ret _
  · exact within_u8.andThen head

theorem within_alt : Within parseIdentifierU32Alt := by
  refine within_u8.andThen fun x => ?_
  unfold parseIdentifierHeadAlt parseIdentifierHead'
  split_ifs <;> first | exact within_ret _ | exact within_fail | exact within_u8.andThen fun _ => within_loop _ _ _

theorem within_ILC (id : Id) (p : Parser α) : Within (parseILC id p) :=
  ((within_ident.filter _).nondep (within_vlgen _ p)).synth _

/-- `parse_asn1_ILC` reads a tag, a minimal length, and contents read whole. -/
theorem run_ILC_iff (tag : U8) (ht : tag.val % 32 < 31) (p : Parser α) (hp : Within p) (b t : List U8)
    (hb : b.length < 65536) (v : α) :
    run (parseILC (tagId tag) p) b = some (v, t) ↔ ∃ c, b = derTlv tag c ++ t ∧ run p c = some (v, []) := by
  rw [run_ILC tag ht p hp b hb]
  constructor
  · intro h
    rcases h1 : readTlv tag b with _ | ⟨c, t'⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : run p c with _ | ⟨w, _ | ⟨y, ys⟩⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c, (readTlv_sound h1).1, h2⟩
  · rintro ⟨c, rfl, h⟩
    rw [readTlv_derTlv tag c t (contents_lt tag c (by simp at hb; omega))]
    simp [h]

/-! ## Contents -/

theorem run_bitString_iff (c k : List U8) :
    run parseBitString c = some (⟨0, k⟩, []) ↔ c = 0#u8 :: k := by
  unfold parseBitString
  rcases c with _ | ⟨x, c⟩ <;> simp only [run_andThen, run_filter, run_u8, run_u8_nil]
  · simp
  by_cases hx : x.val ≤ 7 <;> simp only [hx, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
  · simp only [run_synth, run_filter, run_bytes]
    by_cases h0 : x.val = 0
    · have : x = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
      subst this
      simp [filterBitStringPayload]
    · have : x ≠ 0#u8 := by rintro rfl; simp at h0
      split_ifs <;> simp [this, h0]
  · have : x ≠ 0#u8 := by rintro rfl; simp at hx
    simp [this]

theorem run_alt_low (x : U8) (b : List U8) (hx : x.val < 128) :
    run parseIdentifierU32Alt (x :: b) = some (x.val, b) := by
  simp [parseIdentifierU32Alt, run_andThen, parseIdentifierHeadAlt, hx]

theorem run_alt_high (x : U8) (b t : List U8) (v : Nat) (hx : ¬ x.val < 128)
    (h : run parseIdentifierU32Alt (x :: b) = some (v, t)) : 128 ≤ v := by
  simp only [parseIdentifierU32Alt, run_andThen, run_u8, parseIdentifierHeadAlt, hx, ite_false] at h
  split_ifs at h
  · simp at h
  · rw [parseIdentifierHead', run_andThen] at h
    rcases b with _ | ⟨z, b⟩ <;> simp only [run_u8, run_u8_nil] at h
    · simp at h
    exact loop_ge _ _ _ _ _ _ (by omega) h

theorem run_list_nil (p : Parser α) : run (parseList p) [] = some ([], []) := by
  rw [run, parseList]; simp

theorem run_list_cons (p : Parser α) (x : U8) (b : List U8) :
    run (parseList p) (x :: b) = match p (x :: b) with
      | none => none
      | some (v, n) => if n = 0 then none else
        match run (parseList p) ((x :: b).drop n) with
        | some (vs, t) => some (v :: vs, t)
        | none => none := by
  rw [run, parseList]
  simp only [List.length_cons, Nat.add_one_ne_zero, _root_.dite_false]
  rcases p (x :: b) with _ | ⟨v, n⟩
  · rfl
  · dsimp only
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, _root_.dite_false, ite_false, run]
      rcases parseList p ((x :: b).drop n) with _ | ⟨vs, m⟩ <;> simp [List.drop_drop]

/-- Subidentifiers below 128 are one octet each. -/
theorem run_arcs_iff (xs : List U8) (hxs : ∀ x ∈ xs, x.val < 128) : ∀ d : List U8,
    run (parseList parseIdentifierU32Alt) d = some (xs.map (·.val), []) ↔ d = xs := by
  induction xs with
  | nil =>
    intro d
    rcases d with _ | ⟨y, d⟩
    · simp [run_list_nil]
    · rw [run_list_cons]
      simp only [List.map_nil, reduceCtorEq, iff_false]
      intro h
      repeat' split at h
      all_goals simp at h
  | cons x xs ih =>
    intro d
    have hx := hxs x (by simp)
    specialize ih fun y hy => hxs y (by simp [hy])
    rcases d with _ | ⟨y, d⟩
    · simp [run_list_nil]
    · rw [run_list_cons]
      by_cases hy : y.val < 128
      · have h1 := run_alt_low y d hy
        have h2 : parseIdentifierU32Alt (y :: d) = some (y.val, 1) := by
          simp [parseIdentifierU32Alt, everparse.andThen, parseU8, parseIdentifierHeadAlt, hy, parseRet]
        simp only [h2, Nat.one_ne_zero, ite_false, List.drop_succ_cons, List.drop_zero, List.map_cons,
          List.cons.injEq]
        rw [← ih d]
        rcases run (parseList parseIdentifierU32Alt) d with _ | ⟨vs, t⟩
        · simp
        · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_assoc]
          exact and_congr_left fun _ => ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩
      · constructor
        · intro h
          rcases h1 : parseIdentifierU32Alt (y :: d) with _ | ⟨v, n⟩ <;> rw [h1] at h <;> simp only at h
          · simp at h
          have := run_alt_high y d _ v hy (by rw [run, h1])
          split_ifs at h
          rcases h2 : run (parseList parseIdentifierU32Alt) ((y :: d).drop n) with _ | ⟨vs, t⟩ <;>
            rw [h2] at h <;> simp at h
          omega
        · intro h
          simp only [List.cons.injEq] at h
          exact absurd (h.1 ▸ hx) hy

/-- `arcs` is the OID whose contents are `c`, and only `c`. -/
def OidArcs (c : List U8) (arcs : List Nat) : Prop := ∀ d, run parseOid d = some (arcs, []) ↔ d = c

theorem oidArcs_small (x : U8) (xs : List U8) (hxs : ∀ x ∈ xs, x.val < 128) :
    OidArcs (x :: xs) ((decodeOidHead x).1 :: (decodeOidHead x).2 :: xs.map (·.val)) := by
  intro d
  unfold parseOid
  rw [run_synth, run_nondep]
  rcases d with _ | ⟨y, d⟩
  · simp
  simp only [run_u8, List.cons.injEq]
  rw [← run_arcs_iff xs hxs d]
  rcases run (parseList parseIdentifierU32Alt) d with _ | ⟨vs, t⟩
  · simp
  · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, ← and_assoc]
    refine and_congr_left fun _ => and_congr_left fun _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      have := u8_lt x; have := u8_lt y
      apply UScalar.eq_of_val_eq
      unfold decodeOidHead at h1 h2
      split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
    · rintro rfl; exact ⟨rfl, rfl⟩

/-- id-Ed25519, RFC 8410's 1.3.101.112. -/
theorem ed25519_arcs : OidArcs [0x2b#u8, 0x65#u8, 0x70#u8] [1, 3, 101, 112] :=
  oidArcs_small 0x2b#u8 [0x65#u8, 0x70#u8] (by simp)

/-- id-X25519, RFC 8410's 1.3.101.110. -/
theorem x25519_arcs : OidArcs [0x2b#u8, 0x65#u8, 0x6e#u8] [1, 3, 101, 110] :=
  oidArcs_small 0x2b#u8 [0x65#u8, 0x6e#u8] (by simp)

theorem validUnsignedRepr_eq (c : List U8) : validUnsignedRepr c = minimalInt c := by
  rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp only [validUnsignedRepr, minimalInt]
  by_cases hb : b.val < 128
  · have : ¬ 127 < b.val := by omega
    simp [hb, this]
  · have : 127 < b.val := by omega
    simp [hb, this]

/-- `asn1_integer`, restricted to a `Version` of 0 or 1. -/
def parseVersion : Parser Int := parseFilter (parseUntaggedBoundedInteger 20) fun x => x = 0 ∨ x = 1

theorem run_version_iff (c : List U8) (v : Int) :
    run parseVersion c = some (v, []) ↔ ∃ n : Nat, n < 2 ∧ v = n ∧ c = [byte n] := by
  unfold parseVersion
  rw [run_filter]
  have hr : run (parseUntaggedBoundedInteger 20) c =
      if c.length ≤ 20 ∧ minimalInt c then some (mkInteger c, []) else none := by
    unfold run parseUntaggedBoundedInteger
    rw [validUnsignedRepr_eq]
    by_cases h1 : c.length > 20
    · have : ¬ c.length ≤ 20 := by omega
      simp [h1, this]
    · have : c.length ≤ 20 := by omega
      by_cases h2 : minimalInt c <;> simp [h1, h2, this]
  rw [hr]
  constructor
  · intro h
    by_cases hc : c.length ≤ 20 ∧ minimalInt c
    · simp only [hc, and_self, ite_true] at h
      split_ifs at h with hv
      · simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
        subst h
        have hlt := beNat_lt c
        simp only [decide_eq_true_eq] at hv
        unfold mkInteger at hv ⊢
        rw [beToN_eq] at hv ⊢
        have hp : (256 : Nat) ^ c.length = 2 ^ (8 * c.length) := by rw [Nat.pow_mul]
        split_ifs at hv ⊢ with hs
        · have h2 : beNat c < 2 := by omega
          refine ⟨beNat c, h2, rfl, ?_⟩
          have hneg : isNeg c = false := by
            rcases c with _ | ⟨a, t⟩
            · rfl
            · by_contra hn
              have ha : a ≠ 0#u8 := by rintro rfl; simp [isNeg] at hn
              have := beNat_ge_of_head (t := t) ha
              have : t.length = 0 := by
                by_contra ht
                have := Nat.one_lt_pow ht (by norm_num : 1 < 256)
                have := Nat.pow_le_pow_right (by norm_num : 0 < 256) (by omega : 1 ≤ t.length)
                omega
              rw [List.length_eq_zero_iff] at this
              subst this
              simp [isNeg] at hn
              simp [beNat, leNat] at h2
              omega
          exact small_int hc.2 hneg h2
        · exfalso
          have : ((2 : Int) ^ (8 * c.length)) = ((2 ^ (8 * c.length) : Nat) : Int) := by push_cast; rfl
          rw [this] at hv
          omega
    · simp only [hc, ite_false] at h
      simp at h
  · rintro ⟨n, hn, rfl, rfl⟩
    interval_cases n <;> simp [minimalInt, mkInteger, beToN]

/-! ## Sequences -/

theorem run_seq_single (id : Id) (p : Parser α) (b : List U8) :
    run (parseSequence' [plainILC id p] none) b = run (parseILC id p) b := by
  simp only [plainILC, parseSequence', defaultItems, defaultItem, ite_true, run_defaultable,
    run_andThen, parseState, parseItemTwin, parseILC, run_synth, run_nondep, run_filter]
  rcases run parseIdentifierU32 b with _ | ⟨id', t⟩
  · rfl
  · by_cases h : id = id'
    · subst h
      simp only [parseILCTwin, decide_true, ite_true]
      rcases run (parseLC p) t with _ | ⟨v, t⟩ <;> rfl
    · have h' : ¬ id' = id := fun e => h e.symm
      simp [parseILCTwin, h, h']

theorem run_seq_cons (id : Id) (p : Parser α) (hd : Item) (tl : List Item) (b : List U8) :
    run (parseSequence' (plainILC id p :: hd :: tl) none) b = match run (parseILC id p) b with
      | some (v, t) =>
        (match run (parseSequence' (hd :: tl) none) t with
        | some (w, t) => some ((v, w), t)
        | none => none)
      | none => none := by
  simp only [plainILC, parseSequence', defaultItems, defaultItem, ite_true, run_defaultable,
    run_andThen, parseState, parseILC, run_synth, run_nondep, run_filter]
  rcases run parseIdentifierU32 b with _ | ⟨id', t⟩
  · rfl
  · by_cases h : id' = id
    · subst h
      simp only [parseILCTwin, decide_true, ite_true, run_nondep]
      rcases run (parseLC p) t with _ | ⟨v, t⟩
      · rfl
      · dsimp only
        rcases run (parseSequence' (hd :: tl) none) t with _ | ⟨w, t⟩ <;> rfl
    · simp [h]

theorem run_seq_iff (tag : U8) (ht : tag.val % 32 < 31) (p : Parser α) (hp : Within p) (hd : Item)
    (tl : List Item) (b : List U8) (hb : b.length < 65536) (v : α) (w : SequenceT (hd :: tl)) :
    run (parseSequence' (plainILC (tagId tag) p :: hd :: tl) none) b = some ((v, w), []) ↔
      ∃ c t, b = derTlv tag c ++ t ∧ run p c = some (v, []) ∧
        run (parseSequence' (hd :: tl) none) t = some (w, []) := by
  rw [run_seq_cons]
  constructor
  · intro h
    rcases h1 : run (parseILC (tagId tag) p) b with _ | ⟨v', t⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : run (parseSequence' (hd :: tl) none) t with _ | ⟨w', t'⟩ <;> rw [h2] at h <;>
      simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨c, hc, hv⟩ := (run_ILC_iff tag ht p hp b t hb _).mp h1
    exact ⟨c, t, hc, hv, h2⟩
  · rintro ⟨c, t, hc, hv, hw⟩
    rw [(run_ILC_iff tag ht p hp b t hb v).mpr ⟨c, hc, hv⟩]
    simp only [hw]
    rfl

/-! ## `AlgorithmIdentifier`, `SubjectPublicKeyInfo` and `OneAsymmetricKey` -/

theorem Within.defaultable {p : Parser α} (hp : Within p) (d : Option α) :
    Within (parseDefaultable d p) := by
  intro b v k h
  unfold parseDefaultable at h
  rcases d with _ | w <;> simp only at h
  · exact hp _ _ _ h
  · split_ifs at h
    · simp at h; omega
    · exact hp _ _ _ h

theorem within_state (st : Option Id) : Within (parseState st) := by
  cases st
  · exact within_ident
  · exact within_ret _

theorem within_seq (items : List Item) (h : ∀ i ∈ items, ∀ id, Within (parseItemTwin i id)) :
    ∀ st, Within (parseSequence' items st) := by
  induction items with
  | nil =>
    rintro (_ | id)
    · exact within_ret _
    · exact within_fail
  | cons hd tl ih =>
    intro st
    have h1 := h hd (by simp)
    specialize ih fun i hi => h i (by simp [hi])
    rcases tl with _ | ⟨hd', tl⟩
    · rw [parseSequence']
      exact ((within_state st).andThen h1).defaultable _
    · rcases hd with ⟨α, s, fp⟩ | ⟨α, s, fp⟩ <;> rw [parseSequence'] <;>
        refine ((within_state st).andThen fun id => ?_).defaultable _ <;> split
      · exact Within.nondep (h1 id) (ih none)
      · exact within_fail
      · exact Within.nondep (h1 id) (ih none)
      · exact (within_ret _).nondep (ih _)

theorem within_twin (id : Id) (p : Parser α) (id' : Id) : Within (parseILCTwin id p id') := by
  unfold parseILCTwin
  split
  · exact within_vlgen _ p
  · exact within_fail

theorem within_octets : Within parseOctetString := within_bytes

theorem within_bitString : Within parseBitString :=
  (within_u8.filter _).andThen fun _ => (within_bytes.filter _).synth _

theorem within_version : Within parseVersion := by
  refine Within.filter ?_ _
  intro b v k h
  unfold parseUntaggedBoundedInteger at h
  split_ifs at h
  simp at h
  omega

theorem run_payload (fb : Parser γ) (supported : List (List Nat × Parser β)) (arcs : List Nat)
    (hs : arcs ∉ supported.map Prod.fst) (b : List U8) :
    run (parseChoicePayload fb supported arcs) b = run (parseSynth fb .inr) b := by
  induction supported with
  | nil => rfl
  | cons x tl ih =>
    obtain ⟨id', p⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hs
    rw [parseChoicePayload, ite_eq_right hs.1, ih hs.2]

theorem run_unknown (b : List U8) :
    run (parseSequence ignoreUnknownCrypto) b = some (none, []) ↔ b = [] := by
  rcases b with _ | ⟨x, b⟩
  · simp [parseSequence, ignoreUnknownCrypto, parseSequence', defaultItems, defaultItem, run_defaultable]
  · simp only [parseSequence, ignoreUnknownCrypto, parseSequence', defaultItems, defaultItem, ite_true,
      run_defaultable, run_andThen, parseState, parseItemTwin, run_synth, reduceCtorEq, iff_false]
    intro h
    repeat' split at h
    all_goals simp at h

theorem run_algorithm_iff {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs)
    (supported : List (List Nat × Parser β)) (hs : arcs ∉ supported.map Prod.fst) (b : List U8)
    (hb : b.length < 65536) :
    run (algorithmIdentifier supported) b = some ((arcs, .inr none), []) ↔ b = derTlv 6#u8 c := by
  have hw : Within parseOid := (within_u8.nondep (within_list within_alt)).synth _
  unfold algorithmIdentifier parseAnyOidWithFallback
  rw [run_andThen, show oidId = tagId 6#u8 from rfl]
  constructor
  · intro h
    rcases h1 : run (parseILC (tagId 6#u8) parseOid) b with _ | ⟨id, t⟩ <;> rw [h1] at h <;>
      simp only at h
    · simp at h
    rw [run_synth] at h
    rcases h2 : run (parseChoicePayload (parseSequence ignoreUnknownCrypto) supported id) t with
      _ | ⟨x, t'⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [run_payload _ _ _ hs, run_synth] at h2
    rcases h3 : run (parseSequence ignoreUnknownCrypto) t with _ | ⟨y, t'⟩ <;> rw [h3] at h2 <;>
      simp at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain rfl := (run_unknown t).mp h3
    obtain ⟨d, hd, ho⟩ := (run_ILC_iff 6#u8 (by simp) parseOid hw b [] hb _).mp h1
    rw [hd, (hc d).mp ho, List.append_nil]
  · rintro rfl
    rw [(run_ILC_iff 6#u8 (by simp) parseOid hw _ [] hb arcs).mpr
      ⟨c, (List.append_nil _).symm, (hc c).mpr rfl⟩]
    dsimp only
    rw [run_synth, run_payload _ _ _ hs, run_synth, (run_unknown []).mpr rfl]

theorem within_algorithm (supported : List (List Nat × Parser β))
    (h : ∀ x ∈ supported, Within x.2) : Within (algorithmIdentifier supported) := by
  refine (within_ILC _ _).andThen fun id => Within.synth ?_ _
  have hu : Within (parseSequence ignoreUnknownCrypto) :=
    within_seq _ (by
      simp only [List.mem_singleton]
      rintro i rfl id
      exact Within.synth ((within_ret _).nondep (within_vlgen _ _)) _) none
  induction supported with
  | nil => exact hu.synth _
  | cons x tl ih =>
    obtain ⟨id', p⟩ := x
    rw [parseChoicePayload]
    split
    · exact (h _ (List.mem_cons_self ..)).synth _
    · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- EverParse reads a `SubjectPublicKeyInfo` of `c`'s OID, absent parameters
and a BIT STRING of no unused bits from `encSpki`'s bytes only. -/
theorem run_spki_iff {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (l k : List U8) (hl : l.length < 65536) :
    run (subjectPublicKeyInfo supported) l = some (((arcs, .inr none), ⟨0, k⟩), []) ↔
      l = encSpki ((mkOid c, none), k) := by
  have ha := within_algorithm supported hw
  have hseq : Within (parseSequence
      [plainILC sequenceId (algorithmIdentifier supported), plainILC bitStringId parseBitString]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl) id <;> exact within_twin _ _ _) none
  unfold subjectPublicKeyInfo
  rw [show sequenceId = tagId 48#u8 from rfl, show bitStringId = tagId 3#u8 from rfl] at *
  refine (run_ILC_iff 48#u8 (by simp) _ hseq l [] hl _).trans ?_
  simp only [List.append_nil, encSpki, encAlgId, encOid, oidBytes_mkOid h16, encOpt]
  constructor
  · rintro ⟨body, rfl, h⟩
    have hb := contents_lt _ _ hl
    obtain ⟨d, t, rfl, hd, ht⟩ := (run_seq_iff 48#u8 (by simp) _ ha _ _ _ hb _ _).mp h
    simp only [List.length_append] at hb
    rw [run_algorithm_iff hc supported hs d (contents_lt 48#u8 _ (by omega))] at hd
    rw [run_seq_single] at ht
    obtain ⟨e, rfl, he⟩ := (run_ILC_iff 3#u8 (by simp) _ within_bitString _ _ (by omega) _).mp ht
    rw [run_bitString_iff] at he
    rw [hd, he, List.append_nil]
    rfl
  · rintro rfl
    have hb := contents_lt _ _ hl
    refine ⟨_, rfl, (run_seq_iff 48#u8 (by simp) _ ha _ _ _ hb _ _).mpr ⟨_, _, rfl, ?_, ?_⟩⟩
    · simp only [List.length_append] at hb
      exact (run_algorithm_iff hc supported hs _ (contents_lt 48#u8 _ (by omega))).mpr rfl
    · simp only [List.length_append] at hb
      rw [run_seq_single]
      exact (run_ILC_iff 3#u8 (by simp) _ within_bitString _ _ (by omega) _).mpr ⟨0#u8 :: k, (List.append_nil _).symm, (run_bitString_iff _ _).mpr rfl⟩

/-- `spki::decode`'s reader, for one algorithm with absent parameters, accepts
what EverParse's `subjectPublicKeyInfo` accepts with that OID, no parameters
and no unused bits, and returns the same key. It holds whichever algorithms
EverParse is told the parameters of, unless this is one. -/
theorem decodeSpki_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (l k : List U8) (hl : l.length < 65536) :
    decodeSpki [mkOid c] none l = some k ↔
      subjectPublicKeyInfo supported l = some (((arcs, .inr none), ⟨0, k⟩), l.length) := by
  have h : Within (subjectPublicKeyInfo supported) := within_ILC _ _
  rw [decodeSpki_iff h16 hl, run_whole h, run_spki_iff hc h16 supported hw hs l k hl]

/-! ## `OneAsymmetricKey` -/

/-- RFC 5958's `OneAsymmetricKey` in EverParse's syntax: its `Version` 0 or 1,
its `attributes` opaque. EverParse has none, so this schema is rind's own. -/
def oneAsymmetricKey (supported : List (List Nat × Parser β)) :
    Parser (Int × (List Nat × (β ⊕ Option (Id × List U8))) × List U8 × Option (List U8) × Option BitString) :=
  parseILC sequenceId (parseSequence [
    plainILC integerId parseVersion,
    plainILC sequenceId (algorithmIdentifier supported),
    plainILC octetStringId parseOctetString,
    optionILC ⟨.contextSpecific, .constructed, 0⟩ parseOctetString,
    optionILC ⟨.contextSpecific, .primitive, 1⟩ parseBitString])

/-- `r` is an `OPTION` field's bytes. -/
def OptIs (tag : U8) (p : Parser α) (o : Option α) (r : List U8) : Prop :=
  match o with
  | none => r = []
  | some v => ∃ c, r = derTlv tag c ∧ run p c = some (v, [])

theorem run_ILC_ident {id id' : Id} (p : Parser α) {b t : List U8}
    (h : run parseIdentifierU32 b = some (id', t)) :
    run (parseILC id p) b = if id' = id then run (parseLC p) t else none := by
  rw [parseILC, run_synth, run_nondep, run_filter, h]
  by_cases hi : id' = id
  · simp only [hi, decide_true, ite_true]
    rcases run (parseLC p) t with _ | ⟨v, t⟩ <;> rfl
  · simp [hi]

theorem derTlv_cons (tag : U8) (c t : List U8) :
    derTlv tag c ++ t = tag :: (derLen c.length ++ c ++ t) := by simp [derTlv]

theorem run_opt_iff (tag : U8) (ht : tag.val % 32 < 31) (p : Parser α) (hp : Within p) (o : Option α)
    (r : List U8) (hr : r.length < 65536) :
    run (parseSequence' [optionILC (tagId tag) p] none) r = some (o, []) ↔ OptIs tag p o r := by
  have hc := fun v => run_ILC_iff tag ht p hp r [] hr v
  simp only [List.append_nil] at hc
  rcases r with _ | ⟨x, b⟩
  · rcases o with _ | v <;>
      simp [optionILC, parseSequence', defaultItems, defaultItem, run_defaultable, OptIs, derTlv]
  · have e : run (parseSequence' [optionILC (tagId tag) p] none) (x :: b) =
        match run (parseILC (tagId tag) p) (x :: b) with
        | some (v, t) => some (some v, t)
        | none => none := by
      simp only [optionILC, parseSequence', defaultItems, defaultItem, ite_true, run_defaultable,
        run_andThen, parseState, parseItemTwin, run_synth]
      rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id', t⟩
      · simp [parseILC, run_synth, run_nondep, run_filter, h]
      · rw [run_ILC_ident p h]
        by_cases hi : id' = tagId tag
        · subst hi; simp [parseILCTwin]
        · have hi' : ¬ tagId tag = id' := fun h => hi h.symm
          simp [parseILCTwin, hi, hi']
    rw [e]
    rcases o with _ | v
    · simp only [OptIs, reduceCtorEq, iff_false]
      rcases run (parseILC (tagId tag) p) (x :: b) with _ | ⟨v, t⟩ <;> intro h <;> cases h
    · simp only [OptIs, ← hc v]
      rcases run (parseILC (tagId tag) p) (x :: b) with _ | ⟨v, t⟩ <;> constructor <;> intro h <;>
        cases h <;> rfl

theorem run_opts_iff (A P : U8) (hA : A.val % 32 < 31) (hP : P.val % 32 < 31) (hne : A ≠ P)
    (p : Parser α) (q : Parser β) (hp : Within p) (hq : Within q) (o : Option α) (o' : Option β)
    (r : List U8) (hr : r.length < 65536) :
    run (parseSequence' [optionILC (tagId A) p, optionILC (tagId P) q] none) r = some ((o, o'), []) ↔
      ∃ r1 r2, r = r1 ++ r2 ∧ OptIs A p o r1 ∧ OptIs P q o' r2 := by
  have hid : ¬ tagId P = tagId A := fun h => hne (tagId_inj h).symm
  rcases r with _ | ⟨x, b⟩
  · have : run (parseSequence' [optionILC (tagId A) p, optionILC (tagId P) q] none) [] =
        some ((none, none), []) := by
      simp [optionILC, parseSequence', defaultItems, defaultItem, run_defaultable]
    rw [this]
    constructor
    · intro h
      cases h
      exact ⟨[], [], rfl, rfl, rfl⟩
    · rintro ⟨r1, r2, h, h1, h2⟩
      have h' := h.symm
      rw [List.append_eq_nil_iff] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rcases o with _ | v
      · rcases o' with _ | w
        · rfl
        · obtain ⟨c, hc, -⟩ := h2; simp [derTlv] at hc
      · obtain ⟨c, hc, -⟩ := h1; simp [derTlv] at hc
  -- By the identifier: `A`'s field is there exactly if it is `A`'s.
  have e : run (parseSequence' [optionILC (tagId A) p, optionILC (tagId P) q] none) (x :: b) =
      match run parseIdentifierU32 (x :: b) with
      | none => none
      | some (id', _) =>
        if id' = tagId A then
          match run (parseILC (tagId A) p) (x :: b) with
          | some (v, t) =>
            (match run (parseSequence' [optionILC (tagId P) q] none) t with
            | some (w, t) => some ((some v, w), t)
            | none => none)
          | none => none
        else
          match run (parseILC (tagId P) q) (x :: b) with
          | some (w, t) => some ((none, some w), t)
          | none => none := by
    simp only [optionILC]
    conv_lhs => rw [parseSequence']
    simp only [ite_true, run_defaultable, run_andThen, parseState]
    rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id', t⟩
    · rfl
    · dsimp only
      rw [run_ILC_ident p h, run_ILC_ident q h]
      by_cases hi : id' = tagId A
      · subst hi
        simp only [decide_true, ite_true, run_nondep, run_synth, parseILCTwin]
        rcases run (parseLC p) t with _ | ⟨v, t⟩
        · rfl
        · dsimp only
          generalize run (parseSequence' _ none) t = z
          rcases z with _ | ⟨w, t⟩ <;> rfl
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false, run_nondep, run_ret, parseSequence',
          reduceCtorEq, run_defaultable, run_andThen, parseState, parseItemTwin, run_synth, parseILCTwin]
        by_cases hj : id' = tagId P
        · subst hj
          simp only [ite_true]
          rcases run (parseLC q) t with _ | ⟨v, t⟩ <;> rfl
        · have hj' : ¬ tagId P = id' := fun h => hj h.symm
          simp [hj, hj']
  rw [e]
  constructor
  · intro h
    rcases h1 : run parseIdentifierU32 (x :: b) with _ | ⟨id', t⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    by_cases hi : id' = tagId A
    · simp only [hi, ite_true] at h
      rcases h2 : run (parseILC (tagId A) p) (x :: b) with _ | ⟨v, u⟩ <;> rw [h2] at h <;> simp only at h
      · cases h
      rcases h3 : run (parseSequence' [optionILC (tagId P) q] none) u with _ | ⟨w, u'⟩ <;>
        rw [h3] at h <;> simp only at h
      · cases h
      cases h
      obtain ⟨c, hc, hv⟩ := (run_ILC_iff A hA p hp _ _ hr v).mp h2
      have hu : u.length < 65536 := by rw [hc, List.length_append] at hr; omega
      exact ⟨derTlv A c, u, hc, ⟨c, rfl, hv⟩, (run_opt_iff P hP q hq _ _ hu).mp h3⟩
    · simp only [hi, ite_false] at h
      rcases h2 : run (parseILC (tagId P) q) (x :: b) with _ | ⟨w, u⟩ <;> rw [h2] at h <;> simp only at h
      · cases h
      cases h
      obtain ⟨c, hc, hv⟩ := (run_ILC_iff P hP q hq _ _ hr w).mp h2
      exact ⟨[], x :: b, rfl, rfl, ⟨c, by simpa using hc, hv⟩⟩
  · rintro ⟨r1, r2, h, h1, h2⟩
    rcases o with _ | v
    · obtain rfl : r1 = [] := h1
      rcases o' with _ | w
      · obtain rfl : r2 = [] := h2
        simp at h
      · obtain ⟨c, rfl, hw⟩ := h2
        have h3 := (run_ILC_iff P hP q hq _ [] hr w).mpr ⟨c, by simpa using h, hw⟩
        have hx : x = P := by simp [derTlv] at h; exact h.1
        subst hx
        rw [run_ident_low x b hP, h3]
        simp only [hid, ite_false]
        rfl
    · obtain ⟨c, rfl, hv⟩ := h1
      have h3 := (run_ILC_iff A hA p hp _ r2 hr v).mpr ⟨c, h, hv⟩
      have hx : x = A := by rw [derTlv_cons] at h; simp at h; exact h.1
      have h4 : r2.length < 65536 := by rw [h, List.length_append] at hr; omega
      subst hx
      rw [run_ident_low x b hA, h3]
      simp only [ite_true, (run_opt_iff P hP q hq o' r2 h4).mpr h2]
      rfl

/-- EverParse reads `oneAsymmetricKey` with `c`'s OID, absent parameters and a
public key of no unused bits from `encOak`'s bytes only. -/
theorem run_oak_iff {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (l key : List U8) (v : Int) (ats pk : Option (List U8))
    (hl : l.length < 65536) :
    run (oneAsymmetricKey supported) l =
        some ((v, (arcs, .inr none), key, ats, pk.map (BitString.mk 0)), []) ↔
      ∃ n : Nat, n < 2 ∧ v = n ∧ l = encOak ⟨n, mkOid c, none, key, ats, pk⟩ := by
  have ha := within_algorithm supported hw
  have hopt : ∀ r, OptIs 0xa0#u8 parseOctetString ats r ↔ r = encOpt (derTlv 0xa0#u8) ats := by
    intro r
    rcases ats with _ | a
    · rfl
    · simp only [OptIs, encOpt, parseOctetString, run_bytes, Option.some.injEq, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨d, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨a, rfl, rfl⟩
  have hpub : ∀ r, OptIs 0x81#u8 parseBitString (pk.map (BitString.mk 0)) r ↔
      r = encOpt (encBits 0x81#u8) pk := by
    intro r
    rcases pk with _ | a
    · rfl
    · simp only [Option.map_some, OptIs, encOpt, run_bitString_iff]
      constructor
      · rintro ⟨d, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨_, rfl, rfl⟩
  have hseq : Within (parseSequence [
      plainILC (tagId 2#u8) parseVersion,
      plainILC (tagId 48#u8) (algorithmIdentifier supported),
      plainILC (tagId 4#u8) parseOctetString,
      optionILC (tagId 0xa0#u8) parseOctetString,
      optionILC (tagId 0x81#u8) parseBitString]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl | rfl | rfl | rfl) id <;>
        first | exact within_twin _ _ _ | exact (within_twin _ _ _).synth _) none
  refine (run_ILC_iff 48#u8 (by simp) _ hseq l [] hl _).trans ?_
  have e0 : encOpt encAny none = [] := rfl
  simp only [encOak, encAlgId, e0, List.append_nil, encOid, oidBytes_mkOid h16, encEnum, List.append_assoc]
  constructor
  · rintro ⟨body, rfl, h⟩
    have hb := contents_lt _ _ hl
    obtain ⟨d1, t1, rfl, h1, h⟩ := (run_seq_iff 2#u8 (by simp) _ within_version _ _ _ hb _ _).mp h
    simp only [List.length_append] at hb
    obtain ⟨d2, t2, rfl, h2, h⟩ := (run_seq_iff 48#u8 (by simp) _ ha _ _ _ (by omega) _ _).mp h
    simp only [List.length_append] at hb
    obtain ⟨d3, t3, rfl, h3, h⟩ := (run_seq_iff 4#u8 (by simp) _ within_octets _ _ _ (by omega) _ _).mp h
    simp only [List.length_append] at hb
    obtain ⟨r1, r2, rfl, h4, h5⟩ := (run_opts_iff 0xa0#u8 0x81#u8 (by simp) (by simp) (by simp) _ _
      within_octets within_bitString _ _ _ (by omega)).mp h
    rw [hopt] at h4
    rw [hpub] at h5
    rw [run_algorithm_iff hc supported hs d2 (contents_lt 48#u8 _ (by omega))] at h2
    obtain ⟨n, hn, rfl, rfl⟩ := (run_version_iff _ _).mp h1
    simp only [parseOctetString, run_bytes, Option.some.injEq, Prod.mk.injEq, and_true] at h3
    exact ⟨n, hn, rfl, by rw [h2, h3, h4, h5]⟩
  · rintro ⟨n, hn, rfl, rfl⟩
    have hb := contents_lt _ _ hl
    refine ⟨_, rfl, (run_seq_iff 2#u8 (by simp) _ within_version _ _ _ hb _ _).mpr ⟨_, _, rfl,
      (run_version_iff _ _).mpr ⟨n, hn, rfl, rfl⟩, ?_⟩⟩
    simp only [List.length_append] at hb
    refine (run_seq_iff 48#u8 (by simp) _ ha _ _ _ (by simp only [List.length_append]; omega) _ _).mpr
      ⟨_, _, rfl, (run_algorithm_iff hc supported hs _ (contents_lt 48#u8 _ (by omega))).mpr rfl, ?_⟩
    refine (run_seq_iff 4#u8 (by simp) _ within_octets _ _ _ (by simp only [List.length_append]; omega) _ _).mpr
      ⟨_, _, rfl, by simp [parseOctetString], ?_⟩
    exact (run_opts_iff 0xa0#u8 0x81#u8 (by simp) (by simp) (by simp) _ _
      within_octets within_bitString _ _ _ (by simp only [List.length_append]; omega)).mpr
      ⟨_, _, rfl, (hopt _).mpr rfl, (hpub _).mpr rfl⟩

/-- `pkcs8::decode_curve`'s reader accepts what `oneAsymmetricKey` accepts
with that OID, no parameters, and a public key, if there is one, of no unused
bits in a version 1 document, whose private key is one whole OCTET STRING to
EverParse. It returns the same keys. -/
theorem decodeCurve_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (l sk : List U8) (pk : Option (List U8))
    (hl : l.length < 65536) :
    decodeCurve (mkOid c) l = some (sk, pk) ↔ ∃ v ats inner,
      oneAsymmetricKey supported l =
        some ((v, (arcs, .inr none), inner, ats, pk.map (BitString.mk 0)), l.length) ∧
      parseILC octetStringId parseOctetString inner = some (sk, inner.length) ∧
      (v = 0 → pk = none) := by
  have h : Within (oneAsymmetricKey supported) := within_ILC _ _
  have hin : ∀ inner, inner.length < 65536 →
      (parseILC octetStringId parseOctetString inner = some (sk, inner.length) ↔
        inner = derTlv 4#u8 sk) := by
    intro inner hi
    rw [run_whole (within_ILC _ _)]
    refine (run_ILC_iff 4#u8 (by simp) _ within_octets inner [] hi sk).trans ?_
    simp [parseOctetString]
  have hlen : ∀ n ats inner, l = encOak ⟨n, mkOid c, none, inner, ats, pk⟩ → inner.length < 65536 := by
    rintro n ats inner rfl
    have := contents_lt _ _ hl
    simp only [List.length_append] at this
    exact contents_lt 4#u8 _ (by omega)
  rw [decodeCurve_iff h16 hl]
  constructor
  · rintro ⟨n, ats, hn, hv, he⟩
    exact ⟨n, ats, _, (run_whole h _ _).mpr ((run_oak_iff hc h16 supported hw hs l _ _ _ _ hl).mpr
      ⟨n, hn, rfl, he⟩), (hin _ (hlen _ _ _ he)).mpr rfl, fun h => hv (by exact_mod_cast h)⟩
  · rintro ⟨v, ats, inner, h1, h2, h3⟩
    obtain ⟨n, hn, rfl, he⟩ := (run_oak_iff hc h16 supported hw hs l _ _ _ _ hl).mp ((run_whole h _ _).mp h1)
    obtain rfl := (hin _ (hlen _ _ _ he)).mp h2
    exact ⟨n, ats, hn, fun h => h3 (by exact_mod_cast h), he⟩

/-! ## The Rust, against EverParse -/

/-- `spki::decode`, given Ed25519's or X25519's OID, returns a key exactly
when EverParse's `subjectPublicKeyInfo` accepts, with that key. -/
theorem spki_decode_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (der : Slice U8) (ids : Slice high.asn1.ObjectId)
    (hi : ids.val = [mkOid c]) (hl : der.length < 65536) :
    high.spki.decode der ids none ⦃ r => ∀ k : List U8, (∃ s, r = .Ok s ∧ s.val = k) ↔
      subjectPublicKeyInfo supported der.val = some (((arcs, .inr none), ⟨0, k⟩), der.length) ⦄ := by
  apply WP.spec_mono (spki_decode_spec der ids none)
  intro r hr k
  rw [hi] at hr
  refine Iff.trans ?_ (decodeSpki_everparse hc h16 supported hw hs der.val k hl)
  rcases r with s | e <;> simp only [Option.map_none] at hr <;> rw [hr] <;> simp

/-- `pkcs8::decode_curve`, given Ed25519's or X25519's OID, returns a key
exactly when `oneAsymmetricKey` accepts, as `decodeCurve_everparse` says. -/
theorem decode_curve_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (supported : List (List Nat × Parser β)) (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (der : Slice U8) (hl : der.length < 65536) :
    high.pkcs8.decode_curve der (mkOid c) ⦃ r => ∀ (sk : List U8) (pk : Option (List U8)),
      (∃ s p, r = .Ok (s, p) ∧ s.val = sk ∧ p.map (·.val) = pk) ↔ ∃ v ats inner,
        oneAsymmetricKey supported der.val =
          some ((v, (arcs, .inr none), inner, ats, pk.map (BitString.mk 0)), der.length) ∧
        parseILC octetStringId parseOctetString inner = some (sk, inner.length) ∧
        (v = 0 → pk = none) ⦄ := by
  apply WP.spec_mono (decode_curve_spec der (mkOid c))
  intro r hr sk pk
  refine Iff.trans ?_ (decodeCurve_everparse hc h16 supported hw hs der.val sk pk hl)
  rcases r with ⟨s, p⟩ | e <;> simp only at hr <;> rw [hr] <;> simp

/-- The OIDs those are proven for are `asn1::oid::id_ed25519` and `id_X25519`,
which hold EverParse's encodings of 1.3.101.112 and 1.3.101.110. -/
theorem ed25519Oid_arcs : ∃ c, ed25519Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 101, 112] :=
  ⟨_, rfl, by simp, ed25519_arcs⟩

theorem x25519Oid_arcs : ∃ c, x25519Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 101, 110] :=
  ⟨_, rfl, by simp, x25519_arcs⟩

end rind.der
