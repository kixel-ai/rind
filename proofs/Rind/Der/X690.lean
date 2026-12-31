module
public import Rind.Der.Encode
public import Rind.EverParseDer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Rind's DER readers against EverParse's

Each reader `Rind.Der` states accepts a document of at most `maxDer` octets, the
longest `der::read_tlv` reads, exactly when EverParse's ASN1* parsers
(`Rind.EverParseDer`) read the whole of it, and returns the same values. The last
section says so of the Rust: `spki::decode`, `pkcs8::decode_curve`,
`sec1::decode` and `decode_pkcs8`, RSA's four `*_components`, ML-DSA's
`decode_spki` and `decode_pkcs8`, and `ecdsa::der_to_fixed`.

EverParse has RFC 5280's `SubjectPublicKeyInfo` itself. It has no PKCS#1, PKCS#8,
SEC 1, ECDSA signature or ML-DSA private key, so "Schemas EverParse lacks" writes
those over its syntax, and they are rind's own. What a statement narrows, as
aws-lc does, it says: a BIT STRING has no unused bits, `attributes` are opaque,
and an RSA integer is not negative.
-/

namespace rind.der
open rind.spec.everparse

variable {α β γ : Type}

/-- The longest document `der::read_tlv` reads: 4 octets of tag and length, and
65535 of contents. -/
abbrev maxDer : Nat := 65539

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

theorem run_defaultable_cons (d : Option α) (p : Parser α) (x : U8) (b : List U8) :
    run (parseDefaultable d p) (x :: b) = run p (x :: b) := by
  rw [run_defaultable]
  cases d <;> rfl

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

theorem readLen_none_everparse {b : List U8} (h : readLen b = none) (hb : b.length ≤ maxDer)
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
      have : m = x.val - 128 := by
        unfold parseBoundedInteger at h7
        split_ifs at h7
        simp at h7
        exact h7.2.symm
      simp [maxDer] at hb ⊢
      omega

theorem run_LC (p : Parser α) (hp : Within p) (b : List U8) (hb : b.length ≤ maxDer) :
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
    (hb : b.length ≤ maxDer) :
    run (parseILC (tagId tag) p) b = match readTlv tag b with
      | some (c, t) =>
        (match run p c with
        | some (v, []) => some (v, t)
        | _ => none)
      | none => none := by
  rw [parseILC, run_synth, run_nondep, run_filter]
  rcases b with _ | ⟨x, b⟩
  · simp [run_ident_nil, readTlv]
  have hb' : b.length ≤ maxDer := by simp at hb; omega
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

/-! ## A value's reader, and a parser

`As R v p w`: of any input `der::read_tlv` can read whole, `R` reads `v` exactly
when `p` reads `w`, and both leave the same rest. A lemma per field states it,
and the containers' follow by the rest each leaves. -/

def As (R : List U8 → Option (α × List U8)) (v : α) (p : Parser β) (w : β) : Prop :=
  ∀ b t, b.length ≤ maxDer → (R b = some (v, t) ↔ run p b = some (w, t))

theorem run_length {p : Parser α} {b t : List U8} {v : α} (h : run p b = some (v, t)) :
    t.length ≤ b.length := by
  unfold run at h
  rcases h1 : p b with _ | ⟨w, k⟩ <;> rw [h1] at h <;> simp at h
  rw [← h.2]; simp

theorem readTlv_length {tag : U8} {b c t : List U8} (h : readTlv tag b = some (c, t)) :
    c.length ≤ b.length ∧ t.length ≤ b.length := by
  rw [(readTlv_sound h).1]
  simp [derTlv]
  omega

/-- `As`, of the contents under a tag. -/
theorem tlv_iff (tag : U8) (ht : tag.val % 32 < 31) {p : Parser α} (hp : Within p) {w : α}
    {Q : List U8 → Prop} (hQ : ∀ c, c.length ≤ maxDer → (Q c ↔ run p c = some (w, [])))
    {b t : List U8} (hb : b.length ≤ maxDer) :
    (∃ c, readTlv tag b = some (c, t) ∧ Q c) ↔ run (parseILC (tagId tag) p) b = some (w, t) := by
  rw [run_ILC tag ht p hp b hb]
  rcases h : readTlv tag b with _ | ⟨c, t'⟩
  · simp
  · have hq := hQ c ((readTlv_length h).1.trans hb)
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩, hc⟩
      rw [hq.mp hc]
    · intro h1
      refine ⟨c, ⟨rfl, ?_⟩, hq.mpr ?_⟩ <;> rcases h2 : run p c with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;>
        rw [h2] at h1 <;> simp at h1
      · exact h1.2
      · rw [h1.1]

/-- `whole`, of a document. -/
theorem whole_iff {R : List U8 → Option (α × List U8)} {v : α} {p : Parser β} {w : β}
    (h : As R v p w) (hp : Within p) {l : List U8} (hl : l.length ≤ maxDer) :
    whole R l = some v ↔ p l = some (w, l.length) := by
  rw [run_whole hp, ← h l [] hl, whole]
  rcases R l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp

/-! ## Contents -/

theorem within_octets : Within parseOctetString := within_bytes

theorem within_bitString : Within parseBitString :=
  (within_u8.filter _).andThen fun _ => (within_bytes.filter _).synth _


theorem readBits_iff {tag : U8} {b k t : List U8} :
    readBits tag b = some (k, t) ↔ readTlv tag b = some (0#u8 :: k, t) := by
  unfold readBits
  rcases readTlv tag b with _ | ⟨_ | ⟨x, c⟩, t'⟩
  · simp
  · simp
  · have : x.val = 0 ↔ x = 0#u8 := ⟨fun h => UScalar.eq_of_val_eq (by simpa using h), by rintro rfl; rfl⟩
    by_cases hx : x = 0#u8 <;> simp [this, hx]

theorem as_octets (tag : U8) (ht : tag.val % 32 < 31) (c : List U8) :
    As (readTlv tag) c (parseILC (tagId tag) parseOctetString) c := by
  intro b t hb
  rw [← tlv_iff tag ht within_octets (Q := (· = c)) (by simp [parseOctetString]) hb]
  simp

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

theorem as_bits (tag : U8) (ht : tag.val % 32 < 31) (k : List U8) :
    As (readBits tag) k (parseILC (tagId tag) parseBitString) ⟨0, k⟩ := by
  intro b t hb
  rw [readBits_iff, ← tlv_iff tag ht within_bitString (Q := (· = 0#u8 :: k))
    (fun c _ => (run_bitString_iff c k).symm) hb]
  simp

theorem as_explicit (tag : U8) (ht : tag.val % 32 < 31) {R : List U8 → Option (α × List U8)} {v : α}
    {p : Parser β} {w : β} (h : As R v p w) (hp : Within p) :
    As (readExplicit tag R) v (parseILC (tagId tag) p) w := by
  intro b t hb
  rw [← tlv_iff tag ht hp (Q := fun c => R c = some (v, [])) (fun c hc => h c [] hc) hb]
  unfold readExplicit
  rcases readTlv tag b with _ | ⟨c, t'⟩
  · simp
  · rcases hr : R c with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [hr, and_comm]

/-! ### Object identifiers -/

/-- The 7-bit groups of `n`, each but the last of a subidentifier's. -/
def hiGroups (n : Nat) : List U8 :=
  if n = 0 then [] else hiGroups (n / 128) ++ [byte (n % 128 + 128)]
termination_by n

/-- X.690's octets for a subidentifier. -/
def arcOctets (n : Nat) : List U8 := hiGroups (n / 128) ++ [byte (n % 128)]

theorem hiGroups_step {s : Nat} (hs : 1 ≤ s) (x : U8) (hx : ¬ x.val < 128) :
    hiGroups (updateState s (x.val - 128)) = hiGroups s ++ [x] := by
  have := u8_lt x
  rw [hiGroups, ite_eq_right (by unfold updateState; omega)]
  have h1 : updateState s (x.val - 128) / 128 = s := by unfold updateState; omega
  have h2 : updateState s (x.val - 128) % 128 + 128 = x.val := by unfold updateState; omega
  rw [h1, h2, byte_of_val]

theorem arcOctets_step (s : Nat) (x : U8) (hx : x.val < 128) :
    arcOctets (updateState s x.val) = hiGroups s ++ [x] := by
  have h1 : updateState s x.val / 128 = s := by unfold updateState; omega
  have h2 : updateState s x.val % 128 = x.val := by unfold updateState; omega
  rw [arcOctets, h1, h2, byte_of_val]

theorem loop_sound (i : Nat) : ∀ (s : Nat) (x : U8) (b t : List U8) (v : Nat), 1 ≤ s →
    run (parseIdentifierLoop i s x) b = some (v, t) → hiGroups s ++ x :: b = arcOctets v ++ t := by
  induction i with
  | zero =>
    intro s x b t v hs h
    unfold parseIdentifierLoop at h
    split_ifs at h with h1 <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [arcOctets_step s x h1]
  | succ i ih =>
    intro s x b t v hs h
    unfold parseIdentifierLoop at h
    split_ifs at h with h1
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      simp [arcOctets_step s x h1]
    · rw [run_andThen] at h
      rcases b with _ | ⟨y, b⟩ <;> simp only [run_u8, run_u8_nil] at h
      · simp at h
      rw [← ih _ y b t v (by unfold updateState; omega) h, hiGroups_step hs x h1]
      simp

/-- A subidentifier is read from its own octets only. -/
theorem alt_sound {b t : List U8} {v : Nat} (h : run parseIdentifierU32Alt b = some (v, t)) :
    b = arcOctets v ++ t := by
  rw [parseIdentifierU32Alt, run_andThen] at h
  rcases b with _ | ⟨x, b⟩ <;> simp only [run_u8, run_u8_nil] at h
  · simp at h
  unfold parseIdentifierHeadAlt at h
  split_ifs at h with h1 h2
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    have := arcOctets_step 0 x h1
    rw [show updateState 0 x.val = x.val by simp [updateState], hiGroups] at this
    simp [this]
  · simp at h
  · rw [parseIdentifierHead', run_andThen] at h
    rcases b with _ | ⟨y, b⟩ <;> simp only [run_u8, run_u8_nil] at h
    · simp at h
    rw [← loop_sound 3 _ y b t v (by omega) h]
    have hx := u8_lt x
    have e1 : (x.val - 128) / 128 = 0 := by omega
    have e2 : (x.val - 128) % 128 + 128 = x.val := by omega
    rw [hiGroups, ite_eq_right h2, e1, e2, byte_of_val, hiGroups]
    simp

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

theorem arcs_sound (n : Nat) : ∀ (d : List U8) (vs : List Nat), d.length ≤ n →
    run (parseList parseIdentifierU32Alt) d = some (vs, []) → d = vs.flatMap arcOctets := by
  induction n with
  | zero =>
    intro d vs hd h
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hd)
    rw [run_list_nil] at h
    simp at h
    simp [h]
  | succ n ih =>
    intro d vs hd h
    rcases d with _ | ⟨x, d⟩
    · rw [run_list_nil] at h
      simp at h
      simp [h]
    · rw [run_list_cons] at h
      rcases h1 : parseIdentifierU32Alt (x :: d) with _ | ⟨v, k⟩ <;> rw [h1] at h <;> simp only at h
      · simp at h
      split_ifs at h with hk
      rcases h2 : run (parseList parseIdentifierU32Alt) ((x :: d).drop k) with _ | ⟨ws, t⟩ <;>
        rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      rw [alt_sound (b := x :: d) (v := v) (t := (x :: d).drop k) (by rw [run, h1]),
        ih _ ws (by simp only [List.length_drop]; omega) h2]
      simp

/-- `arcs` is the OID whose contents are `c`, and only `c`. -/
def OidArcs (c : List U8) (arcs : List Nat) : Prop := ∀ d, run parseOid d = some (arcs, []) ↔ d = c

theorem oid_sound {d : List U8} {arcs : List Nat} (h : run parseOid d = some (arcs, [])) :
    ∃ x vs, d = x :: vs.flatMap arcOctets ∧ arcs = (decodeOidHead x).1 :: (decodeOidHead x).2 :: vs := by
  rw [parseOid, run_synth, run_nondep] at h
  rcases d with _ | ⟨x, d⟩ <;> simp only [run_u8, run_u8_nil] at h
  · simp at h
  rcases h1 : run (parseList parseIdentifierU32Alt) d with _ | ⟨vs, t⟩ <;> rw [h1] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨x, vs, by rw [← arcs_sound _ d vs (Nat.le_refl _) h1], rfl⟩

/-- Octets EverParse reads as `arcs` are the only ones: DER has one encoding of
an OID. -/
theorem oidArcs_of {c : List U8} {arcs : List Nat} (h : run parseOid c = some (arcs, [])) :
    OidArcs c arcs := by
  refine fun d => ⟨fun hd => ?_, by rintro rfl; exact h⟩
  obtain ⟨x, vs, rfl, rfl⟩ := oid_sound h
  obtain ⟨y, ws, rfl, he⟩ := oid_sound hd
  simp only [List.cons.injEq] at he
  obtain ⟨h1, h2, rfl⟩ := he
  have hx := u8_lt x
  have hy := u8_lt y
  have : y = x := by
    apply UScalar.eq_of_val_eq
    unfold decodeOidHead at h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2 <;> omega
  rw [this]

theorem within_oid : Within parseOid := (within_u8.nondep (within_list within_alt)).synth _

theorem as_oid {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16) :
    As readOid (mkOid c) (parseILC oidId parseOid) arcs := by
  intro b t hb
  rw [show oidId = tagId 6#u8 from rfl, ← tlv_iff 6#u8 (by simp) within_oid (Q := (· = c))
    (fun d _ => (hc d).symm) hb]
  unfold readOid
  rcases readTlv 6#u8 b with _ | ⟨d, t'⟩
  · simp
  · by_cases hd : d.length ≤ 16
    · simp [hd, mkOid_inj hd h16, and_comm]
    · have : d ≠ c := by rintro rfl; exact hd h16
      simp [hd, this]

/-! ### Integers -/

theorem validUnsignedRepr_eq (c : List U8) : validUnsignedRepr c = minimalInt c := by
  rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp only [validUnsignedRepr, minimalInt]
  by_cases hb : b.val < 128
  · have : ¬ 127 < b.val := by omega
    simp [hb, this]
  · have : 127 < b.val := by omega
    simp [hb, this]

theorem run_integer (bound : Nat) (c : List U8) :
    run (parseUntaggedBoundedInteger bound) c =
      if c.length ≤ bound ∧ minimalInt c then some (mkInteger c, []) else none := by
  unfold run parseUntaggedBoundedInteger
  rw [validUnsignedRepr_eq]
  by_cases h1 : c.length > bound
  · have : ¬ c.length ≤ bound := by omega
    simp [h1, this]
  · have : c.length ≤ bound := by omega
    by_cases h2 : minimalInt c <;> simp [h1, h2, this]

theorem beNat_derUInt (n : Nat) : beNat (derUInt n) = n := by
  conv_rhs => rw [← beNat_beMin n]
  unfold derUInt
  rcases beMin n with _ | ⟨b, t⟩
  · simp [byte_zero, beNat_cons_zero]
  · dsimp only
    split_ifs
    · rfl
    · rw [byte_zero, beNat_cons_zero]

/-- Minimal contents are two's complement for `n` exactly when they are
`derUInt n`. -/
theorem mkInteger_iff {c : List U8} (hm : minimalInt c = true) (n : Nat) :
    mkInteger c = n ↔ c = derUInt n := by
  have hs : beNat c < 2 ^ (8 * c.length - 1) ↔ isNeg c = false := by
    rcases c with _ | ⟨a, t⟩
    · simp [minimalInt] at hm
    · have h1 := beNat_append [a] t
      have h2 := beNat_lt t
      have h3 : 2 ^ (8 * (a :: t).length - 1) = 128 * 256 ^ t.length := by
        rw [show 8 * (a :: t).length - 1 = 7 + 8 * t.length by simp; omega, Nat.pow_add, Nat.pow_mul]
      have h4 : beNat [a] = a.val := by simp [beNat, leNat]
      simp only [List.singleton_append, h4] at h1
      rw [h1, h3]
      simp only [isNeg, decide_eq_false_iff_not, not_le]
      constructor
      · intro h
        by_contra hn
        have := Nat.mul_le_mul_right (256 ^ t.length) (by omega : 128 ≤ a.val)
        omega
      · intro h
        have := Nat.mul_le_mul_right (256 ^ t.length) (by omega : a.val + 1 ≤ 128)
        rw [Nat.add_mul] at this
        omega
  unfold mkInteger
  rw [beToN_eq]
  by_cases hn : isNeg c = false
  · rw [ite_eq_left (hs.mpr hn)]
    constructor
    · intro h
      rw [← Int.natCast_inj.mp h]
      exact derUInt_of_minimal hm hn
    · intro h
      rw [h, beNat_derUInt]
  · rw [ite_eq_right (fun h => hn (hs.mp h))]
    constructor
    · intro h
      have h1 := beNat_lt c
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at h1
      have : ((2 : Int) ^ (8 * c.length)) = ((2 ^ (8 * c.length) : Nat) : Int) := by push_cast; rfl
      rw [this] at h
      omega
    · rintro rfl
      exact absurd (isNeg_derUInt n) hn

/-- `asn1_bounded_integer`'s contents, bounded only as every document is. -/
def parseInteger : Parser Int := parseUntaggedBoundedInteger maxDer

theorem within_integer (bound : Nat) : Within (parseUntaggedBoundedInteger bound) := by
  intro b v k h
  unfold parseUntaggedBoundedInteger at h
  split_ifs at h
  simp at h
  omega

theorem within_parseInteger : Within parseInteger := within_integer _

theorem run_integer_iff {bound : Nat} {c : List U8} (hc : c.length ≤ bound) (n : Nat) :
    run (parseUntaggedBoundedInteger bound) c = some ((n : Int), []) ↔ c = derUInt n := by
  rw [run_integer]
  by_cases hm : minimalInt c
  · simp [hc, hm, mkInteger_iff hm]
  · have : c ≠ derUInt n := by rintro rfl; exact hm (minimalInt_derUInt n)
    simp [hm, this]

theorem readInt_iff {b t : List U8} {n : Nat} :
    readInt b = some (derUInt n, t) ↔ readTlv 2#u8 b = some (derUInt n, t) := by
  unfold readInt
  rcases readTlv 2#u8 b with _ | ⟨c, t'⟩
  · simp
  · by_cases hm : minimalInt c
    · simp [hm]
    · have : c ≠ derUInt n := by rintro rfl; exact hm (minimalInt_derUInt n)
      simp [hm, this]

theorem as_int (n : Nat) : As readInt (derUInt n) (parseILC integerId parseInteger) (n : Int) := by
  intro b t hb
  rw [readInt_iff, show integerId = tagId 2#u8 from rfl,
    ← tlv_iff 2#u8 (by simp) within_parseInteger (Q := (· = derUInt n))
      (fun c hc => (run_integer_iff hc n).symm) hb]
  simp

/-- `mk_restricted_field asn1_integer`, to a version among `vals`. -/
def parseVersion (vals : List Nat) : Parser Int :=
  parseFilter (parseUntaggedBoundedInteger 20) fun x => x ∈ vals.map Int.ofNat

theorem within_version (vals : List Nat) : Within (parseVersion vals) := (within_integer _).filter _

/-- A version the reader and the schema both allow. -/
theorem as_version {vals vals' : List Nat} {n : Nat} (hn : n < 2) (h : n ∈ vals) (h' : n ∈ vals') :
    As (readEnum vals) n (parseILC integerId (parseVersion vals')) (n : Int) := by
  intro b t hb
  have hb2 : (byte n).val = n := by simp; omega
  rw [show integerId = tagId 2#u8 from rfl,
    ← tlv_iff 2#u8 (by simp) (within_version _) (Q := (· = derUInt n)) ?_ hb]
  · have e := readInt_iff (b := b) (t := t) (n := n)
    simp only [exists_eq_right]
    rw [← e, derUInt_lt_two hn]
    unfold readEnum
    rcases readInt b with _ | ⟨_ | ⟨x, _ | ⟨y, c⟩⟩, t'⟩
    · simp
    · simp
    · have : x = byte n ↔ x.val = n := ⟨by rintro rfl; exact hb2, fun e => by rw [← e, byte_of_val]⟩
      by_cases hx : x.val = n
      · simp [this, hx, h]
      · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, this, hx, false_and, iff_false]
        split_ifs <;> simp [hx]
    · simp
  · intro c _
    rw [parseVersion, run_filter, run_integer]
    by_cases hc : c = derUInt n
    · subst hc
      have h1 := (mkInteger_iff (minimalInt_derUInt n) n).mpr rfl
      have h2 : (derUInt n).length ≤ 20 := by rw [derUInt_lt_two hn]; simp
      simp [h1, h2, minimalInt_derUInt, h']
    · simp only [hc, false_iff]
      by_cases hm : c.length ≤ 20 ∧ minimalInt c
      · have := (mkInteger_iff hm.2 n).not.mpr hc
        simp only [hm, and_self, ite_true]
        split_ifs <;> simp [this]
      · simp [hm]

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

theorem within_plain (id : Id) (p : Parser α) (id' : Id) :
    Within (parseItemTwin (plainILC id p) id') := within_twin id p id'

theorem within_option (id : Id) (p : Parser α) (id' : Id) :
    Within (parseItemTwin (optionILC id p) id') := (within_twin id p id').synth _

/-- A PLAIN field, then the rest. -/
theorem plain_iff {R : List U8 → Option (α × List U8)} {v : α} {id : Id} {p : Parser β} {w : β}
    (hR : As R v (parseILC id p) w) {hd : Item} {tl : List Item} {ws : SequenceT (hd :: tl)}
    {Q : List U8 → Prop} (hQ : ∀ t, t.length ≤ maxDer →
      (Q t ↔ run (parseSequence' (hd :: tl) none) t = some (ws, [])))
    {b : List U8} (hb : b.length ≤ maxDer) :
    (∃ t, R b = some (v, t) ∧ Q t) ↔
      run (parseSequence' (plainILC id p :: hd :: tl) none) b = some ((w, ws), []) := by
  rw [run_seq_cons]
  have hl : ∀ t, run (parseILC id p) b = some (w, t) → t.length ≤ maxDer :=
    fun t h => (run_length h).trans hb
  constructor
  · rintro ⟨t, h1, h2⟩
    have h1 := (hR b t hb).mp h1
    have h2 := (hQ t (hl t h1)).mp h2
    rw [h1]
    simp only [h2]
    rfl
  · intro h
    rcases h1 : run (parseILC id p) b with _ | ⟨w', t⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : run (parseSequence' (hd :: tl) none) t with _ | ⟨ws', t'⟩ <;> rw [h2] at h <;>
      simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨t, (hR b t hb).mpr h1, (hQ t (hl t h1)).mpr h2⟩

/-- A last PLAIN field. -/
theorem last_iff {R : List U8 → Option (α × List U8)} {v : α} {id : Id} {p : Parser β} {w : β}
    (hR : As R v (parseILC id p) w) {b : List U8} (hb : b.length ≤ maxDer) :
    R b = some (v, []) ↔ run (parseSequence' [plainILC id p] none) b = some (w, []) := by
  rw [run_seq_single]
  exact hR b [] hb

theorem run_ILC_ident {id id' : Id} (p : Parser α) {b t : List U8}
    (h : run parseIdentifierU32 b = some (id', t)) :
    run (parseILC id p) b = if id' = id then run (parseLC p) t else none := by
  rw [parseILC, run_synth, run_nondep, run_filter, h]
  by_cases hi : id' = id
  · simp only [hi, decide_true, ite_true]
    rcases run (parseLC p) t with _ | ⟨v, t⟩ <;> rfl
  · simp [hi]

/-- An OPTION field's value, and what it leaves: all of `b` if the field is not
the next. -/
def OptIs (tag : U8) (p : Parser α) (o : Option α) (b t : List U8) : Prop :=
  match o with
  | none => t = b ∧ b.head? ≠ some tag
  | some v => run (parseILC (tagId tag) p) b = some (v, t)

/-- With nothing left, each field takes its default. -/
theorem run_seq_nil (hd : Item) (tl : List Item) :
    run (parseSequence' (hd :: tl) none) [] = (defaultItems (hd :: tl)).map (·, []) := by
  rcases tl with _ | ⟨hd', tl⟩
  · rw [parseSequence', run_defaultable]
    simp only [ite_true]
    cases defaultItems [hd] <;> simp [run_andThen, parseState, run_ident_nil]
  · rcases hd with ⟨α, s, fp⟩ | ⟨α, s, fp⟩ <;> rw [parseSequence', run_defaultable] <;>
      simp only [ite_true] <;> generalize defaultItems _ = d <;> cases d <;>
      simp [run_andThen, parseState, run_ident_nil]

/-- An identifier read ahead is as good as one yet to read. -/
theorem run_seq_ahead (hd : Item) (tl : List Item) {x : U8} {b t : List U8} {id : Id}
    (h : run parseIdentifierU32 (x :: b) = some (id, t)) :
    run (parseSequence' (hd :: tl) (some id)) t = run (parseSequence' (hd :: tl) none) (x :: b) := by
  rcases tl with _ | ⟨hd', tl⟩
  · rw [parseSequence', parseSequence', run_defaultable, run_defaultable]
    simp [run_andThen, parseState, h]
  · rcases hd with ⟨α, s, fp⟩ | ⟨α, s, fp⟩ <;>
      rw [parseSequence', parseSequence', run_defaultable, run_defaultable] <;>
      simp [run_andThen, parseState, h]

theorem run_option_cons (tag : U8) (p : Parser α) (hd : Item) (tl : List Item) (b : List U8)
    (o : Option α) (ws : SequenceT (hd :: tl)) (ht : tag.val % 32 < 31) :
    run (parseSequence' (optionILC (tagId tag) p :: hd :: tl) none) b = some ((o, ws), []) ↔
      ∃ t, OptIs tag p o b t ∧ run (parseSequence' (hd :: tl) none) t = some (ws, []) := by
  rcases b with _ | ⟨x, b⟩
  · have e : ∀ v t, ¬ run (parseILC (tagId tag) p) [] = some (v, t) := by
      simp [parseILC, run_synth, run_nondep, run_filter, run_ident_nil]
    rw [run_seq_nil]
    rcases o with _ | v
    · simp only [OptIs, List.head?_nil, ne_eq, reduceCtorEq, not_false_eq_true, and_true,
        exists_eq_left, run_seq_nil]
      simp only [optionILC, defaultItems, defaultItem]
      rcases defaultItems (hd :: tl) with _ | d
      · simp
      · simp
    · simp only [OptIs, e, false_and, exists_false, iff_false]
      simp only [optionILC, defaultItems, defaultItem]
      rcases defaultItems (hd :: tl) with _ | d
      · simp
      · simp
  · have hx : ∀ {id t}, run parseIdentifierU32 (x :: b) = some (id, t) → (id = tagId tag ↔ x = tag) := by
      intro id t h
      constructor
      · rintro rfl; exact ((run_ident_iff tag ht x b t).mp h).1
      · rintro rfl; rw [run_ident_low x b ht] at h; simp at h; exact h.1.symm
    simp only [optionILC]
    rw [parseSequence', run_defaultable_cons]
    simp only [run_andThen, parseState]
    have e0 : run (parseSequence' (hd :: tl) none) (x :: b) = match run parseIdentifierU32 (x :: b) with
        | some (id, t) => run (parseSequence' (hd :: tl) (some id)) t
        | none => none := by
      rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id, t⟩
      · rcases tl with _ | ⟨hd', tl⟩
        · rw [parseSequence', run_defaultable]
          simp [run_andThen, parseState, h]
        · rcases hd with ⟨α, s, fp⟩ | ⟨α, s, fp⟩ <;> rw [parseSequence', run_defaultable] <;>
            simp [run_andThen, parseState, h]
      · exact (run_seq_ahead hd tl h).symm
    rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id, t⟩
    · have e1 : ∀ v t, ¬ run (parseILC (tagId tag) p) (x :: b) = some (v, t) := by
        simp [parseILC, run_synth, run_nondep, run_filter, h]
      rw [h] at e0
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      rcases o with _ | v
      · rintro t ⟨rfl, -⟩; rw [e0]; simp
      · intro t h; exact absurd h (e1 v t)
    · rw [h] at e0
      simp only at e0
      by_cases hi : id = tagId tag
      · have hxt := (hx h).mp hi
        have e1 := run_ILC_ident (id := tagId tag) p h
        rw [ite_eq_left hi] at e1
        simp only [hi, decide_true, ite_true, run_nondep, run_synth, parseILCTwin]
        rcases o with _ | v
        · simp only [OptIs, hxt, List.head?_cons, ne_eq, not_true_eq_false, and_false, false_and,
            exists_false, iff_false]
          rcases run (parseLC p) t with _ | ⟨v, t⟩
          · simp
          · dsimp only
            rcases run (parseSequence' (hd :: tl) none) t with _ | ⟨w, t⟩
            · simp
            · simp
        · simp only [OptIs, e1]
          rcases run (parseLC p) t with _ | ⟨v', t⟩
          · simp
          · simp only [Option.some.injEq, Prod.mk.injEq, and_assoc]
            constructor
            · intro h
              rcases h2 : run (parseSequence' (hd :: tl) none) t with _ | ⟨w, t'⟩ <;> rw [h2] at h <;>
                simp only at h
              · simp at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨t, rfl, rfl, h2⟩
            · rintro ⟨_, rfl, rfl, h2⟩
              rw [h2]
      · have hxt : x ≠ tag := fun e => hi ((hx h).mpr e)
        have e1 := run_ILC_ident (id := tagId tag) p h
        rw [ite_eq_right hi] at e1
        simp only [hi, decide_false, Bool.false_eq_true, ite_false, run_nondep, run_ret]
        rcases o with _ | v
        · simp only [OptIs, List.head?_cons, ne_eq, Option.some.injEq, hxt, not_false_eq_true, and_true,
            exists_eq_left, e0]
          rcases run (parseSequence' (hd :: tl) (some id)) t with _ | ⟨w, t'⟩
          · simp
          · simp
        · simp only [OptIs, e1, reduceCtorEq, false_and, exists_false, iff_false]
          rcases run (parseSequence' (hd :: tl) (some id)) t with _ | ⟨w, t'⟩
          · simp
          · simp

theorem run_option_last (tag : U8) (p : Parser α) (b : List U8) (o : Option α) :
    run (parseSequence' [optionILC (tagId tag) p] none) b = some (o, []) ↔ OptIs tag p o b [] := by
  rcases b with _ | ⟨x, b⟩
  · have e : ∀ v t, ¬ run (parseILC (tagId tag) p) [] = some (v, t) := by
      simp [parseILC, run_synth, run_nondep, run_filter, run_ident_nil]
    rw [run_seq_nil]
    rcases o with _ | v <;> simp [OptIs, optionILC, defaultItems, defaultItem, e]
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
    · simp only [OptIs, reduceCtorEq, false_and, iff_false]
      rcases run (parseILC (tagId tag) p) (x :: b) with _ | ⟨v, t⟩ <;> intro h <;> cases h
    · simp only [OptIs]
      rcases run (parseILC (tagId tag) p) (x :: b) with _ | ⟨v, t⟩ <;> constructor <;> intro h <;>
        cases h <;> rfl

/-- A reader of values under `tag`. -/
def Under (tag : U8) (R : List U8 → Option (α × List U8)) : Prop :=
  ∀ b v t, R b = some (v, t) → b.head? = some tag

theorem under_tlv (tag : U8) : Under tag (readTlv tag) := by
  intro b v t h
  rw [(readTlv_sound h).1]
  simp [derTlv]

theorem under_bits (tag : U8) : Under tag (readBits tag) :=
  fun b _ t h => under_tlv tag b _ t (readBits_iff.mp h)

theorem under_explicit (tag : U8) (R : List U8 → Option (α × List U8)) :
    Under tag (readExplicit tag R) := by
  intro b v t h
  unfold readExplicit at h
  rcases h1 : readTlv tag b with _ | ⟨c, t'⟩ <;> rw [h1] at h <;> simp only at h
  · simp at h
  · exact under_tlv tag b _ _ h1

/-- `As`, of an optional field's value. -/
def OptAs (R : List U8 → Option (α × List U8)) (p : Parser β) : Option α → Option β → Prop
  | none, none => True
  | some v, some w => As R v p w
  | _, _ => False

theorem optIs_iff {tag : U8} {R : List U8 → Option (α × List U8)} (hu : Under tag R)
    {p : Parser β} {o : Option α} {o' : Option β} (h : OptAs R (parseILC (tagId tag) p) o o')
    {b t : List U8} (hb : b.length ≤ maxDer) :
    readCtx tag R b = some (o, t) ↔ OptIs tag p o' b t := by
  have hs : ∀ v, readCtx tag R b = some (some v, t) ↔ R b = some (v, t) := by
    intro v
    unfold readCtx
    rcases b with _ | ⟨x, b⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, false_iff]
      intro h; simpa using hu _ _ _ h
    · by_cases hx : x = tag
      · simp only [hx, ite_true]
        rcases R (tag :: b) with _ | ⟨v', t'⟩ <;> simp
      · simp only [hx, ite_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, false_iff]
        intro h; exact hx (by simpa using hu _ _ _ h)
  rcases o with _ | v <;> rcases o' with _ | w
  · unfold readCtx OptIs
    rcases b with _ | ⟨x, b⟩
    · simp [eq_comm]
    · by_cases hx : x = tag
      · simp only [hx, ite_true, List.head?_cons, ne_eq, not_true_eq_false, and_false, iff_false]
        rcases R (tag :: b) with _ | ⟨v', t'⟩ <;> simp
      · simp only [hx, ite_false, List.head?_cons, ne_eq, Option.some.injEq, not_false_eq_true, and_true]
        simp [eq_comm]
  · exact absurd h (by simp [OptAs])
  · exact absurd h (by simp [OptAs])
  · rw [hs, OptIs]
    exact h b t hb

theorem optIs_length {tag : U8} {p : Parser α} {o : Option α} {b t : List U8} (h : OptIs tag p o b t) :
    t.length ≤ b.length := by
  rcases o with _ | v
  · rw [h.1]
  · exact run_length h

/-- An OPTION field, then the rest. -/
theorem option_iff {tag : U8} (ht : tag.val % 32 < 31) {R : List U8 → Option (α × List U8)}
    (hu : Under tag R) {p : Parser β} {o : Option α} {o' : Option β}
    (h : OptAs R (parseILC (tagId tag) p) o o') {hd : Item} {tl : List Item}
    {ws : SequenceT (hd :: tl)} {Q : List U8 → Prop} (hQ : ∀ t, t.length ≤ maxDer →
      (Q t ↔ run (parseSequence' (hd :: tl) none) t = some (ws, [])))
    {b : List U8} (hb : b.length ≤ maxDer) :
    (∃ t, readCtx tag R b = some (o, t) ∧ Q t) ↔
      run (parseSequence' (optionILC (tagId tag) p :: hd :: tl) none) b = some ((o', ws), []) := by
  rw [run_option_cons tag p hd tl b o' ws ht]
  refine exists_congr fun t => ?_
  rw [optIs_iff hu h hb]
  exact and_congr_right fun h => hQ t ((optIs_length h).trans hb)

/-- A last OPTION field. -/
theorem option_last_iff {tag : U8} {R : List U8 → Option (α × List U8)}
    (hu : Under tag R) {p : Parser β} {o : Option α} {o' : Option β}
    (h : OptAs R (parseILC (tagId tag) p) o o') {b : List U8} (hb : b.length ≤ maxDer) :
    readCtx tag R b = some (o, []) ↔
      run (parseSequence' [optionILC (tagId tag) p] none) b = some (o', []) := by
  rw [run_option_last tag p b o', optIs_iff hu h hb]

/-! ## `AlgorithmIdentifier` and `SubjectPublicKeyInfo` -/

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

theorem readAny_null_iff {b t : List U8} : readAny b = some (.null, t) ↔ readTlv 5#u8 b = some ([], t) := by
  rcases b with _ | ⟨x, b⟩
  · simp [readAny, readTlv]
  by_cases hx : x = 5#u8
  · subst hx
    simp only [readAny, readNull, ite_true]
    rcases readTlv 5#u8 (5#u8 :: b) with _ | ⟨_ | ⟨y, c⟩, t'⟩ <;> simp
  · constructor
    · intro h
      simp only [readAny, hx, ite_false] at h
      split_ifs at h <;> split at h <;> simp at h
    · intro h
      have := under_tlv 5#u8 _ _ _ h
      simp at this
      exact absurd this hx

theorem readAny_oid_iff {b t : List U8} {o : high.asn1.ObjectId} :
    readAny b = some (.oid o, t) ↔ readOid b = some (o, t) := by
  rcases b with _ | ⟨x, b⟩
  · simp [readAny, readOid, readTlv]
  by_cases hx : x = 6#u8
  · subst hx
    have h5 : (6#u8 : U8) ≠ 5#u8 := by simp
    have h2 : (6#u8 : U8) ≠ 2#u8 := by simp
    have h4 : (6#u8 : U8) ≠ 4#u8 := by simp
    have h3 : (6#u8 : U8) ≠ 3#u8 := by simp
    simp only [readAny, h5, h2, h4, h3, ite_false, ite_true]
    rcases readOid (6#u8 :: b) with _ | ⟨o', t'⟩ <;> simp
  · constructor
    · intro h
      simp only [readAny, hx, ite_false] at h
      split_ifs at h <;> split at h <;> simp at h
    · intro h
      unfold readOid at h
      rcases h1 : readTlv 6#u8 (x :: b) with _ | ⟨c, t'⟩ <;> rw [h1] at h <;> simp only at h
      · simp at h
      · have := under_tlv 6#u8 _ _ _ h1
        simp at this
        exact absurd this hx

theorem readOptAny_none_iff {b : List U8} : readOptAny b = some (none, []) ↔ b = [] := by
  rcases b with _ | ⟨x, b⟩
  · simp [readOptAny]
  · simp only [readOptAny, reduceCtorEq, iff_false]
    rcases readAny (x :: b) with _ | ⟨v, t⟩ <;> simp

theorem readOptAny_some_iff {b : List U8} {v : AnyV} :
    readOptAny b = some (some v, []) ↔ readAny b = some (v, []) := by
  rcases b with _ | ⟨x, b⟩
  · simp [readOptAny, readAny]
  · simp only [readOptAny]
    rcases readAny (x :: b) with _ | ⟨w, t⟩ <;> simp

/-- Rind's parameters `p` are what EverParse, told of `supported`'s, reads as
`w` for the algorithm `arcs`. -/
def ParamsAs (supported : List (List Nat × Parser β)) (arcs : List Nat) (p : Option AnyV)
    (w : β ⊕ Option (Id × List U8)) : Prop :=
  ∀ b, b.length ≤ maxDer → (readOptAny b = some (p, []) ↔
    run (parseChoicePayload (parseSequence ignoreUnknownCrypto) supported arcs) b = some (w, []))

/-- Absent parameters, of an algorithm EverParse is not told of. -/
theorem params_none (supported : List (List Nat × Parser β)) {arcs : List Nat}
    (hs : arcs ∉ supported.map Prod.fst) : ParamsAs supported arcs none (.inr none) := by
  intro b _
  rw [readOptAny_none_iff, run_payload _ _ _ hs, run_synth, ← run_unknown b]
  rcases run (parseSequence ignoreUnknownCrypto) b with _ | ⟨y, t⟩ <;> simp

theorem run_any_iff (tag : U8) (ht : tag.val % 32 < 31) (c b : List U8) (hb : b.length ≤ maxDer) :
    run (parseSequence ignoreUnknownCrypto) b = some (some (tagId tag, c), []) ↔
      readTlv tag b = some (c, []) := by
  rw [as_octets tag ht c b [] hb]
  rcases b with _ | ⟨x, b⟩
  · rw [(run_unknown []).mpr rfl]
    simp [parseILC, run_synth, run_nondep, run_filter, run_ident_nil]
  · simp only [parseSequence, ignoreUnknownCrypto, parseSequence', run_defaultable_cons, run_andThen,
      parseState, parseItemTwin, run_synth]
    rcases h : run parseIdentifierU32 (x :: b) with _ | ⟨id, t⟩
    · simp [parseILC, run_synth, run_nondep, run_filter, h]
    · rw [run_ILC_ident _ h]
      simp only [parseAnyILCTwin, run_nondep, run_ret]
      by_cases hi : id = tagId tag
      · simp only [hi, ite_true]
        rcases run (parseLC parseOctetString) t with _ | ⟨v, t'⟩ <;> simp
      · simp only [hi, ite_false, reduceCtorEq, iff_false]
        rcases run (parseLC parseOctetString) t with _ | ⟨v, t'⟩ <;> simp [hi]

/-- NULL parameters, of an algorithm EverParse is not told of. -/
theorem params_null (supported : List (List Nat × Parser β)) {arcs : List Nat}
    (hs : arcs ∉ supported.map Prod.fst) :
    ParamsAs supported arcs (some .null) (.inr (some (nullId, []))) := by
  intro b hb
  rw [readOptAny_some_iff, readAny_null_iff, run_payload _ _ _ hs, run_synth,
    ← run_any_iff 5#u8 (by simp) [] b hb, show nullId = tagId 5#u8 from rfl]
  rcases run (parseSequence ignoreUnknownCrypto) b with _ | ⟨y, t⟩ <;> simp

theorem within_null : Within parseNull := within_ret _

theorem as_null (b t : List U8) (hb : b.length ≤ maxDer) :
    readTlv 5#u8 b = some ([], t) ↔ run (parseILC (tagId 5#u8) parseNull) b = some ((), t) := by
  rw [← tlv_iff 5#u8 (by simp) within_null (Q := (· = [])) (by simp [parseNull, parseEmpty]) hb]
  simp

theorem run_inl (q : Parser α) (b : List U8) (v : α) :
    run (parseSynth q (Sum.inl : α → α ⊕ β)) b = some (.inl v, []) ↔ run q b = some (v, []) := by
  rw [run_synth]
  rcases run q b with _ | ⟨w, t⟩ <;> simp

/-- `option_NULL_parameters`, of an algorithm EverParse has them for. -/
theorem params_option_null (arcs : List Nat) (p : Option Unit) :
    ParamsAs [(arcs, parseSequence optionNullParameters)] arcs (p.map fun _ => .null) (.inl p) := by
  intro b hb
  rw [parseChoicePayload, ite_eq_left rfl]
  refine Iff.trans ?_ (run_inl (α := Option Unit) _ b p).symm
  refine Iff.trans ?_ (run_option_last 5#u8 parseNull b p).symm
  rcases p with _ | ⟨⟩
  · simp only [Option.map_none, readOptAny_none_iff, OptIs]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact h.symm
  · simp only [Option.map_some, readOptAny_some_iff, readAny_null_iff, OptIs]
    exact as_null b [] hb

/-- A `namedCurve`. -/
theorem params_curve (arcs : List Nat) {c : List U8} {curve : List Nat} (hc : OidArcs c curve)
    (h16 : c.length ≤ 16) :
    ParamsAs [(arcs, parseSequence [plainILC oidId parseOid])] arcs (some (.oid (mkOid c))) (.inl curve) := by
  intro b hb
  rw [parseChoicePayload, ite_eq_left rfl]
  refine Iff.trans ?_ (run_inl (α := List Nat) _ b curve).symm
  rw [readOptAny_some_iff, readAny_oid_iff]
  exact last_iff (as_oid hc h16) hb

theorem as_algorithm {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) :
    As readAlgId (mkOid c, p) (parseILC sequenceId (algorithmIdentifier supported)) (arcs, w) := by
  intro b t hb
  rw [show sequenceId = tagId 48#u8 from rfl, ← tlv_iff 48#u8 (by simp) (within_algorithm supported hw)
    (Q := fun body => ∃ r, readOid body = some (mkOid c, r) ∧ readOptAny r = some (p, [])) ?_ hb]
  · unfold readAlgId
    rcases readTlv 48#u8 b with _ | ⟨body, t'⟩
    · simp
    · rcases h1 : readOid body with _ | ⟨o, r⟩
      · simp [h1]
      · rcases h2 : readOptAny r with _ | ⟨q, _ | ⟨y, ys⟩⟩ <;>
          simp [h1, h2, and_assoc]
        exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩
  · intro body hbody
    unfold algorithmIdentifier parseAnyOidWithFallback
    rw [run_andThen]
    have ho := as_oid hc h16 body
    constructor
    · rintro ⟨r, h1, h2⟩
      have h1 := (ho r hbody).mp h1
      rw [h1]
      dsimp only
      rw [run_synth, (hp r ((run_length h1).trans hbody)).mp h2]
    · intro h
      rcases h1 : run (parseILC oidId parseOid) body with _ | ⟨id, r⟩ <;> rw [h1] at h <;> simp only at h
      · simp at h
      rw [run_synth] at h
      rcases h2 : run (parseChoicePayload (parseSequence ignoreUnknownCrypto) supported id) r with
        _ | ⟨x, t'⟩ <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨r, (ho r hbody).mpr h1, (hp r ((run_length h1).trans hbody)).mpr h2⟩

theorem as_spki {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) (k : List U8) :
    As readSpkiT ((mkOid c, p), k) (subjectPublicKeyInfo supported) ((arcs, w), ⟨0, k⟩) := by
  intro b t hb
  have hseq : Within (parseSequence
      [plainILC sequenceId (algorithmIdentifier supported), plainILC bitStringId parseBitString]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl) id <;> exact within_plain _ _ _) none
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_algorithm hc h16 hw hp) (fun r hr => last_iff (as_bits 3#u8 (by simp) k) hr) hb) hb)
  unfold readSpkiT
  constructor
  · intro h
    rcases h1 : readTlv 48#u8 b with _ | ⟨body, t'⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : readAlgId body with _ | ⟨a, r⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    rcases h3 : readBits 3#u8 r with _ | ⟨k', _ | ⟨y, ys⟩⟩ <;> rw [h3] at h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨body, rfl, r, h2, h3⟩
  · rintro ⟨body, h1, r, h2, h3⟩
    simp [h1, h2, h3]

/-! ## Schemas EverParse lacks

EverParse has RFC 5280's `SubjectPublicKeyInfo`, and none of the containers
below. Each is its RFC's schema over EverParse's syntax, and is rind's own. -/

/-- `SEQUENCE { INTEGER, INTEGER }`: RFC 8017's `RSAPublicKey`, and RFC 3279's
`Ecdsa-Sig-Value`. -/
def integerPair : Parser (Int × Int) :=
  parseILC sequenceId (parseSequence [plainILC integerId parseInteger, plainILC integerId parseInteger])

/-- RFC 8017's `RSAPrivateKey` of version 0, two-prime, which has no
`otherPrimeInfos`. -/
def rsaPrivateKey : Parser (Int × Int × Int × Int × Int × Int × Int × Int × Int) :=
  parseILC sequenceId (parseSequence [plainILC integerId (parseVersion [0]),
    plainILC integerId parseInteger, plainILC integerId parseInteger,
    plainILC integerId parseInteger, plainILC integerId parseInteger,
    plainILC integerId parseInteger, plainILC integerId parseInteger,
    plainILC integerId parseInteger, plainILC integerId parseInteger])

/-- RFC 5915's `ECPrivateKey`: version 1, a private key, and explicitly tagged,
the `namedCurve` RFC 5480 restricts parameters to, and a public key. -/
def ecPrivateKey : Parser (Int × List U8 × Option (List Nat) × Option BitString) :=
  parseILC sequenceId (parseSequence [plainILC integerId (parseVersion [1]),
    plainILC octetStringId parseOctetString,
    optionILC ⟨.contextSpecific, .constructed, 0⟩ (parseILC oidId parseOid),
    optionILC ⟨.contextSpecific, .constructed, 1⟩ (parseILC bitStringId parseBitString)])

/-- RFC 5958's `OneAsymmetricKey`: version 0 or 1, its `attributes` opaque. -/
def oneAsymmetricKey (supported : List (List Nat × Parser β)) :
    Parser (Int × (List Nat × (β ⊕ Option (Id × List U8))) × List U8 × Option (List U8) × Option BitString) :=
  parseILC sequenceId (parseSequence [
    plainILC integerId (parseVersion [0, 1]),
    plainILC sequenceId (algorithmIdentifier supported),
    plainILC octetStringId parseOctetString,
    optionILC ⟨.contextSpecific, .constructed, 0⟩ parseOctetString,
    optionILC ⟨.contextSpecific, .primitive, 1⟩ parseBitString])

/-- RFC 9881's `ML-DSA-PrivateKey`: a seed, an expanded key, or both. The
parameter set fixes their lengths, which each key's constructor checks. -/
def mlDsaPrivateKey : Parser MlDsaV := parseChoice [
  (⟨.contextSpecific, .primitive, 0⟩, parseSynth (parseLC parseOctetString) .seed),
  (octetStringId, parseSynth (parseLC parseOctetString) .expanded),
  (sequenceId, parseSynth (parseLC (parseSequence
    [plainILC octetStringId parseOctetString, plainILC octetStringId parseOctetString]))
    fun k => .both k.1 k.2)]

/-- RFC 5480's parameters of `id-ecPublicKey`: a `namedCurve`, the one
alternative of EverParse's `ecpkParameters` it allows. -/
def ecAlgorithms : List (List Nat × Parser (List Nat)) :=
  [([1, 2, 840, 10045, 2, 1], parseSequence [plainILC oidId parseOid])]

/-- `rSAEncryption_oid`'s parameters in EverParse's `supported_algorithms`. -/
def rsaAlgorithms : List (List Nat × Parser (Option Unit)) :=
  [([1, 2, 840, 113549, 1, 1, 1], parseSequence optionNullParameters)]

/-! ## Each container -/

theorem optAs {R : List U8 → Option (α × List U8)} {p : Parser β} {f : α → β}
    (h : ∀ v, As R v p (f v)) : ∀ o, OptAs R p o (o.map f)
  | none => trivial
  | some v => h v

theorem readSig_everparse {l : List U8} (hl : l.length ≤ maxDer) (a b : Nat) :
    readSig l = some (derUInt a, derUInt b) ↔ integerPair l = some (((a : Int), (b : Int)), l.length) := by
  have hseq : Within (parseSequence [plainILC integerId parseInteger, plainILC integerId parseInteger]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl) id <;> exact within_plain _ _ _) none
  rw [run_whole (show Within integerPair from within_ILC _ _)]
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_int a) (fun r hr => last_iff (as_int b) hr) hb) hl)
  unfold readSig
  constructor
  · intro h
    rcases h1 : readTlv 48#u8 l with _ | ⟨body, _ | ⟨y, ys⟩⟩ <;> rw [h1] at h <;> simp only at h
    all_goals try simp at h
    rcases h2 : readInt body with _ | ⟨r, t⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    rcases h3 : readInt t with _ | ⟨s, _ | ⟨z, zs⟩⟩ <;> rw [h3] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨body, rfl, t, h2, h3⟩
  · rintro ⟨body, h1, t, h2, h3⟩
    simp [h1, h2, h3]

theorem as_oak {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) {n : Nat} (hn : n < 2)
    (key : List U8) (ats pk : Option (List U8)) :
    As readOakT ⟨n, mkOid c, p, key, ats, pk⟩ (oneAsymmetricKey supported)
      ((n : Int), (arcs, w), key, ats, pk.map (BitString.mk 0)) := by
  intro b t hb
  have hv : n ∈ [0, 1] := by simp; omega
  have hats := optAs (f := id) (fun v => as_octets 0xa0#u8 (by simp) v) ats
  rw [Option.map_id] at hats
  have hseq : Within (parseSequence [
      plainILC (tagId 2#u8) (parseVersion [0, 1]),
      plainILC (tagId 48#u8) (algorithmIdentifier supported),
      plainILC (tagId 4#u8) parseOctetString,
      optionILC (tagId 0xa0#u8) parseOctetString,
      optionILC (tagId 0x81#u8) parseBitString]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl | rfl | rfl | rfl) id <;>
        first | exact within_plain _ _ _ | exact within_option _ _ _) none
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_version hn hv hv) (fun r hr =>
    plain_iff (as_algorithm hc h16 hw hp) (fun r hr =>
    plain_iff (as_octets 4#u8 (by simp) key) (fun r hr =>
    option_iff (tag := 0xa0#u8) (by simp) (under_tlv _) hats (fun r hr =>
    option_last_iff (tag := 0x81#u8) (under_bits _) (optAs (fun v => as_bits 0x81#u8 (by simp) v) pk) hr)
    hr) hr) hr) hb) hb)
  unfold readOakT
  constructor
  · intro h
    rcases h1 : readTlv 48#u8 b with _ | ⟨body, t'⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : readEnum [0, 1] body with _ | ⟨v, r1⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    rcases h3 : readAlgId r1 with _ | ⟨⟨a, q⟩, r2⟩ <;> rw [h3] at h <;> simp only at h
    · simp at h
    rcases h4 : readTlv 4#u8 r2 with _ | ⟨k, r3⟩ <;> rw [h4] at h <;> simp only at h
    · simp at h
    rcases h5 : readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with _ | ⟨o, r4⟩ <;> rw [h5] at h <;> simp only at h
    · simp at h
    rcases h6 : readCtx 0x81#u8 (readBits 0x81#u8) r4 with _ | ⟨o', _ | ⟨y, ys⟩⟩ <;> rw [h6] at h <;>
      simp at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨body, rfl, r1, h2, r2, h3, r3, h4, r4, h5, h6⟩
  · rintro ⟨body, h1, r1, h2, r2, h3, r3, h4, r4, h5, h6⟩
    simp [h1, h2, h3, h4, h5, h6]

theorem as_ec {curve : Option high.asn1.ObjectId} {arcs : Option (List Nat)}
    (hc : OptAs (readExplicit 0xa0#u8 readOid)
      (parseILC (tagId 0xa0#u8) (parseILC oidId parseOid)) curve arcs) (key : List U8)
    (pk : Option (List U8)) :
    As readEcPkT ⟨key, curve, pk⟩ ecPrivateKey ((1 : Int), key, arcs, pk.map (BitString.mk 0)) := by
  intro b t hb
  have hseq : Within (parseSequence [
      plainILC (tagId 2#u8) (parseVersion [1]),
      plainILC (tagId 4#u8) parseOctetString,
      optionILC (tagId 0xa0#u8) (parseILC oidId parseOid),
      optionILC (tagId 0xa1#u8) (parseILC (tagId 3#u8) parseBitString)]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl | rfl | rfl) id <;>
        first | exact within_plain _ _ _ | exact within_option _ _ _) none
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_version (vals := [1]) (n := 1) (by simp) (by simp) (by simp)) (fun r hr =>
    plain_iff (as_octets 4#u8 (by simp) key) (fun r hr =>
    option_iff (tag := 0xa0#u8) (by simp) (under_explicit _ _) hc (fun r hr =>
    option_last_iff (tag := 0xa1#u8) (under_explicit _ _) (optAs (fun v =>
      as_explicit 0xa1#u8 (by simp) (as_bits 3#u8 (by simp) v) (within_ILC _ _)) pk) hr)
    hr) hr) hb) hb)
  unfold readEcPkT
  constructor
  · intro h
    rcases h1 : readTlv 48#u8 b with _ | ⟨body, t'⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : readEnum [1] body with _ | ⟨v, r1⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    have hv := (readEnum_sound h2).2
    simp only [List.mem_singleton] at hv
    subst hv
    rcases h4 : readTlv 4#u8 r1 with _ | ⟨k, r3⟩ <;> rw [h4] at h <;> simp only at h
    · simp at h
    rcases h5 : readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r3 with _ | ⟨o, r4⟩ <;> rw [h5] at h <;>
      simp only at h
    · simp at h
    rcases h6 : readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r4 with _ | ⟨o', _ | ⟨y, ys⟩⟩ <;>
      rw [h6] at h <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨body, rfl, r1, h2, r3, h4, r4, h5, h6⟩
  · rintro ⟨body, h1, r1, h2, r3, h4, r4, h5, h6⟩
    simp [h1, h2, h4, h5, h6]

/-- A key's integers, by the contents each INTEGER has. -/
def rsaInts (n e d p q dp dq qi : Nat) : RsaPrivV :=
  ⟨derUInt n, derUInt e, derUInt d, derUInt p, derUInt q, derUInt dp, derUInt dq, derUInt qi⟩

theorem as_rsa (n e d p q dp dq qi : Nat) :
    As readRsaPrivT (0, rsaInts n e d p q dp dq qi) rsaPrivateKey
      ((0 : Int), (n : Int), (e : Int), (d : Int), (p : Int), (q : Int), (dp : Int), (dq : Int), (qi : Int)) := by
  intro b t hb
  have hseq : Within (parseSequence [plainILC integerId (parseVersion [0]),
      plainILC integerId parseInteger, plainILC integerId parseInteger,
      plainILC integerId parseInteger, plainILC integerId parseInteger,
      plainILC integerId parseInteger, plainILC integerId parseInteger,
      plainILC integerId parseInteger, plainILC integerId parseInteger]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) id <;> exact within_plain _ _ _) none
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_version (vals := [0, 1]) (n := 0) (by simp) (by simp) (by simp)) (fun r hr =>
    plain_iff (as_int n) (fun r hr => plain_iff (as_int e) (fun r hr =>
    plain_iff (as_int d) (fun r hr => plain_iff (as_int p) (fun r hr =>
    plain_iff (as_int q) (fun r hr => plain_iff (as_int dp) (fun r hr =>
    plain_iff (as_int dq) (fun r hr => last_iff (as_int qi) hr)
    hr) hr) hr) hr) hr) hr) hr) hb) hb)
  unfold readRsaPrivT rsaInts
  constructor
  · intro h
    rcases h0 : readTlv 48#u8 b with _ | ⟨body, t'⟩ <;> rw [h0] at h <;> simp only at h
    · simp at h
    rcases hv : readEnum [0, 1] body with _ | ⟨v, r0⟩ <;> rw [hv] at h <;> simp only at h
    · simp at h
    rcases h1 : readInt r0 with _ | ⟨c1, r1⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : readInt r1 with _ | ⟨c2, r2⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    rcases h3 : readInt r2 with _ | ⟨c3, r3⟩ <;> rw [h3] at h <;> simp only at h
    · simp at h
    rcases h4 : readInt r3 with _ | ⟨c4, r4⟩ <;> rw [h4] at h <;> simp only at h
    · simp at h
    rcases h5 : readInt r4 with _ | ⟨c5, r5⟩ <;> rw [h5] at h <;> simp only at h
    · simp at h
    rcases h6 : readInt r5 with _ | ⟨c6, r6⟩ <;> rw [h6] at h <;> simp only at h
    · simp at h
    rcases h7 : readInt r6 with _ | ⟨c7, r7⟩ <;> rw [h7] at h <;> simp only at h
    · simp at h
    rcases h8 : readInt r7 with _ | ⟨c8, _ | ⟨y, ys⟩⟩ <;> rw [h8] at h <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨body, rfl, r0, hv, r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, r6, h6, r7, h7, h8⟩
  · rintro ⟨body, h0, r0, hv, r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, r6, h6, r7, h7, h8⟩
    simp [h0, hv, h1, h2, h3, h4, h5, h6, h7, h8]

theorem as_both (ξ sk : List U8) :
    As readBoth (.both ξ sk) (parseILC sequenceId (parseSequence
      [plainILC octetStringId parseOctetString, plainILC octetStringId parseOctetString])) (ξ, sk) := by
  intro b t hb
  have hseq : Within (parseSequence
      [plainILC octetStringId parseOctetString, plainILC octetStringId parseOctetString]) :=
    within_seq _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl) id <;> exact within_plain _ _ _) none
  refine Iff.trans ?_ (tlv_iff 48#u8 (by simp) hseq (fun body hb =>
    plain_iff (as_octets 4#u8 (by simp) ξ) (fun r hr => last_iff (as_octets 4#u8 (by simp) sk) hr) hb) hb)
  unfold readBoth
  constructor
  · intro h
    rcases h1 : readTlv 48#u8 b with _ | ⟨body, t'⟩ <;> rw [h1] at h <;> simp only at h
    · simp at h
    rcases h2 : readTlv 4#u8 body with _ | ⟨a, r⟩ <;> rw [h2] at h <;> simp only at h
    · simp at h
    rcases h3 : readTlv 4#u8 r with _ | ⟨k', _ | ⟨y, ys⟩⟩ <;> rw [h3] at h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨body, rfl, r, h2, h3⟩
  · rintro ⟨body, h1, r, h2, h3⟩
    simp [h1, h2, h3]

theorem within_mlDsa : Within mlDsaPrivateKey := by
  refine within_ident.andThen fun id => ?_
  simp only [parseChoicePayloadStrong]
  split_ifs
  · exact (within_vlgen _ _).synth _
  · exact (within_vlgen _ _).synth _
  · exact (within_vlgen _ _).synth _
  · exact within_fail

theorem as_mlDsa (v : MlDsaV) : As readMlDsa v mlDsaPrivateKey v := by
  intro b t hb
  have n1 : tagId 4#u8 ≠ tagId 128#u8 := fun h => by simpa using tagId_inj h
  have n2 : tagId 48#u8 ≠ tagId 128#u8 := fun h => by simpa using tagId_inj h
  have n3 : tagId 48#u8 ≠ tagId 4#u8 := fun h => by simpa using tagId_inj h
  have both : ∀ w r, readBoth b = some (w, r) → ∃ ξ sk, w = .both ξ sk := by
    intro w r h
    unfold readBoth at h
    repeat' split at h
    all_goals simp at h
    exact ⟨_, _, h.1.symm⟩
  rw [mlDsaPrivateKey, parseChoice, run_andThen,
    show (⟨.contextSpecific, .primitive, 0⟩ : Id) = tagId 128#u8 from rfl,
    show octetStringId = tagId 4#u8 from rfl, show sequenceId = tagId 48#u8 from rfl]
  rcases b with _ | ⟨x, b⟩
  · simp [run_ident_nil, readMlDsa]
  simp only [readMlDsa, parseChoicePayloadStrong]
  by_cases h1 : x = 128#u8
  · subst h1
    have hi := run_ident_low 128#u8 b (by simp)
    have h := fun c => as_octets 128#u8 (by simp) c (128#u8 :: b) t hb
    simp only [run_ILC_ident _ hi, ite_true] at h
    simp only [hi, ite_true, run_synth]
    rcases h3 : readTlv 128#u8 (128#u8 :: b) with _ | ⟨c, r⟩ <;>
      rcases h4 : run (parseLC parseOctetString) b with _ | ⟨c', r'⟩ <;> rw [h3, h4] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff, iff_false, not_and] at h ⊢
    · intro _ e; exact h c' rfl e
    · intro _ e; exact h c rfl e
    · rcases v with ξ | sk | ⟨ξ, sk⟩ <;> simp [h]
  by_cases h2 : x = 4#u8
  · subst h2
    have hi := run_ident_low 4#u8 b (by simp)
    have h := fun c => as_octets 4#u8 (by simp) c (4#u8 :: b) t hb
    simp only [run_ILC_ident _ hi, ite_true] at h
    simp only [hi, h1, n1, ite_true, ite_false, run_synth]
    rcases h3 : readTlv 4#u8 (4#u8 :: b) with _ | ⟨c, r⟩ <;>
      rcases h4 : run (parseLC parseOctetString) b with _ | ⟨c', r'⟩ <;> rw [h3, h4] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff, iff_false, not_and] at h ⊢
    · intro _ e; exact h c' rfl e
    · intro _ e; exact h c rfl e
    · rcases v with ξ | sk | ⟨ξ, sk⟩ <;> simp [h]
  by_cases h3 : x = 48#u8
  · subst h3
    have hi := run_ident_low 48#u8 b (by simp)
    have h := fun ξ sk => as_both ξ sk (48#u8 :: b) t hb
    simp only [show sequenceId = tagId 48#u8 from rfl, run_ILC_ident _ hi, ite_true] at h
    replace h : ∀ ξ sk, readBoth (48#u8 :: b) = some (.both ξ sk, t) ↔ run (parseLC (parseSequence
      [plainILC (tagId 4#u8) parseOctetString, plainILC (tagId 4#u8) parseOctetString])) b =
        some ((ξ, sk), t) := h
    simp only [hi, h1, h2, n2, n3, ite_true, ite_false, run_synth]
    generalize hs : run (parseLC (parseSequence
      [plainILC (tagId 4#u8) parseOctetString, plainILC (tagId 4#u8) parseOctetString])) b = z at h ⊢
    constructor
    · intro hr
      obtain ⟨ξ, sk, rfl⟩ := both _ _ hr
      rw [(h ξ sk).mp hr]
    · intro hr
      rcases z with _ | ⟨⟨ξ, sk⟩, r⟩
      · simp at hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact (h ξ sk).mpr rfl
  · simp only [h1, h2, h3, ite_false, reduceCtorEq, false_iff]
    rcases hi : run parseIdentifierU32 (x :: b) with _ | ⟨id, r⟩
    · simp
    · have e1 : id ≠ tagId 128#u8 := by
        rintro rfl; exact h1 ((run_ident_iff 128#u8 (by simp) x b r).mp hi).1
      have e2 : id ≠ tagId 4#u8 := by
        rintro rfl; exact h2 ((run_ident_iff 4#u8 (by simp) x b r).mp hi).1
      have e3 : id ≠ tagId 48#u8 := by
        rintro rfl; exact h3 ((run_ident_iff 48#u8 (by simp) x b r).mp hi).1
      simp [e1, e2, e3]

/-! ## What rind decodes

Each reader returns a value exactly when EverParse reads the whole document as
it. What a statement narrows, as aws-lc does, it says: a BIT STRING has no
unused bits, a version 0 PKCS#8 document has no public key, and an RSA key's
integers are not negative. -/

theorem decodeSpki_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) {l : List U8}
    (hl : l.length ≤ maxDer) (k : List U8) :
    readSpki l = some ((mkOid c, p), k) ↔
      subjectPublicKeyInfo supported l = some (((arcs, w), ⟨0, k⟩), l.length) :=
  whole_iff (as_spki hc h16 hw hp k) (within_ILC _ _) hl

/-- `l` is a `OneAsymmetricKey` of the algorithm `arcs` with parameters `w`,
the private key `key`, and the public key `pk`, if it has one. -/
def OakHolds (supported : List (List Nat × Parser β)) (arcs : List Nat)
    (w : β ⊕ Option (Id × List U8)) (l key : List U8) (pk : Option (List U8)) : Prop :=
  ∃ (n : Nat) (ats : Option (List U8)), n < 2 ∧ (n = 0 → pk = none) ∧
    oneAsymmetricKey supported l =
      some (((n : Int), (arcs, w), key, ats, pk.map (BitString.mk 0)), l.length)

theorem decodePkcs8_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) {l : List U8}
    (hl : l.length ≤ maxDer) {algs : List high.asn1.ObjectId} (ha : mkOid c ∈ algs) (key : List U8)
    (pk : Option (List U8)) :
    (∃ k, decodePkcs8 algs p l = some k ∧ k.alg = mkOid c ∧ k.key = key ∧ k.pub = pk) ↔
      OakHolds supported arcs w l key pk := by
  have h := fun n hn ats => whole_iff (as_oak hc h16 hw hp (n := n) hn key ats pk) (within_ILC _ _) hl
  unfold decodePkcs8
  constructor
  · rintro ⟨k, hk, hka, rfl, rfl⟩
    rcases hr : readOak l with _ | k' <;> rw [hr] at hk <;> simp only at hk
    · simp at hk
    split_ifs at hk with hi
    simp only [Option.some.injEq] at hk
    subst hk
    obtain ⟨hv, -, rfl⟩ := hi
    have hn := readOak_version hr
    refine ⟨k'.version, k'.attrs, hn, hv, (h _ hn _).mp ?_⟩
    rw [← hka]
    exact hr
  · rintro ⟨n, ats, hn, hv, ho⟩
    have hr : readOak l = _ := (h n hn ats).mpr ho
    exact ⟨_, by rw [hr]; exact ite_eq_left ⟨hv, ha, rfl⟩, rfl, rfl, rfl⟩

theorem decodePkcs8_length {algs : List high.asn1.ObjectId} {p : Option AnyV} {l : List U8} {k : OakV}
    (h : decodePkcs8 algs p l = some k) : k.key.length ≤ l.length := by
  unfold decodePkcs8 at h
  rcases hr : readOak l with _ | k' <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  rw [(readOak_der hr).1]
  simp [encOak, derTlv]
  omega

/-- A PKCS#8 key of one algorithm, then its private key. -/
theorem decodePkcs8_inner {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2) {p : Option AnyV}
    {w : β ⊕ Option (Id × List U8)} (hp : ParamsAs supported arcs p w) {l : List U8}
    (hl : l.length ≤ maxDer) {P Q : List U8 → Prop} (hPQ : ∀ k, k.length ≤ maxDer → (P k ↔ Q k))
    (pk : Option (List U8)) :
    (∃ k, decodePkcs8 [mkOid c] p l = some k ∧ k.pub = pk ∧ P k.key) ↔
      ∃ key, OakHolds supported arcs w l key pk ∧ Q key := by
  have h := fun key => decodePkcs8_everparse hc h16 hw hp hl (List.mem_singleton_self _) key pk
  constructor
  · rintro ⟨k, hk, hpk, hP⟩
    have ha : k.alg = mkOid c := by
      unfold decodePkcs8 at hk
      rcases hr : readOak l with _ | k' <;> rw [hr] at hk <;> simp only at hk
      · simp at hk
      split_ifs at hk with hi
      simp only [Option.some.injEq] at hk
      subst hk
      simpa using hi.2.1
    exact ⟨k.key, (h _).mp ⟨k, hk, ha, rfl, hpk⟩, (hPQ _ ((decodePkcs8_length hk).trans hl)).mp hP⟩
  · rintro ⟨key, ho, hQ⟩
    obtain ⟨k, hk, -, rfl, hpk⟩ := (h key).mpr ho
    exact ⟨k, hk, hpk, (hPQ _ ((decodePkcs8_length hk).trans hl)).mpr hQ⟩

/-- `pkcs8::decode_curve`: RFC 8410's private key is an OCTET STRING of its own. -/
theorem decodeCurve_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) {l : List U8} (hl : l.length ≤ maxDer) (sk : List U8)
    (pk : Option (List U8)) :
    decodeCurve (mkOid c) l = some (sk, pk) ↔ ∃ key, OakHolds supported arcs (.inr none) l key pk ∧
      parseILC octetStringId parseOctetString key = some (sk, key.length) := by
  rw [← decodePkcs8_inner hc h16 hw (params_none supported hs) hl
    (fun k hk => whole_iff (as_octets 4#u8 (by simp) sk) (within_ILC _ _) hk) pk]
  unfold decodeCurve
  rcases decodePkcs8 [mkOid c] none l with _ | k
  · simp
  · rcases whole (readTlv 4#u8) k.key <;> simp [and_comm]

/-- `ml_dsa::decode_pkcs8`. -/
theorem decodeMlDsa_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) {l : List U8} (hl : l.length ≤ maxDer) (v : MlDsaV)
    (pk : Option (List U8)) :
    decodeMlDsa (mkOid c) l = some (v, pk) ↔ ∃ key, OakHolds supported arcs (.inr none) l key pk ∧
      mlDsaPrivateKey key = some (v, key.length) := by
  rw [← decodePkcs8_inner hc h16 hw (params_none supported hs) hl
    (fun k hk => whole_iff (as_mlDsa v) within_mlDsa hk) pk]
  unfold decodeMlDsa
  rcases decodePkcs8 [mkOid c] none l with _ | k
  · simp
  · rcases whole readMlDsa k.key <;> simp [and_comm]

/-- `l` is an `ECPrivateKey` naming the curve `arcs` or none, of the private key
`sk` and the public key `pk`, if it has one. -/
def EcHolds (arcs : List Nat) (l sk : List U8) (pk : Option (List U8)) : Prop :=
  ∃ named, (named = none ∨ named = some arcs) ∧
    ecPrivateKey l = some (((1 : Int), sk, named, pk.map (BitString.mk 0)), l.length)

/-- `sec1::decode`. -/
theorem decodeSec1_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {l : List U8} (hl : l.length ≤ maxDer) (sk : List U8) (pk : Option (List U8)) :
    decodeSec1 (mkOid c) l = some (sk, pk) ↔ EcHolds arcs l sk pk := by
  have h0 := whole_iff (as_ec (curve := none) (arcs := none) trivial sk pk) (within_ILC _ _) hl
  have h1 := whole_iff (as_ec (curve := some (mkOid c)) (arcs := some arcs)
    (as_explicit 0xa0#u8 (by simp) (as_oid hc h16) (within_ILC _ _)) sk pk) (within_ILC _ _) hl
  constructor
  · intro h
    unfold decodeSec1 at h
    rcases hr : readEcPk l with _ | ⟨k, cu, pb⟩ <;> rw [hr] at h <;> simp only at h
    · simp at h
    split_ifs at h with hcu
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hcu with rfl | rfl
    · exact ⟨none, .inl rfl, h0.mp hr⟩
    · exact ⟨some arcs, .inr rfl, h1.mp hr⟩
  · rintro ⟨named, rfl | rfl, h⟩
    · have hr : readEcPk l = _ := h0.mpr h
      simp [decodeSec1, hr]
    · have hr : readEcPk l = _ := h1.mpr h
      simp [decodeSec1, hr]

theorem run_oid {x : U8} {d : List U8} {vs : List Nat}
    (h : run (parseList parseIdentifierU32Alt) d = some (vs, [])) :
    run parseOid (x :: d) = some ((decodeOidHead x).1 :: (decodeOidHead x).2 :: vs, []) := by
  rw [parseOid, run_synth, run_nondep]
  simp [h]

/-- An OID this file's theorems are for: rind's encoding, and its arcs. -/
macro "oid_arcs" : tactic => `(tactic| (
  refine ⟨_, rfl, by simp, oidArcs_of (run_oid ?_)⟩
  simp [run_list_cons, run_list_nil, parseIdentifierU32Alt, everparse.andThen, parseU8,
    parseIdentifierHeadAlt, parseIdentifierHead', parseIdentifierLoop, parseRet, updateState]))

theorem ed25519Oid_arcs : ∃ c, ed25519Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 101, 112] := by
  oid_arcs

theorem x25519Oid_arcs : ∃ c, x25519Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 101, 110] := by
  oid_arcs

theorem mlDsa44Oid_arcs :
    ∃ c, mlDsa44Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [2, 16, 840, 1, 101, 3, 4, 3, 17] := by
  oid_arcs

theorem mlDsa65Oid_arcs :
    ∃ c, mlDsa65Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [2, 16, 840, 1, 101, 3, 4, 3, 18] := by
  oid_arcs

theorem mlDsa87Oid_arcs :
    ∃ c, mlDsa87Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [2, 16, 840, 1, 101, 3, 4, 3, 19] := by
  oid_arcs

theorem prime256v1Oid_arcs :
    ∃ c, prime256v1Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 2, 840, 10045, 3, 1, 7] := by
  oid_arcs

theorem secp384r1Oid_arcs : ∃ c, secp384r1Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 132, 0, 34] := by
  oid_arcs

theorem secp521r1Oid_arcs : ∃ c, secp521r1Oid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 3, 132, 0, 35] := by
  oid_arcs

theorem ecPublicKeyOid_arcs :
    ∃ c, ecPublicKeyOid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 2, 840, 10045, 2, 1] := by
  oid_arcs

theorem rsaEncryptionOid_arcs :
    ∃ c, rsaEncryptionOid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 2, 840, 113549, 1, 1, 1] := by
  oid_arcs

theorem rsaesOaepOid_arcs :
    ∃ c, rsaesOaepOid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [1, 2, 840, 113549, 1, 1, 7] := by
  oid_arcs

theorem eaRsaOid_arcs : ∃ c, eaRsaOid = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c [2, 5, 8, 1, 1] := by
  oid_arcs

theorem within_ecAlgorithms : ∀ x ∈ ecAlgorithms, Within x.2 := by
  simp only [ecAlgorithms, List.mem_singleton]
  rintro x rfl
  exact within_seq _ (by
    simp only [List.mem_singleton]
    rintro i rfl id; exact within_plain _ _ _) none

/-- `sec1::decode_pkcs8`: no public key outside the `ECPrivateKey`. -/
theorem decodeSec1Pkcs8_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs)
    (h16 : c.length ≤ 16) {l : List U8} (hl : l.length ≤ maxDer) (sk : List U8) (pk : Option (List U8)) :
    decodeSec1Pkcs8 (mkOid c) l = some (sk, pk) ↔
      ∃ key, OakHolds ecAlgorithms [1, 2, 840, 10045, 2, 1] (.inl arcs) l key none ∧
        EcHolds arcs key sk pk := by
  obtain ⟨a, ha, ha16, haa⟩ := ecPublicKeyOid_arcs
  refine Iff.trans ?_ (decodePkcs8_inner haa ha16 within_ecAlgorithms (params_curve _ hc h16) hl
    (fun k hk => decodeSec1_everparse hc h16 hk sk pk) none)
  rw [← ha]
  unfold decodeSec1Pkcs8
  rcases decodePkcs8 [ecPublicKeyOid] (some (.oid (mkOid c))) l with _ | k
  · simp
  · by_cases hk : k.pub = none <;> simp [hk]

/-! ### RSA -/

/-- `rsaEncryption`, `id-RSAES-OAEP` and `id-ea-rsa`. -/
def rsaOids : List (List Nat) := [[1, 2, 840, 113549, 1, 1, 1], [1, 2, 840, 113549, 1, 1, 7], [2, 5, 8, 1, 1]]

/-- An RSA algorithm's NULL parameters, which EverParse types for
`rsaEncryption` only. -/
def rsaNull (arcs : List Nat) : Option Unit ⊕ Option (Id × List U8) :=
  if arcs = [1, 2, 840, 113549, 1, 1, 1] then .inl (some ()) else .inr (some (nullId, []))

/-- An RSA algorithm's absent parameters. -/
def rsaAbsent (arcs : List Nat) : Option Unit ⊕ Option (Id × List U8) :=
  if arcs = [1, 2, 840, 113549, 1, 1, 1] then .inl none else .inr none

theorem within_rsaAlgorithms : ∀ x ∈ rsaAlgorithms, Within x.2 := by
  simp only [rsaAlgorithms, List.mem_singleton]
  rintro x rfl
  exact within_seq _ (by
    simp only [optionNullParameters, List.mem_singleton]
    rintro i rfl id; exact within_option _ _ _) none

theorem rsa_params (arcs : List Nat) :
    ParamsAs rsaAlgorithms arcs (some .null) (rsaNull arcs) ∧
      ParamsAs rsaAlgorithms arcs none (rsaAbsent arcs) := by
  unfold rsaNull rsaAbsent
  split_ifs with h
  · subst h
    exact ⟨params_option_null _ (some ()), params_option_null _ none⟩
  · have hs : arcs ∉ rsaAlgorithms.map Prod.fst := by simpa [rsaAlgorithms] using h
    exact ⟨params_null _ hs, params_none _ hs⟩

/-- The three OIDs rind takes for RSA are those three arcs'. -/
theorem rsa_oid : (∀ a ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid], ∃ arcs ∈ rsaOids, ∃ c,
      a = mkOid c ∧ c.length ≤ 16 ∧ OidArcs c arcs) ∧
    ∀ arcs ∈ rsaOids, ∃ c, mkOid c ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] ∧ c.length ≤ 16 ∧
      OidArcs c arcs := by
  obtain ⟨c1, h1, r1⟩ := rsaEncryptionOid_arcs
  obtain ⟨c2, h2, r2⟩ := rsaesOaepOid_arcs
  obtain ⟨c3, h3, r3⟩ := eaRsaOid_arcs
  constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    · exact ⟨_, by simp [rsaOids], c1, h1, r1⟩
    · exact ⟨[1, 2, 840, 113549, 1, 1, 7], by simp [rsaOids], c2, h2, r2⟩
    · exact ⟨[2, 5, 8, 1, 1], by simp [rsaOids], c3, h3, r3⟩
  · simp only [rsaOids, List.mem_cons, List.not_mem_nil, or_false]
    rintro arcs (rfl | rfl | rfl)
    · exact ⟨c1, .inl h1.symm, r1⟩
    · exact ⟨c2, .inr (.inl h2.symm), r2⟩
    · exact ⟨c3, .inr (.inr h3.symm), r3⟩

/-- `rsa::pkcs1_components`. -/
theorem pkcs1Components_everparse {l : List U8} (hl : l.length ≤ maxDer) (n e : Nat) :
    pkcs1Components l = some (derUInt n, derUInt e) ↔
      integerPair l = some (((n : Int), (e : Int)), l.length) := by
  rw [← readSig_everparse hl]
  unfold pkcs1Components
  rcases readSig l with _ | ⟨a, b⟩
  · simp
  · by_cases h : a = derUInt n ∧ b = derUInt e
    · simp [h, isNeg_derUInt]
    · simp only [Option.some.injEq, Prod.mk.injEq, h, iff_false]
      split_ifs <;> simp [h]

/-- The integers it returns are DER's contents for their values. -/
theorem pkcs1Components_eq {l n e : List U8} (h : pkcs1Components l = some (n, e)) :
    n = derUInt (beNat n) ∧ e = derUInt (beNat e) := by
  unfold pkcs1Components readSig at h
  rcases h1 : readTlv 48#u8 l with _ | ⟨body, _ | ⟨y, ys⟩⟩ <;> rw [h1] at h <;> simp only at h
  all_goals try simp at h
  rcases h2 : readInt body with _ | ⟨a, t⟩ <;> rw [h2] at h <;> simp only at h
  · simp at h
  rcases h3 : readInt t with _ | ⟨b, _ | ⟨z, zs⟩⟩ <;> rw [h3] at h <;> simp at h
  obtain ⟨ha, hb, rfl, rfl⟩ := h
  exact ⟨derUInt_of_minimal (readInt_minimal h2) ha, derUInt_of_minimal (readInt_minimal h3) hb⟩

/-- `rsa::spki_components`: of any of the three OIDs, with NULL or absent
parameters. -/
theorem spkiComponents_everparse {l : List U8} (hl : l.length ≤ maxDer) (n e : Nat) :
    spkiComponents l = some (derUInt n, derUInt e) ↔ ∃ arcs ∈ rsaOids, ∃ w k,
      (w = rsaNull arcs ∨ w = rsaAbsent arcs) ∧
      subjectPublicKeyInfo rsaAlgorithms l = some (((arcs, w), ⟨0, k⟩), l.length) ∧
      integerPair k = some (((n : Int), (e : Int)), k.length) := by
  have hkl : ∀ {a k}, readSpki l = some (a, k) → k.length ≤ maxDer := by
    intro a k h
    refine Nat.le_trans ?_ hl
    rw [(readSpki_der h).1]
    simp [encSpki, encBits, derTlv]
    omega
  constructor
  · intro h
    unfold spkiComponents at h
    rcases hr : readSpki l with _ | ⟨⟨a, p⟩, k⟩ <;> rw [hr] at h <;> simp only at h
    · simp at h
    split_ifs at h with hi
    obtain ⟨arcs, hm, c, rfl, h16, hc⟩ := rsa_oid.1 a hi.1
    have hk := (pkcs1Components_everparse (hkl hr) n e).mp h
    rcases hi.2 with rfl | rfl
    · exact ⟨arcs, hm, _, k, .inr rfl, (decodeSpki_everparse hc h16 within_rsaAlgorithms
        (rsa_params arcs).2 hl k).mp hr, hk⟩
    · exact ⟨arcs, hm, _, k, .inl rfl, (decodeSpki_everparse hc h16 within_rsaAlgorithms
        (rsa_params arcs).1 hl k).mp hr, hk⟩
  · rintro ⟨arcs, hm, w, k, hw, h, hk⟩
    obtain ⟨c, ha, h16, hc⟩ := rsa_oid.2 arcs hm
    rcases hw with rfl | rfl
    · have hr := (decodeSpki_everparse hc h16 within_rsaAlgorithms (rsa_params arcs).1 hl k).mpr h
      have hk := (pkcs1Components_everparse (hkl hr) n e).mpr hk
      simp only [spkiComponents, hr, ha, or_true, and_self, ite_true, hk]
    · have hr := (decodeSpki_everparse hc h16 within_rsaAlgorithms (rsa_params arcs).2 hl k).mpr h
      have hk := (pkcs1Components_everparse (hkl hr) n e).mpr hk
      simp only [spkiComponents, hr, ha, true_or, and_self, ite_true, hk]

theorem spkiComponents_eq {l n e : List U8} (h : spkiComponents l = some (n, e)) :
    n = derUInt (beNat n) ∧ e = derUInt (beNat e) := by
  unfold spkiComponents at h
  rcases hr : readSpki l with _ | ⟨⟨a, p⟩, k⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h
  exact pkcs1Components_eq h

/-- `rsa::private_components`. -/
theorem privateComponents_everparse {l : List U8} (hl : l.length ≤ maxDer) (n e d p q dp dq qi : Nat) :
    privateComponents l = some (rsaInts n e d p q dp dq qi) ↔ rsaPrivateKey l =
      some (((0 : Int), (n : Int), (e : Int), (d : Int), (p : Int), (q : Int), (dp : Int), (dq : Int),
        (qi : Int)), l.length) := by
  rw [← whole_iff (as_rsa n e d p q dp dq qi) (within_ILC _ _) hl]
  change _ ↔ readRsaPriv l = _
  unfold privateComponents
  rcases readRsaPriv l with _ | ⟨v, k⟩
  · simp
  · by_cases h : k = rsaInts n e d p q dp dq qi
    · subst h
      by_cases hv : v = 0 <;> simp [hv, rsaInts, isNeg_derUInt]
    · simp only [Option.some.injEq, Prod.mk.injEq, h, and_false, iff_false]
      split_ifs <;> simp [h]

theorem privateComponents_eq {l : List U8} {k : RsaPrivV} (h : privateComponents l = some k) :
    k = rsaInts (beNat k.n) (beNat k.e) (beNat k.d) (beNat k.p) (beNat k.q) (beNat k.dp) (beNat k.dq)
      (beNat k.qi) := by
  unfold privateComponents readRsaPriv whole readRsaPrivT at h
  rcases h0 : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [h0] at h <;> simp only at h
  · simp at h
  rcases hv : readEnum [0, 1] body with _ | ⟨v, r0⟩ <;> rw [hv] at h <;> simp only at h
  · simp at h
  rcases h1 : readInt r0 with _ | ⟨c1, r1⟩ <;> rw [h1] at h <;> simp only at h
  · simp at h
  rcases h2 : readInt r1 with _ | ⟨c2, r2⟩ <;> rw [h2] at h <;> simp only at h
  · simp at h
  rcases h3 : readInt r2 with _ | ⟨c3, r3⟩ <;> rw [h3] at h <;> simp only at h
  · simp at h
  rcases h4 : readInt r3 with _ | ⟨c4, r4⟩ <;> rw [h4] at h <;> simp only at h
  · simp at h
  rcases h5 : readInt r4 with _ | ⟨c5, r5⟩ <;> rw [h5] at h <;> simp only at h
  · simp at h
  rcases h6 : readInt r5 with _ | ⟨c6, r6⟩ <;> rw [h6] at h <;> simp only at h
  · simp at h
  rcases h7 : readInt r6 with _ | ⟨c7, r7⟩ <;> rw [h7] at h <;> simp only at h
  · simp at h
  rcases h8 : readInt r7 with _ | ⟨c8, _ | ⟨y, ys⟩⟩ <;> rw [h8] at h <;> simp only at h
  · simp at h
  · rcases t' with _ | ⟨z, zs⟩ <;> simp only at h
    · split_ifs at h with hn
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨-, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn
      simp only [rsaInts, RsaPrivV.mk.injEq]
      exact ⟨derUInt_of_minimal (readInt_minimal h1) n1, derUInt_of_minimal (readInt_minimal h2) n2,
        derUInt_of_minimal (readInt_minimal h3) n3, derUInt_of_minimal (readInt_minimal h4) n4,
        derUInt_of_minimal (readInt_minimal h5) n5, derUInt_of_minimal (readInt_minimal h6) n6,
        derUInt_of_minimal (readInt_minimal h7) n7, derUInt_of_minimal (readInt_minimal h8) n8⟩
    · simp at h
  · simp at h

/-- `rsa::pkcs8_private_components`: of any of the three OIDs, with NULL
parameters and no public key. -/
theorem pkcs8PrivateComponents_everparse {l : List U8} (hl : l.length ≤ maxDer)
    (n e d p q dp dq qi : Nat) :
    pkcs8PrivateComponents l = some (rsaInts n e d p q dp dq qi) ↔ ∃ arcs ∈ rsaOids, ∃ key,
      OakHolds rsaAlgorithms arcs (rsaNull arcs) l key none ∧ rsaPrivateKey key =
        some (((0 : Int), (n : Int), (e : Int), (d : Int), (p : Int), (q : Int), (dp : Int), (dq : Int),
          (qi : Int)), key.length) := by
  unfold pkcs8PrivateComponents
  constructor
  · intro h
    rcases hk : decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with _ | k <;>
      rw [hk] at h <;> simp only at h
    · simp at h
    split_ifs at h with hpub
    have ha : k.alg ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] := by
      unfold decodePkcs8 at hk
      rcases hr : readOak l with _ | k' <;> rw [hr] at hk <;> simp only at hk
      · simp at hk
      split_ifs at hk with hi
      simp only [Option.some.injEq] at hk
      subst hk
      exact hi.2.1
    obtain ⟨arcs, hm, c, hac, h16, hc⟩ := rsa_oid.1 _ ha
    exact ⟨arcs, hm, k.key, (decodePkcs8_everparse hc h16 within_rsaAlgorithms (rsa_params arcs).1 hl
      (hac ▸ ha) k.key none).mp ⟨k, hk, hac, rfl, hpub⟩,
      (privateComponents_everparse ((decodePkcs8_length hk).trans hl) ..).mp h⟩
  · rintro ⟨arcs, hm, key, ho, h⟩
    obtain ⟨c, ha, h16, hc⟩ := rsa_oid.2 arcs hm
    obtain ⟨k, hk, -, rfl, hpub⟩ := (decodePkcs8_everparse hc h16 within_rsaAlgorithms (rsa_params arcs).1
      hl ha key none).mpr ho
    simp only [hk, hpub, ite_true]
    exact (privateComponents_everparse ((decodePkcs8_length hk).trans hl) ..).mpr h

theorem pkcs8PrivateComponents_eq {l : List U8} {k : RsaPrivV} (h : pkcs8PrivateComponents l = some k) :
    k = rsaInts (beNat k.n) (beNat k.e) (beNat k.d) (beNat k.p) (beNat k.q) (beNat k.dp) (beNat k.dq)
      (beNat k.qi) := by
  unfold pkcs8PrivateComponents at h
  split at h
  · split_ifs at h
    exact privateComponents_eq h
  · simp at h

/-! ### ECDSA -/

/-- `derSig`, which every ECDSA theorem states DER signatures by, is EverParse's
reading of RFC 3279's schema. -/
theorem derSig_everparse {sig : List U8} (hl : sig.length ≤ maxDer) (r s : Nat) :
    sig = derSig r s ↔ integerPair sig = some (((r : Int), (s : Int)), sig.length) := by
  rw [← pkcs1Components_everparse hl]
  constructor
  · rintro rfl
    have h0 : (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)).length < 65536 := by
      have := hl
      rw [derSig, derTlv_length] at this
      simp only [maxDer] at this
      split_ifs at this <;> omega
    have h1 := h0
    rw [List.length_append, derTlv_length, derTlv_length] at h1
    have e : readInt (derTlv 2#u8 (derUInt s)) = some (derUInt s, []) := by
      have := readTlv_derTlv 2#u8 (derUInt s) [] (by omega)
      rw [List.append_nil] at this
      simp [readInt, this, minimalInt_derUInt]
    have e0 := readTlv_derTlv 48#u8 (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)) [] h0
    rw [List.append_nil] at e0
    have e1 : readInt (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)) =
        some (derUInt r, derTlv 2#u8 (derUInt s)) := by
      simp [readInt, readTlv_derTlv 2#u8 (derUInt r) _ (by omega), minimalInt_derUInt]
    simp [pkcs1Components, readSig, derSig, e0, e1, e, isNeg_derUInt]
  · intro h
    have := pkcs1Components_der h
    rwa [beNat_derUInt, beNat_derUInt] at this

/-! ## The Rust, against EverParse -/

/-- `spki::decode`, given one algorithm and its parameters, returns a key
exactly when EverParse's `subjectPublicKeyInfo` reads it with those. -/
theorem spki_decode_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    {w : β ⊕ Option (Id × List U8)} (der : Slice U8) (ids : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) (hi : ids.val = [mkOid c])
    (hp : ParamsAs supported arcs (parameters.map anyV) w) (hl : der.length ≤ maxDer) :
    high.spki.decode der ids parameters ⦃ r => ∀ k : List U8, (∃ s, r = .Ok s ∧ s.val = k) ↔
      subjectPublicKeyInfo supported der.val = some (((arcs, w), ⟨0, k⟩), der.length) ⦄ := by
  apply WP.spec_mono (spki_decode_spec der ids parameters)
  intro r hr k
  rw [hi] at hr
  refine Iff.trans ?_ (decodeSpki_everparse hc h16 hw hp hl k)
  have e : decodeSpki [mkOid c] (parameters.map anyV) der.val = some k ↔
      readSpki der.val = some ((mkOid c, parameters.map anyV), k) := by
    unfold decodeSpki
    rcases readSpki der.val with _ | ⟨⟨a, p⟩, k'⟩
    · simp
    · by_cases ha : a ∈ [mkOid c] ∧ p = parameters.map anyV
      · simp only [ha, and_self, ite_true]
        obtain ⟨ha, rfl⟩ := ha
        simp [List.mem_singleton.mp ha]
      · simp only [ha, ite_false, reduceCtorEq, false_iff, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨⟨rfl, rfl⟩, -⟩
        exact ha ⟨by simp, rfl⟩
  rw [← e]
  rcases r with s | e <;> simp only at hr <;> rw [hr] <;> simp

/-- `ml_dsa::decode_spki`. -/
theorem ml_dsa_decode_spki_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs)
    (h16 : c.length ≤ 16) {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.signature.ml_dsa.decode_spki der (mkOid c) ⦃ r => ∀ k : List U8, (∃ s, r = .Ok s ∧ s.val = k) ↔
      subjectPublicKeyInfo supported der.val = some (((arcs, .inr none), ⟨0, k⟩), der.length) ⦄ := by
  unfold high.signature.ml_dsa.decode_spki
  step as ⟨s, h⟩
  exact spki_decode_everparse hc h16 hw der s none (by rw [h]; rfl) (params_none supported hs) hl

/-- `pkcs8::decode_curve`. -/
theorem decode_curve_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.pkcs8.decode_curve der (mkOid c) ⦃ r => ∀ (sk : List U8) (pk : Option (List U8)),
      (∃ s p, r = .Ok (s, p) ∧ s.val = sk ∧ p.map (·.val) = pk) ↔
        ∃ key, OakHolds supported arcs (.inr none) der.val key pk ∧
          parseILC octetStringId parseOctetString key = some (sk, key.length) ⦄ := by
  apply WP.spec_mono (decode_curve_spec der (mkOid c))
  intro r hr sk pk
  refine Iff.trans ?_ (decodeCurve_everparse hc h16 hw hs hl sk pk)
  rcases r with ⟨s, p⟩ | e <;> simp only at hr <;> rw [hr] <;> simp

/-- `ml_dsa::decode_pkcs8`. -/
theorem ml_dsa_decode_pkcs8_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs)
    (h16 : c.length ≤ 16) {supported : List (List Nat × Parser β)} (hw : ∀ x ∈ supported, Within x.2)
    (hs : arcs ∉ supported.map Prod.fst) (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.signature.ml_dsa.decode_pkcs8 der (mkOid c) ⦃ r => ∀ (v : MlDsaV) (pk : Option (List U8)),
      (∃ k p, r = .Ok (k, p) ∧ mlDsaV k = v ∧ p.map (·.val) = pk) ↔
        ∃ key, OakHolds supported arcs (.inr none) der.val key pk ∧
          mlDsaPrivateKey key = some (v, key.length) ⦄ := by
  apply WP.spec_mono (ml_dsa_decode_pkcs8_spec der (mkOid c))
  intro r hr v pk
  refine Iff.trans ?_ (decodeMlDsa_everparse hc h16 hw hs hl v pk)
  rcases r with ⟨s, p⟩ | e <;> simp only at hr <;> rw [hr] <;> simp

/-- `sec1::decode`. -/
theorem sec1_decode_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs) (h16 : c.length ≤ 16)
    (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.sec1.decode der (mkOid c) ⦃ r => ∀ (sk : List U8) (pk : Option (List U8)),
      (∃ k, r = .Ok k ∧ k.private_key.val = sk ∧ k.public_key.map (·.val) = pk) ↔
        EcHolds arcs der.val sk pk ⦄ := by
  apply WP.spec_mono (sec1_decode_spec der (mkOid c))
  intro r hr sk pk
  refine Iff.trans ?_ (decodeSec1_everparse hc h16 hl sk pk)
  rcases r with k | e <;> simp only at hr <;> rw [hr] <;> simp

/-- `sec1::decode_pkcs8`. -/
theorem sec1_decode_pkcs8_everparse {c : List U8} {arcs : List Nat} (hc : OidArcs c arcs)
    (h16 : c.length ≤ 16) (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.sec1.decode_pkcs8 der (mkOid c) ⦃ r => ∀ (sk : List U8) (pk : Option (List U8)),
      (∃ k, r = .Ok k ∧ k.private_key.val = sk ∧ k.public_key.map (·.val) = pk) ↔
        ∃ key, OakHolds ecAlgorithms [1, 2, 840, 10045, 2, 1] (.inl arcs) der.val key none ∧
          EcHolds arcs key sk pk ⦄ := by
  apply WP.spec_mono (sec1_decode_pkcs8_spec der (mkOid c))
  intro r hr sk pk
  refine Iff.trans ?_ (decodeSec1Pkcs8_everparse hc h16 hl sk pk)
  rcases r with k | e <;> simp only at hr <;> rw [hr] <;> simp

/-- A pair of minimal contents, by their values. -/
theorem pair_iff {R : Option (List U8 × List U8)}
    (hR : ∀ {a b}, R = some (a, b) → a = derUInt (beNat a) ∧ b = derUInt (beNat b))
    {r : core.result.Result (Slice U8 × Slice U8) error.Error}
    (hr : match r with
      | .Ok p => R = some (p.1.val, p.2.val)
      | .Err _ => R = none) (n e : Nat) :
    (∃ p, r = .Ok p ∧ beNat p.1.val = n ∧ beNat p.2.val = e) ↔ R = some (derUInt n, derUInt e) := by
  rcases r with p | x <;> simp only at hr
  · obtain ⟨h1, h2⟩ := hR hr
    constructor
    · rintro ⟨_, h, rfl, rfl⟩
      cases h
      rw [← h1, ← h2, hr]
    · intro h
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨p, rfl, by rw [h.1, beNat_derUInt], by rw [h.2, beNat_derUInt]⟩
  · simp [hr]

/-- `rsa::pkcs1_components`. -/
theorem pkcs1_components_everparse (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.rsa.pkcs1_components der ⦃ r => ∀ n e : Nat,
      (∃ p, r = .Ok p ∧ beNat p.1.val = n ∧ beNat p.2.val = e) ↔
        integerPair der.val = some (((n : Int), (e : Int)), der.length) ⦄ := by
  apply WP.spec_mono (pkcs1_components_spec der)
  intro r hr n e
  exact (pair_iff pkcs1Components_eq hr n e).trans (pkcs1Components_everparse hl n e)

/-- `rsa::spki_components`. -/
theorem spki_components_everparse (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.rsa.spki_components der ⦃ r => ∀ n e : Nat,
      (∃ p, r = .Ok p ∧ beNat p.1.val = n ∧ beNat p.2.val = e) ↔ ∃ arcs ∈ rsaOids, ∃ w k,
        (w = rsaNull arcs ∨ w = rsaAbsent arcs) ∧
        subjectPublicKeyInfo rsaAlgorithms der.val = some (((arcs, w), ⟨0, k⟩), der.length) ∧
        integerPair k = some (((n : Int), (e : Int)), k.length) ⦄ := by
  apply WP.spec_mono (spki_components_spec der)
  intro r hr n e
  exact (pair_iff spkiComponents_eq hr n e).trans (spkiComponents_everparse hl n e)

/-- An `RSAPrivateKey`'s integers. -/
def rsaNats (k : high.rsa.Components) : List Nat :=
  [beNat k.n.val, beNat k.e.val, beNat k.d.val, beNat k.p.val, beNat k.q.val, beNat k.dp.val,
    beNat k.dq.val, beNat k.qi.val]

theorem private_iff {R : Option RsaPrivV}
    (hR : ∀ {k}, R = some k → k = rsaInts (beNat k.n) (beNat k.e) (beNat k.d) (beNat k.p) (beNat k.q)
      (beNat k.dp) (beNat k.dq) (beNat k.qi))
    {r : core.result.Result high.rsa.Components error.Error}
    (hr : match r with
      | .Ok c => R = some (componentsV c)
      | .Err _ => R = none) (n e d p q dp dq qi : Nat) :
    (∃ c, r = .Ok c ∧ rsaNats c = [n, e, d, p, q, dp, dq, qi]) ↔
      R = some (rsaInts n e d p q dp dq qi) := by
  rcases r with c | x <;> simp only at hr
  · have h1 := hR hr
    constructor
    · rintro ⟨_, h, hn⟩
      cases h
      simp only [rsaNats, List.cons.injEq, and_true] at hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hn
      rw [hr, h1]
      rfl
    · intro h
      rw [hr] at h
      simp only [Option.some.injEq, componentsV, rsaInts, RsaPrivV.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      exact ⟨c, rfl, by simp only [rsaNats, h1, h2, h3, h4, h5, h6, h7, h8, beNat_derUInt]⟩
  · simp [hr]

/-- `rsa::private_components`. -/
theorem private_components_everparse (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.rsa.private_components der ⦃ r => ∀ n e d p q dp dq qi : Nat,
      (∃ c, r = .Ok c ∧ rsaNats c = [n, e, d, p, q, dp, dq, qi]) ↔ rsaPrivateKey der.val =
        some (((0 : Int), (n : Int), (e : Int), (d : Int), (p : Int), (q : Int), (dp : Int), (dq : Int),
          (qi : Int)), der.length) ⦄ := by
  apply WP.spec_mono (private_components_spec der)
  intro r hr n e d p q dp dq qi
  exact (private_iff privateComponents_eq hr ..).trans (privateComponents_everparse hl ..)

/-- `rsa::pkcs8_private_components`. -/
theorem pkcs8_private_components_everparse (der : Slice U8) (hl : der.length ≤ maxDer) :
    high.rsa.pkcs8_private_components der ⦃ r => ∀ n e d p q dp dq qi : Nat,
      (∃ c, r = .Ok c ∧ rsaNats c = [n, e, d, p, q, dp, dq, qi]) ↔ ∃ arcs ∈ rsaOids, ∃ key,
        OakHolds rsaAlgorithms arcs (rsaNull arcs) der.val key none ∧ rsaPrivateKey key =
          some (((0 : Int), (n : Int), (e : Int), (d : Int), (p : Int), (q : Int), (dp : Int),
            (dq : Int), (qi : Int)), key.length) ⦄ := by
  apply WP.spec_mono (pkcs8_private_components_spec der)
  intro r hr n e d p q dp dq qi
  exact (private_iff pkcs8PrivateComponents_eq hr ..).trans (pkcs8PrivateComponents_everparse hl ..)

/-- `ecdsa::der_to_fixed` accepts the signatures EverParse reads whose integers
fit, and writes those integers. -/
theorem der_to_fixed_everparse (sig fixed : Slice U8) (L : Nat) (hL : fixed.length = 2 * L)
    (hL' : L ≤ 16000) (hl : sig.length ≤ maxDer) :
    high.ecdsa.der_to_fixed sig fixed ⦃ x => x.2.length = fixed.length ∧
      (x.1 = true ↔ ∃ r s : Nat, r < 256 ^ L ∧ s < 256 ^ L ∧
        integerPair sig.val = some (((r : Int), (s : Int)), sig.length)) ∧
      ∀ r s : Nat, r < 256 ^ L → s < 256 ^ L →
        integerPair sig.val = some (((r : Int), (s : Int)), sig.length) →
          beNat (x.2.val.take L) = r ∧ beNat (x.2.val.drop L) = s ⦄ := by
  apply WP.spec_mono (der_to_fixed_correct sig fixed L hL hL')
  rintro x ⟨h1, h2⟩
  have e := derSig_everparse hl
  refine ⟨h1, ?_⟩
  change (_ ↔ ∃ r s : Nat, _ ∧ _ ∧ integerPair sig.val = some (_, sig.val.length)) ∧
    ∀ r s : Nat, _ → _ → integerPair sig.val = some (_, sig.val.length) → _
  simp only [← e]
  split_ifs at h2 with h
  · exact ⟨by simpa [h2.1] using h, h2.2⟩
  · exact ⟨by simpa [h2] using h, fun r s hr hs he => absurd ⟨r, s, hr, hs, he⟩ h⟩

end rind.der
