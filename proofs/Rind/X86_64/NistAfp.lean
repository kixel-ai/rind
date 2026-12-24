module
public import Rind.AfpSec1
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P384Signature
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.P521Signature
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# P-384's and P-521's encodings, key pairs, ECDH and digests are the AFP's

`Rind.AfpSec1` transliterates the Archive of Formal Proofs' SEC 1. Each theorem
here says one of the specs rind's P-384 and P-521 theorems state is that one.
An outcome is the AFP's in which inputs it accepts and what it gives for them.
Which error refuses the rest is rind's own choice.

The AFP has no hybrid encoding, so `sec1Outcome_ok` leaves `x962Hybrid` as it
is. `admin/prove` writes the other targets' proofs from this file by renaming
the target.
-/

namespace rind.x86_64.NistAfp
open rind.spec.afp

/-! ## Either curve

`p` is the curve's prime, `l` bytes long, and `c` its constant term. Each
definition is one that P-384 and P-521 each state for themselves. -/

/-- An X9.62 key's parse outcome. -/
def x962Outcome (p c l : Nat) {α : Type} (bytes : List U8) (good : α → Prop) (r : core.result.Result α error.Error) :
    Prop :=
  match bytes.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if bytes.length = 2 * l + 1 then
        if nist.OnCurve p c (some (coords l bytes)) then ∃ a, r = .Ok a ∧ good a
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

/-- A SEC 1 key's parse outcome. -/
def sec1Outcome (p c l : Nat) {α : Type} (bytes : List U8) (good : nist.Point → α → Prop)
    (r : core.result.Result α error.Error) : Prop :=
  match bytes with
  | [] => r = .Err (.KeyRejected .WrongLength)
  | t :: rest =>
    if t = 4#u8 then x962Outcome p c l bytes (good (some (coords l bytes))) r
    else if t = 2#u8 ∨ t = 3#u8 then
      match decompress p c l bytes with
      | some P => ∃ a, r = .Ok a ∧ good (some P) a
      | none => ∃ e, r = .Err e
    else if t = 6#u8 ∨ t = 7#u8 then
      if 1 < bytes.length ∧ x962Hybrid bytes = bytes then
        x962Outcome p c l (4#u8 :: rest) (good (some (coords l (4#u8 :: rest)))) r
      else r = .Err (.KeyRejected .PointEncoding)
    else r = .Err (.KeyRejected .PointEncoding)

/-- What `octets_to_point_nocomp` accepts. -/
def Accepts (p c : Nat) (b : List U8) (P : Nat × Nat) : Prop :=
  octetsToPointNocomp p (p - 3) c (octets b) = some (some P)

/-- The finite point `octets_to_point` finds in `b`. A hybrid key, which the
AFP has not, is `x962Hybrid` of itself, and loads as the uncompressed one with its
coordinates. -/
def Loads (p c : Nat) (b : List U8) (P : Nat × Nat) : Prop :=
  octetsToPoint p (p - 3) c (octets b) = some (some P) ∨
    (1 < b.length ∧ x962Hybrid b = b) ∧ octetsToPoint p (p - 3) c (octets (4#u8 :: b.tail)) = some (some P)

section Curve

variable {p c l : ℕ} [Fact p.Prime]

theorem accepts_iff (hl : wordLength 8 p = l) (b : List U8) (P : ℕ × ℕ) :
    Accepts p c b P ↔
      (b.length = 2 * l + 1 ∧ b.head? = some 4#u8 ∧ nist.OnCurve p c (some (coords l b))) ∧ coords l b = P := by
  rw [Accepts, octetsToPointNocomp_eq hl]
  split <;> simp_all

theorem x962Outcome_ok (hl : wordLength 8 p = l) {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    x962Outcome p c l b (good (some (coords l b))) (.Ok a) ↔ ∃ P, Accepts p c b P ∧ good (some P) a := by
  simp only [accepts_iff hl, x962Outcome]
  cases b.head? with
  | none => simp
  | some t =>
    by_cases h4 : t = 4#u8 <;> by_cases hb : b.length = 2 * l + 1 <;>
      by_cases hc : nist.OnCurve p c (some (coords l b)) <;> simp [h4, hb, hc]

theorem x962Outcome_err (hl : wordLength 8 p = l) {α : Type} (b : List U8) (good : α → Prop) :
    (∃ e, x962Outcome p c l b good (.Err e)) ↔ ¬ ∃ P, Accepts p c b P := by
  simp only [accepts_iff hl, x962Outcome]
  cases b.head? with
  | none => simp
  | some t =>
    by_cases h4 : t = 4#u8 <;> by_cases hb : b.length = 2 * l + 1 <;>
      by_cases hc : nist.OnCurve p c (some (coords l b)) <;> simp [h4, hb, hc]

omit [Fact p.Prime] in
theorem decompress_tag {t : U8} {xs : List U8} {P} (h : decompress p c l (t :: xs) = some P) :
    t = 2#u8 ∨ t = 3#u8 := by
  by_contra hn
  rw [decompress, ite_eq_right (fun hc => hn (hc.2.1.imp (fun h => UScalar.eq_of_val_eq h)
    (fun h => UScalar.eq_of_val_eq h)))] at h
  cases h

variable [Fact (3 < p)]

/-- `Loads`, by the tag. -/
theorem loads_cons (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true) (t : U8)
    (rest : List U8) (P : ℕ × ℕ) :
    Loads p c (t :: rest) P ↔
      (t = 4#u8 ∧ Accepts p c (t :: rest) P) ∨
      ((t = 2#u8 ∨ t = 3#u8) ∧ decompress p c l (t :: rest) = some P) ∨
      ((t = 6#u8 ∨ t = 7#u8) ∧ (1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest) ∧ Accepts p c (4#u8 :: rest) P) := by
  have h4 : decompress p c l (4#u8 :: rest) ≠ some P := fun h => absurd (decompress_tag h) (by decide)
  simp only [Loads, octetsToPoint_iff hl hl0 hp4 hr, List.tail_cons, ← accepts_iff hl, h4, or_false]
  constructor
  · rintro ((h | h) | ⟨hh, h⟩)
    · exact .inl ⟨Option.some.inj ((accepts_iff hl _ _).mp h).1.2.1, h⟩
    · exact .inr (.inl ⟨decompress_tag h, h⟩)
    · exact .inr (.inr ⟨((eq_x962Hybrid_iff _ _).mp hh).1, hh, h⟩)
  · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h

theorem sec1Outcome_ok (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    sec1Outcome p c l b good (.Ok a) ↔ ∃ P, Loads p c b P ∧ good (some P) a := by
  rcases b with _ | ⟨t, rest⟩
  · simp [sec1Outcome, Loads, octetsToPoint_iff hl hl0 hp4 hr, decompress]
  simp only [sec1Outcome, loads_cons hl hl0 hp4 hr]
  have h42 : ¬ (4#u8 = 2#u8 ∨ 4#u8 = 3#u8) := by decide
  have h46 : ¬ (4#u8 = 6#u8 ∨ 4#u8 = 7#u8) := by decide
  by_cases h4 : t = 4#u8
  · subst h4
    simp only [↓reduceIte, h42, h46, false_and, or_false, true_and]
    exact x962Outcome_ok hl _ good a
  by_cases h2 : t = 2#u8 ∨ t = 3#u8
  · have h6 : ¬ (t = 6#u8 ∨ t = 7#u8) := by rcases h2 with rfl | rfl <;> decide
    simp only [h4, h2, h6, ↓reduceIte, false_and, or_false, false_or, true_and]
    cases decompress p c l (t :: rest) <;> simp
  by_cases h6 : t = 6#u8 ∨ t = 7#u8
  · by_cases hh : 1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, false_or, true_and]
      exact x962Outcome_ok hl _ good a
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, and_false, or_false]; simp
  · simp [h4, h2, h6]

theorem sec1Outcome_err (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    {α : Type} (b : List U8) (good : nist.Point → α → Prop) :
    (∃ e, sec1Outcome p c l b good (.Err e)) ↔ ¬ ∃ P, Loads p c b P := by
  rcases b with _ | ⟨t, rest⟩
  · simp [sec1Outcome, Loads, octetsToPoint_iff hl hl0 hp4 hr, decompress]
  simp only [sec1Outcome, loads_cons hl hl0 hp4 hr]
  have h42 : ¬ (4#u8 = 2#u8 ∨ 4#u8 = 3#u8) := by decide
  have h46 : ¬ (4#u8 = 6#u8 ∨ 4#u8 = 7#u8) := by decide
  by_cases h4 : t = 4#u8
  · subst h4
    simp only [↓reduceIte, h42, h46, false_and, or_false, true_and]
    exact x962Outcome_err hl _ _
  by_cases h2 : t = 2#u8 ∨ t = 3#u8
  · have h6 : ¬ (t = 6#u8 ∨ t = 7#u8) := by rcases h2 with rfl | rfl <;> decide
    simp only [h4, h2, h6, ↓reduceIte, false_and, or_false, false_or, true_and]
    cases decompress p c l (t :: rest) with
    | none => simpa using ⟨.BadSignature⟩
    | some P => simp
  by_cases h6 : t = 6#u8 ∨ t = 7#u8
  · by_cases hh : 1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, false_or, true_and]
      exact x962Outcome_err hl _ _
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, and_false, or_false]; simp
  · simp [h4, h2, h6]

/-- A public key, as `point_to_octets` encodes `ECkeyGen`'s. -/
theorem publicKey_iff (hl : wordLength 8 p = l) (hpl : p < 256 ^ l) {G : nist.Point}
    (hG : ∃ X : (nist.curve p c).Point, nist.fromM X = G) {n d : ℕ} (hn : nist.OrderOf p n G)
    (hd : ecPrivateKeyValid n d) (b : List U8) :
    octets b = pointToOctets p (ecKeyGen p (p - 3) G d) false ↔
      b.length = 2 * l + 1 ∧ b.head? = some 4#u8 ∧ nist.pow p G d = some (coords l b) := by
  rw [ecKeyGen, pointMult_eq hG]
  cases hq : nist.pow p G d with
  | none => exact (hn d hd.1 hd.2 hq).elim
  | some P =>
    have hc : nist.OnCurve p c (some P) := by
      obtain ⟨X, rfl⟩ := hG
      rw [← hq, nist.pow_fromM]
      exact nist.onCurve_fromM _
    rw [octets_eq_pointToOctets_iff hl (hc.1.trans hpl) (hc.2.1.trans hpl), Option.some.injEq]
    exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

/-! ### ECDH -/

/-- An ECDH outcome for the peer's point `P`, whose secret `mk` wraps. -/
def agreement (p c : Nat) {S : Type} (mk : S → high.agreement.Secret) (val : S → List U8) (k : Nat) (P : nist.Point)
    (r : core.result.Result high.agreement.Secret error.Error) : Prop :=
  match nist.pow p P k with
  | some (x, y) =>
    if nist.OnCurve p c (some (x, y)) then ∃ s, r = .Ok (mk s) ∧ beNat (val s) = x
    else r = .Err .Fault
  | none => r = .Err .Fault

/-- `z` is `ECDHprim`'s field element for `k` and the uncompressed `peer`. -/
def Shared (p c k : Nat) (peer : List U8) (z : Nat) : Prop :=
  ∃ P, Accepts p c peer P ∧ ecdhPrim p (p - 3) k (some P) = some z

/-- `z` is `ECDHprim`'s field element for `k` and the point `Loads` finds in
`peer`, in any encoding. -/
def SharedLoads (p c k : Nat) (peer : List U8) (z : Nat) : Prop :=
  ∃ P, Loads p c peer P ∧ ecdhPrim p (p - 3) k (some P) = some z

theorem pow_onCurve (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {P : nist.Point}
    (hP : nist.OnCurve p c P) (k : ℕ) : nist.OnCurve p c (nist.pow p P k) := by
  obtain ⟨X, rfl⟩ := hs _ hP
  rw [nist.pow_fromM]
  exact nist.onCurve_fromM _

/-- `ECDHprim`, on a point of the curve. -/
theorem ecdhPrim_iff (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {P : nist.Point}
    (hP : nist.OnCurve p c P) (k z : ℕ) :
    ecdhPrim p (p - 3) k P = some z ↔
      ∃ y, nist.pow p P k = some (z, y) ∧ nist.OnCurve p c (some (z, y)) := by
  have hc := pow_onCurve hs hP k
  rw [ecdhPrim, pointMult_eq (hs _ hP)]
  cases hq : nist.pow p P k with
  | none => simp
  | some Q =>
    obtain ⟨x, y⟩ := Q
    rw [hq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨y, ⟨rfl, rfl⟩, hc⟩
    · rintro ⟨_, ⟨h, -⟩, -⟩; exact h

theorem agreement_ok (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {S : Type}
    (mk : S → high.agreement.Secret) (val : S → List U8) (k : ℕ) {P : nist.Point} (hP : nist.OnCurve p c P)
    (r : high.agreement.Secret) :
    agreement p c mk val k P (.Ok r) ↔ ∃ s, r = mk s ∧ ecdhPrim p (p - 3) k P = some (beNat (val s)) := by
  simp only [agreement, ecdhPrim_iff hs hP]
  cases hq : nist.pow p P k with
  | none => simp
  | some Q =>
    obtain ⟨x, y⟩ := Q
    have hon : nist.OnCurve p c (some (x, y)) := hq ▸ pow_onCurve hs hP k
    simp only [hon, ↓reduceIte, core.result.Result.Ok.injEq, Option.some.injEq, Prod.mk.injEq]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    constructor
    · rintro rfl; exact ⟨y, ⟨rfl, rfl⟩, hon⟩
    · rintro ⟨_, ⟨h, -⟩, -⟩; exact h.symm

theorem agreement_err (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {S : Type}
    (mk : S → high.agreement.Secret) (val : S → List U8) (k : ℕ) {P : nist.Point} (hP : nist.OnCurve p c P) :
    (∃ e, agreement p c mk val k P (.Err e)) ↔ ¬ ∃ z, ecdhPrim p (p - 3) k P = some z := by
  simp only [agreement, ecdhPrim_iff hs hP]
  cases hq : nist.pow p P k with
  | none => simp
  | some Q =>
    obtain ⟨x, y⟩ := Q
    have hon : nist.OnCurve p c (some (x, y)) := hq ▸ pow_onCurve hs hP k
    simp [hon]

omit [Fact (3 < p)] in
theorem accepts_onCurve (hl : wordLength 8 p = l) {b : List U8} {P : ℕ × ℕ} (h : Accepts p c b P) :
    nist.OnCurve p c (some P) := by
  obtain ⟨⟨-, -, hc⟩, rfl⟩ := (accepts_iff hl _ _).mp h
  exact hc

/-- From the peer's bytes: `x962Outcome` parses the uncompressed point that
`agreement` then takes, and together they give the secret `Shared` says. -/
theorem x962_agreement_ok (hl : wordLength 8 p = l)
    (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {S : Type}
    (mk : S → high.agreement.Secret) (val : S → List U8) (k : ℕ) (peer : List U8) (r : high.agreement.Secret) :
    (∃ P, x962Outcome p c l peer (fun P : nist.Point => P = some (coords l peer)) (.Ok P) ∧
        agreement p c mk val k P (.Ok r)) ↔
      ∃ s, r = mk s ∧ Shared p c k peer (beNat (val s)) := by
  have h (P : nist.Point) : x962Outcome p c l peer (fun P : nist.Point => P = some (coords l peer)) (.Ok P) ↔
      ∃ Q, Accepts p c peer Q ∧ P = some Q := x962Outcome_ok hl peer (fun Q P => P = Q) P
  constructor
  · rintro ⟨P, hP, hr⟩
    obtain ⟨Q, hQ, rfl⟩ := (h P).mp hP
    obtain ⟨s, hs', hz⟩ := (agreement_ok hs mk val k (accepts_onCurve hl hQ) r).mp hr
    exact ⟨s, hs', Q, hQ, hz⟩
  · rintro ⟨s, hs', Q, hQ, hz⟩
    exact ⟨some Q, (h _).mpr ⟨Q, hQ, rfl⟩, (agreement_ok hs mk val k (accepts_onCurve hl hQ) r).mpr ⟨s, hs', hz⟩⟩

/-- Either step refuses exactly the bytes that have no `Shared` secret. -/
theorem x962_agreement_err (hl : wordLength 8 p = l)
    (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {S : Type}
    (mk : S → high.agreement.Secret) (val : S → List U8) (k : ℕ) (peer : List U8) :
    ((∃ e, x962Outcome p c l peer (fun P : nist.Point => P = some (coords l peer)) (.Err e)) ∨
        ∃ P, x962Outcome p c l peer (fun P : nist.Point => P = some (coords l peer)) (.Ok P) ∧
          ∃ e, agreement p c mk val k P (.Err e)) ↔
      ¬ ∃ z, Shared p c k peer z := by
  have h (P : nist.Point) : x962Outcome p c l peer (fun P : nist.Point => P = some (coords l peer)) (.Ok P) ↔
      ∃ Q, Accepts p c peer Q ∧ P = some Q := x962Outcome_ok hl peer (fun Q P => P = Q) P
  rw [x962Outcome_err hl peer (fun P : nist.Point => P = some (coords l peer))]
  constructor
  · rintro (hn | ⟨P, hP, he⟩) ⟨z, Q, hQ, hz⟩
    · exact hn ⟨Q, hQ⟩
    · obtain ⟨Q', hQ', rfl⟩ := (h P).mp hP
      have hQQ : some (some Q') = some (some Q) := Eq.trans (Eq.symm hQ') hQ
      obtain rfl := Option.some.inj (Option.some.inj hQQ)
      exact (agreement_err hs mk val k (accepts_onCurve hl hQ)).mp he ⟨z, hz⟩
  · intro hn
    by_cases ha : ∃ Q, Accepts p c peer Q
    · obtain ⟨Q, hQ⟩ := ha
      exact .inr ⟨some Q, (h _).mpr ⟨Q, hQ, rfl⟩,
        (agreement_err hs mk val k (accepts_onCurve hl hQ)).mpr fun ⟨z, hz⟩ => hn ⟨z, Q, hQ, hz⟩⟩
    · exact .inl ha

/-- Bytes hold at most one point. -/
theorem loads_unique (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    {b : List U8} {P Q : ℕ × ℕ} (hP : Loads p c b P) (hQ : Loads p c b Q) : P = Q := by
  have mixed {R : ℕ × ℕ} (h : octetsToPoint p (p - 3) c (octets b) = some (some R))
      (hh : 1 < b.length ∧ x962Hybrid b = b) : False := by
    rcases b with _ | ⟨t, rest⟩
    · simp at hh
    have ht := ((eq_x962Hybrid_iff _ _).mp hh).1
    rcases (octetsToPoint_iff hl hl0 hp4 hr _ _).mp h with h | h
    · have h4 : t = 4#u8 := Option.some.inj h.1.2.1
      subst h4
      exact absurd ht (by decide)
    · rcases decompress_tag h with h2 | h2 <;> subst h2 <;> exact absurd ht (by decide)
  unfold Loads at hP hQ
  rcases hP with hP | ⟨hh, hP⟩ <;> rcases hQ with hQ | ⟨hh', hQ⟩
  · exact Option.some.inj (Option.some.inj (hP.symm.trans hQ))
  · exact (mixed hP hh').elim
  · exact (mixed hQ hh).elim
  · exact Option.some.inj (Option.some.inj (hP.symm.trans hQ))

/-- `Shared` is `SharedLoads` of the bytes with the uncompressed tag. -/
theorem shared_iff_loads (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    (k : ℕ) (b : List U8) (z : ℕ) : Shared p c k b z ↔ b.head? = some 4#u8 ∧ SharedLoads p c k b z := by
  have h (P : ℕ × ℕ) : Accepts p c b P ↔ b.head? = some 4#u8 ∧ Loads p c b P := by
    rcases b with _ | ⟨t, rest⟩
    · simp [accepts_iff hl]
    rw [loads_cons hl hl0 hp4 hr]
    constructor
    · intro h
      have h4 : t = 4#u8 := Option.some.inj ((accepts_iff hl _ _).mp h).1.2.1
      exact ⟨congrArg some h4, .inl ⟨h4, h⟩⟩
    · rintro ⟨h4, h⟩
      have h4 : t = 4#u8 := Option.some.inj h4
      subst h4
      rcases h with ⟨-, h⟩ | ⟨h2, -⟩ | ⟨h6, -⟩
      · exact h
      · exact absurd h2 (by decide)
      · exact absurd h6 (by decide)
  simp only [Shared, SharedLoads, h, and_assoc, exists_and_left]

/-- What `agreement` gives for the point the peer's bytes hold, by those bytes. -/
theorem agreement_loads (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    (hs : ∀ P, nist.OnCurve p c P → ∃ X : (nist.curve p c).Point, nist.fromM X = P) {S : Type}
    (mk : S → high.agreement.Secret) (val : S → List U8) (k : ℕ) {peer : List U8} {P : ℕ × ℕ} (hP : Loads p c peer P)
    (hon : nist.OnCurve p c (some P)) {r : core.result.Result high.agreement.Secret error.Error}
    (h : agreement p c mk val k (some P) r) :
    (∀ secret, r = .Ok secret → ∃ s, secret = mk s ∧ SharedLoads p c k peer (beNat (val s))) ∧
      ((∃ e, r = .Err e) ↔ ¬ ∃ z, SharedLoads p c k peer z) := by
  have hz (z : ℕ) : SharedLoads p c k peer z ↔ ecdhPrim p (p - 3) k (some P) = some z := by
    constructor
    · rintro ⟨Q, hQ, hz⟩
      obtain rfl := loads_unique hl hl0 hp4 hr hQ hP
      exact hz
    · exact fun h => ⟨P, hP, h⟩
  simp only [hz]
  rcases r with secret | e
  · have h1 := (agreement_ok hs mk val k hon secret).mp h
    refine ⟨fun _ h => (by cases h; exact h1), ?_⟩
    obtain ⟨s, -, h⟩ := h1
    simp [h]
  · have h1 := (agreement_err hs mk val k hon).mp ⟨e, h⟩
    exact ⟨fun _ h => (by cases h), fun _ => h1, fun _ => ⟨e, rfl⟩⟩

end Curve

/-! ## Digests -/

/-- A hash of bytes as the AFP's `hash_type`, on octets. -/
def hashOf (H : List U8 → List U8) (M : Octets) : Octets := octets (H (M.map fun n => ⟨BitVec.ofNat 8 n⟩))

theorem hashOf_octets (H : List U8 → List U8) (M : List U8) : hashOf H (octets M) = octets (H M) := by
  have h : (octets M).map (fun n => (⟨BitVec.ofNat 8 n⟩ : U8)) = M := by
    rw [octets, List.map_map]
    refine (List.map_congr_left fun u _ => ?_).trans (List.map_id _)
    exact UScalar.eq_of_val_eq (by simp)
  rw [hashOf, h]

/-- `digestE` is `ECDSA_compute_e` mod `n`, for a digest cut to `k` bytes as
long as `n`, or one no longer than `n`. ECDSA reads the integer mod `n`. -/
theorem digestE_eq (H : List Byte → List Byte) {k n : ℕ} (msg : List U8) (h : 8 * k = wordLength 1 n ∨
      (H (bv msg)).length ≤ k ∧ 8 * (H (bv msg)).length ≤ wordLength 1 n) :
    digestE H k n msg = ecdsaComputeE n (hashOf fun M => ofBv (H (bv M))) (octets msg) % n := by
  rw [ecdsaComputeE_eq (hashOf_octets _ msg) (k := k) (by simpa [ofBv] using h), digestE]

/-- On P-256, with any hash. -/
theorem p256_digestE_eq (H : List Byte → List Byte) (msg : List U8) :
    digestE H 32 n256 msg = ecdsaComputeE n256 (hashOf fun M => ofBv (H (bv M))) (octets msg) % n256 :=
  digestE_eq H msg (.inl n256_bits.symm)

/-! ## P-384 -/

theorem p384_octets : wordLength 8 P384_p = 48 := p384_eq.1 ▸ afp.p384_octets

theorem p384_noRoot : nist.noRoot P384_p P384_b = true := by
  rw [p384_eq.1, p384_eq.2.2.2.1]; exact rind.spec.p384_noRoot

/-- `P384.x962Outcome` accepts what `octets_to_point_nocomp` does, with `good`
of the point, whose coordinates are `p384Coords`. -/
theorem p384_x962Outcome_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P384.x962Outcome b (good (some (p384Coords b))) (.Ok a) ↔
      ∃ P, Accepts P384_p P384_b b P ∧ good (some P) a := by
  rw [p384_eq.1, p384_eq.2.2.2.1]
  exact x962Outcome_ok afp.p384_octets b good a

theorem p384_x962Outcome_err {α : Type} (b : List U8) (good : α → Prop) :
    (∃ e, P384.x962Outcome b good (.Err e)) ↔ ¬ ∃ P, Accepts P384_p P384_b b P := by
  rw [p384_eq.1, p384_eq.2.2.2.1]
  exact x962Outcome_err afp.p384_octets b good

/-- `p384PublicKey` is `point_to_octets` of `ECkeyGen`'s point. -/
theorem p384PublicKey_iff {d : ℕ} (hd : ecPrivateKeyValid P384_n d) (b : List U8) :
    p384PublicKey d b ↔ octets b = pointToOctets P384_p (ecKeyGen P384_p P384_a P384_G d) false := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p384_eq
  rw [hn] at hd
  rw [hp, ha, hG]
  exact (publicKey_iff afp.p384_octets (by simp [p384]) (p384_exists_fromM _ p384OnCurve_G)
    (p384_order _ p384OnCurve_G (by simp [p384G])) hd b).symm

/-- `x962Compress384` is `point_to_octets`, compressed. -/
theorem x962Compress384_eq (b : List U8) (hb : b.length = 97) :
    octets (x962Compress384 b) = pointToOctets P384_p (some (p384Coords b)) true := by
  rw [p384_eq.1]
  exact octets_compress afp.p384_octets (by decide) b hb

theorem p384_decompress (b : List U8) :
    P384Decompress.decompress b = (decompress p384 b384 48 b).map fun P => P384Decompress.toM (some P) := by
  rcases b with _ | ⟨t, xs⟩
  · rfl
  obtain ⟨x, hx⟩ : ∃ x : ZMod p384, x = (beNat xs : ZMod p384) := ⟨_, rfl⟩
  obtain ⟨rhs, hr⟩ : ∃ rhs, rhs = x ^ 3 - 3 * x + b384 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = rhs ^ ((p384 + 1) / 4) := ⟨_, rfl⟩
  rw [P384Decompress.decompress, decompress]
  simp only [← hx, ← hr, ← hy]
  by_cases hc : xs.length = 48 ∧ (t.val = 2 ∨ t.val = 3) ∧ beNat xs < p384
  · by_cases hq : y ^ 2 = rhs
    · simp only [hc, hq, and_self, ↓reduceIte, Option.map_some]
    · simp only [hc, hq, and_self, ↓reduceIte, Option.map_none]
  · simp only [hc, ↓reduceIte, Option.map_none]

/-- `P384Decompress.decompress` is `octets_to_point_comp`. -/
theorem p384_decompress_eq (b : List U8) :
    (P384Decompress.decompress b).map nist.fromM = octetsToPointComp P384_p P384_a P384_b (octets b) := by
  obtain ⟨hp, -, ha, hb, -⟩ := p384_eq
  rw [hp, ha, hb, octetsToPointComp_eq afp.p384_octets (by simp [p384]) rind.spec.p384_noRoot, p384_decompress,
    Option.map_map]
  refine Option.map_congr fun P hP => ?_
  exact P384Decompress.fromM_toM (decompress_onCurve hP)

theorem p384_sec1Outcome {α : Type} (b : List U8) (good : nist.Point → α → Prop) (r) :
    P384.sec1Outcome b good r ↔ sec1Outcome p384 b384 48 b good r := by
  rcases b with _ | ⟨t, rest⟩
  · exact Iff.rfl
  simp only [P384.sec1Outcome, sec1Outcome, p384_decompress]
  refine Iff.of_eq (ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl)
  cases hd : decompress p384 b384 48 (t :: rest) with
  | none => rfl
  | some P => simp only [Option.map_some, P384Decompress.fromM_toM (decompress_onCurve hd)]

/-- `P384.sec1Outcome` accepts the keys `octets_to_point` finds a finite point
in, with `good` of the point. -/
theorem p384_sec1Outcome_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P384.sec1Outcome b good (.Ok a) ↔ ∃ P, Loads P384_p P384_b b P ∧ good (some P) a := by
  rw [p384_eq.1, p384_eq.2.2.2.1, p384_sec1Outcome]
  exact sec1Outcome_ok afp.p384_octets (by decide) (by simp [p384]) rind.spec.p384_noRoot b good a

theorem p384_sec1Outcome_err {α : Type} (b : List U8) (good : nist.Point → α → Prop) :
    (∃ e, P384.sec1Outcome b good (.Err e)) ↔ ¬ ∃ P, Loads P384_p P384_b b P := by
  simp only [p384_eq.1, p384_eq.2.2.2.1, p384_sec1Outcome]
  exact sec1Outcome_err afp.p384_octets (by decide) (by simp [p384]) rind.spec.p384_noRoot b good

/-- `p384Agreement` gives the 48 bytes of `ECDHprim`'s field element, for
every peer's point on the curve. `p384_x962_agreement_ok` and
`p384Agreement_loads` say the same of the peer's bytes. -/
theorem p384Agreement_ok (k : ℕ) {P : nist.Point} (hP : p384OnCurve P) (r : high.agreement.Secret) :
    p384Agreement k P (.Ok r) ↔ ∃ s, r = .P384 s ∧ ecdhPrim P384_p P384_a k P = some (beNat s.val) := by
  rw [p384_eq.1, p384_eq.2.2.1]
  exact agreement_ok p384_exists_fromM .P384 (·.val) k hP r

theorem p384Agreement_err (k : ℕ) {P : nist.Point} (hP : p384OnCurve P) :
    (∃ e, p384Agreement k P (.Err e)) ↔ ¬ ∃ z, ecdhPrim P384_p P384_a k P = some z := by
  rw [p384_eq.1, p384_eq.2.2.1]
  exact agreement_err p384_exists_fromM .P384 (·.val) k hP

/-- `P384.x962Outcome`'s point of the peer's bytes, then `p384Agreement`: the
48 bytes of `ECDHprim`'s field element for the point
`octets_to_point_nocomp` finds in them. -/
theorem p384_x962_agreement_ok (k : ℕ) (peer : List U8) (r : high.agreement.Secret) :
    (∃ P, P384.x962Outcome peer (fun P : nist.Point => P = some (p384Coords peer)) (.Ok P) ∧ p384Agreement k P (.Ok r)) ↔
      ∃ s, r = .P384 s ∧ Shared P384_p P384_b k peer (beNat s.val) := by
  rw [p384_eq.1, p384_eq.2.2.2.1]
  exact x962_agreement_ok afp.p384_octets p384_exists_fromM .P384 (·.val) k peer r

theorem p384_x962_agreement_err (k : ℕ) (peer : List U8) :
    ((∃ e, P384.x962Outcome peer (fun P : nist.Point => P = some (p384Coords peer)) (.Err e)) ∨
        ∃ P, P384.x962Outcome peer (fun P : nist.Point => P = some (p384Coords peer)) (.Ok P) ∧
          ∃ e, p384Agreement k P (.Err e)) ↔
      ¬ ∃ z, Shared P384_p P384_b k peer z := by
  rw [p384_eq.1, p384_eq.2.2.2.1]
  exact x962_agreement_err afp.p384_octets p384_exists_fromM .P384 (·.val) k peer

/-- On bytes with the uncompressed tag, `SharedLoads` is `Shared`. -/
theorem p384_shared_iff_loads (k : ℕ) (b : List U8) (z : ℕ) :
    Shared P384_p P384_b k b z ↔ b.head? = some 4#u8 ∧ SharedLoads P384_p P384_b k b z := by
  rw [p384_eq.1, p384_eq.2.2.2.1]
  exact shared_iff_loads afp.p384_octets (by decide) (by simp [p384]) rind.spec.p384_noRoot k b z

/-- `p384Agreement` with the point the peer's bytes hold, in any encoding: a
secret is `ECDHprim`'s for those bytes, and an error means there is none. -/
theorem p384Agreement_loads (k : ℕ) {peer : List U8} {P : ℕ × ℕ} (hP : Loads P384_p P384_b peer P)
    (hon : p384OnCurve (some P)) {r : core.result.Result high.agreement.Secret error.Error}
    (h : p384Agreement k (some P) r) :
    (∀ secret, r = .Ok secret → ∃ s, secret = .P384 s ∧ SharedLoads P384_p P384_b k peer (beNat s.val)) ∧
      ((∃ e, r = .Err e) ↔ ¬ ∃ z, SharedLoads P384_p P384_b k peer z) := by
  rw [p384_eq.1, p384_eq.2.2.2.1] at hP ⊢
  exact agreement_loads afp.p384_octets (by decide) (by simp [p384]) rind.spec.p384_noRoot p384_exists_fromM .P384 (·.val) k
    hP hon h

/-- With any hash. -/
theorem p384_digestE_eq (H : List Byte → List Byte) (msg : List U8) :
    digestE H 48 n384 msg = ecdsaComputeE P384_n (hashOf fun M => ofBv (H (bv M))) (octets msg) % P384_n := by
  rw [p384_eq.2.1]
  exact digestE_eq H msg (.inl n384_bits.symm)

/-- `sha384E` is `ECDSA_compute_e` with SHA-384, mod `n`. -/
theorem sha384E_eq (msg : List U8) :
    sha384E msg = ecdsaComputeE P384_n (hashOf sha384) (octets msg) % P384_n := by
  have hl : (sha384 msg).length ≤ 48 := List.length_take_le _ _
  rw [p384_eq.2.1, ecdsaComputeE_eq (hashOf_octets _ msg) (k := 48) (.inl n384_bits.symm),
    List.take_of_length_le hl, sha384E]

/-! ## P-521 -/

/-- `P521.x962Outcome` accepts what `octets_to_point_nocomp` does, with `good`
of the point, whose coordinates are `p521Coords`. -/
theorem p521_x962Outcome_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P521.x962Outcome b (good (some (p521Coords b))) (.Ok a) ↔
      ∃ P, Accepts P521_p P521_b b P ∧ good (some P) a := by
  rw [p521_eq.1, p521_eq.2.2.2.1]
  exact x962Outcome_ok afp.p521_octets b good a

theorem p521_x962Outcome_err {α : Type} (b : List U8) (good : α → Prop) :
    (∃ e, P521.x962Outcome b good (.Err e)) ↔ ¬ ∃ P, Accepts P521_p P521_b b P := by
  rw [p521_eq.1, p521_eq.2.2.2.1]
  exact x962Outcome_err afp.p521_octets b good

/-- `p521PublicKey` is `point_to_octets` of `ECkeyGen`'s point. -/
theorem p521PublicKey_iff {d : ℕ} (hd : ecPrivateKeyValid P521_n d) (b : List U8) :
    p521PublicKey d b ↔ octets b = pointToOctets P521_p (ecKeyGen P521_p P521_a P521_G d) false := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p521_eq
  rw [hn] at hd
  rw [hp, ha, hG]
  exact (publicKey_iff afp.p521_octets (by simp [p521]) (p521_exists_fromM _ p521OnCurve_G)
    (p521_order _ p521OnCurve_G (by simp [p521G])) hd b).symm

/-- `x962Compress521` is `point_to_octets`, compressed. -/
theorem x962Compress521_eq (b : List U8) (hb : b.length = 133) :
    octets (x962Compress521 b) = pointToOctets P521_p (some (p521Coords b)) true := by
  rw [p521_eq.1]
  exact octets_compress afp.p521_octets (by decide) b hb

theorem p521_decompress (b : List U8) : P521.decompress b = decompress p521 b521 66 b := by
  rcases b with _ | ⟨t, xs⟩ <;> rfl

/-- `P521.decompress` is `octets_to_point_comp`. -/
theorem p521_decompress_eq (b : List U8) :
    (P521.decompress b).map some = octetsToPointComp P521_p P521_a P521_b (octets b) := by
  obtain ⟨hp, -, ha, hb, -⟩ := p521_eq
  rw [hp, ha, hb, octetsToPointComp_eq afp.p521_octets (by simp [p521]) p521_noRoot, p521_decompress]

theorem p521_sec1Outcome {α : Type} (b : List U8) (good : nist.Point → α → Prop) (r) :
    P521.sec1Outcome b good r ↔ sec1Outcome p521 b521 66 b good r := by
  rcases b with _ | ⟨t, rest⟩
  · exact Iff.rfl
  simp only [P521.sec1Outcome, sec1Outcome, p521_decompress]
  refine Iff.of_eq (ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl)
  cases decompress p521 b521 66 (t :: rest) <;> rfl

/-- `P521.sec1Outcome` accepts the keys `octets_to_point` finds a finite point
in, with `good` of the point. -/
theorem p521_sec1Outcome_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P521.sec1Outcome b good (.Ok a) ↔ ∃ P, Loads P521_p P521_b b P ∧ good (some P) a := by
  rw [p521_eq.1, p521_eq.2.2.2.1, p521_sec1Outcome]
  exact sec1Outcome_ok afp.p521_octets (by decide) (by simp [p521]) p521_noRoot b good a

theorem p521_sec1Outcome_err {α : Type} (b : List U8) (good : nist.Point → α → Prop) :
    (∃ e, P521.sec1Outcome b good (.Err e)) ↔ ¬ ∃ P, Loads P521_p P521_b b P := by
  simp only [p521_eq.1, p521_eq.2.2.2.1, p521_sec1Outcome]
  exact sec1Outcome_err afp.p521_octets (by decide) (by simp [p521]) p521_noRoot b good

/-- `p521Agreement` gives the 66 bytes of `ECDHprim`'s field element, for
every peer's point on the curve. `p521_x962_agreement_ok` and
`p521Agreement_loads` say the same of the peer's bytes. -/
theorem p521Agreement_ok (k : ℕ) {P : nist.Point} (hP : p521OnCurve P) (r : high.agreement.Secret) :
    p521Agreement k P (.Ok r) ↔ ∃ s, r = .P521 s ∧ ecdhPrim P521_p P521_a k P = some (beNat s.val) := by
  rw [p521_eq.1, p521_eq.2.2.1]
  exact agreement_ok p521_exists_fromM .P521 (·.val) k hP r

theorem p521Agreement_err (k : ℕ) {P : nist.Point} (hP : p521OnCurve P) :
    (∃ e, p521Agreement k P (.Err e)) ↔ ¬ ∃ z, ecdhPrim P521_p P521_a k P = some z := by
  rw [p521_eq.1, p521_eq.2.2.1]
  exact agreement_err p521_exists_fromM .P521 (·.val) k hP

/-- `P521.x962Outcome`'s point of the peer's bytes, then `p521Agreement`: the
66 bytes of `ECDHprim`'s field element for the point
`octets_to_point_nocomp` finds in them. -/
theorem p521_x962_agreement_ok (k : ℕ) (peer : List U8) (r : high.agreement.Secret) :
    (∃ P, P521.x962Outcome peer (fun P : nist.Point => P = some (p521Coords peer)) (.Ok P) ∧ p521Agreement k P (.Ok r)) ↔
      ∃ s, r = .P521 s ∧ Shared P521_p P521_b k peer (beNat s.val) := by
  rw [p521_eq.1, p521_eq.2.2.2.1]
  exact x962_agreement_ok afp.p521_octets p521_exists_fromM .P521 (·.val) k peer r

theorem p521_x962_agreement_err (k : ℕ) (peer : List U8) :
    ((∃ e, P521.x962Outcome peer (fun P : nist.Point => P = some (p521Coords peer)) (.Err e)) ∨
        ∃ P, P521.x962Outcome peer (fun P : nist.Point => P = some (p521Coords peer)) (.Ok P) ∧
          ∃ e, p521Agreement k P (.Err e)) ↔
      ¬ ∃ z, Shared P521_p P521_b k peer z := by
  rw [p521_eq.1, p521_eq.2.2.2.1]
  exact x962_agreement_err afp.p521_octets p521_exists_fromM .P521 (·.val) k peer

/-- On bytes with the uncompressed tag, `SharedLoads` is `Shared`. -/
theorem p521_shared_iff_loads (k : ℕ) (b : List U8) (z : ℕ) :
    Shared P521_p P521_b k b z ↔ b.head? = some 4#u8 ∧ SharedLoads P521_p P521_b k b z := by
  rw [p521_eq.1, p521_eq.2.2.2.1]
  exact shared_iff_loads afp.p521_octets (by decide) (by simp [p521]) p521_noRoot k b z

/-- `p521Agreement` with the point the peer's bytes hold, in any encoding: a
secret is `ECDHprim`'s for those bytes, and an error means there is none. -/
theorem p521Agreement_loads (k : ℕ) {peer : List U8} {P : ℕ × ℕ} (hP : Loads P521_p P521_b peer P)
    (hon : p521OnCurve (some P)) {r : core.result.Result high.agreement.Secret error.Error}
    (h : p521Agreement k (some P) r) :
    (∀ secret, r = .Ok secret → ∃ s, secret = .P521 s ∧ SharedLoads P521_p P521_b k peer (beNat s.val)) ∧
      ((∃ e, r = .Err e) ↔ ¬ ∃ z, SharedLoads P521_p P521_b k peer z) := by
  rw [p521_eq.1, p521_eq.2.2.2.1] at hP ⊢
  exact agreement_loads afp.p521_octets (by decide) (by simp [p521]) p521_noRoot p521_exists_fromM .P521 (·.val) k
    hP hon h

/-- With any hash of at most 65 bytes, as every one rind has is. -/
theorem p521_digestE_eq (H : List Byte → List Byte) (msg : List U8) (hl : (H (bv msg)).length ≤ 65) :
    digestE H 66 n521 msg = ecdsaComputeE P521_n (hashOf fun M => ofBv (H (bv M))) (octets msg) % P521_n := by
  rw [p521_eq.2.1]
  exact digestE_eq H msg (.inr ⟨by omega, by rw [n521_bits]; omega⟩)

/-- `sha512E` is `ECDSA_compute_e` with SHA-512, mod `n`. -/
theorem sha512E_eq (msg : List U8) :
    sha512E msg = ecdsaComputeE P521_n (hashOf sha512) (octets msg) % P521_n := by
  have hl : (sha512 msg).length = 64 := sha512Words_length sha512Iv rfl msg
  rw [p521_eq.2.1, ecdsaComputeE_eq (hashOf_octets _ msg) (k := 66) (.inr ⟨by omega, by rw [n521_bits]; omega⟩),
    List.take_of_length_le (by omega), sha512E]

end rind.x86_64.NistAfp
