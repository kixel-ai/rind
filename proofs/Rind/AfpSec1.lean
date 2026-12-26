-- Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
-- Copyright (c) 2004, contributing authors
--   (here A Whitley and Stefan Berghofer)
-- SPDX-License-Identifier: BSD-3-Clause

module
public import Rind.NistOrder
public import Rind.P384Multiples
public import Rind.P521Multiples
public import Rind.Bytes
@[expose] public section

/-!
# SEC 1 from the Archive of Formal Proofs: point encodings, ECDH and ECDSA

A transliteration of the definitions rind's P-384 and P-521 theorems need from
the Archive of Formal Proofs' translation of SEC 1 v2.0 to Isabelle/HOL,
`thys/Crypto_Standards/SEC1v2_0.thy` at
https://github.com/isabelle-prover/mirror-afp-devel/blob/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys/Crypto_Standards/SEC1v2_0.thy,
with its number and curve definitions from `Words.thy`, `More_Residues.thy` and
`FIPS186_4_Curves.thy` beside it, and from
https://github.com/isabelle-prover/mirror-afp-devel/blob/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys/Elliptic_Curves_Group_Law/Elliptic_Locale.thy.

Each definition here keeps its name and its steps. The locale's `p`, `a`, `b`,
`n` and `G` are arguments. A coordinate is an `int` there, but always one made
from a natural number, so here it is a `Nat`. The locale's ring `R`, the
integers mod `p`, is `ZMod p`, and its carrier the numbers below `p`. `hd []`,
which Isabelle leaves unspecified, is 0, and no accepted encoding is empty. The
theories state both curves' primes as axioms, where rind proves them.
-/

namespace rind.spec.afp

/-! ## `Words.thy` -/

/-- `octets`: each a number, `octets_valid` if all are below 256. -/
abbrev Octets := List Nat

/-- `nat_to_words_rec`. -/
def natToWordsRec (w n : Nat) (nl : List Nat) : List Nat :=
  if hw : w = 0 then nl
  else if hn : n = 0 then nl
  else natToWordsRec w (n / 2 ^ w) (n % 2 ^ w :: nl)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow hw)

/-- `nat_to_words`, and at 8 `nat_to_octets`. -/
def natToWords (w n : Nat) : List Nat := natToWordsRec w n []

/-- `nat_to_words_len`, at 8 `nat_to_octets_len`, and at 1 `nat_to_bits_len`. -/
def natToWordsLen (w n len : Nat) : List Nat :=
  let l := (natToWords w n).length
  List.replicate (len - l) 0 ++ natToWords w n

/-- `word_length`, at 8 `octet_length`, and at 1 `bit_length`. -/
def wordLength (w n : Nat) : Nat := (natToWords w n).length

/-- `words_to_nat`, at 8 `octets_to_nat`, and at 1 `bits_to_nat`. -/
def wordsToNat (w : Nat) (ws : List Nat) : Nat := ws.foldl (fun b a => 2 ^ w * b + a) 0

/-- `words_valid`, and at 8 `octets_valid`. -/
def wordsValid (w : Nat) (ws : List Nat) : Prop := ∀ b ∈ ws, b < 2 ^ w

/-- `octets_to_bits_len`. -/
def octetsToBitsLen (os : Octets) : List Nat :=
  let l := 8 * os.length
  natToWordsLen 1 (wordsToNat 8 os) l

/-! ## `More_Residues.thy` -/

/-- `inv_mod`. -/
def invMod (p x : Nat) : Nat := x ^ (p - 2) % p

/-- `QuadRes'`. -/
def QuadRes' (p a : Nat) : Prop := ∃ y, y < p ∧ y ^ 2 ≡ a [MOD p]

/-- `some_root_nat`: `SOME` is Hilbert's choice. -/
noncomputable def someRootNat (p a : Nat) : Nat := Classical.epsilon fun b => b < p ∧ b ^ 2 ≡ a [MOD p]

/-! ## `Elliptic_Locale.thy` -/

/-- `on_curve`. -/
def onCurve (p a b : Nat) : nist.Point → Prop
  | none => True
  | some (x, y) => x < p ∧ y < p ∧ (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + a * x + b

/-- `add`; `⊘` is the product with the ring's inverse. -/
noncomputable def add (p a : Nat) : nist.Point → nist.Point → nist.Point
  | none, P2 => P2
  | P1, none => P1
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if (y1 : ZMod p) = -y2 then none
      else
        let l : ZMod p := (3 * (x1 : ZMod p) ^ 2 + a) * (2 * (y1 : ZMod p))⁻¹
        let x3 := l ^ 2 - 2 * x1
        some (x3.val, (-y1 - l * (x3 - x1)).val)
    else
      let l : ZMod p := ((y2 : ZMod p) - y1) * ((x2 : ZMod p) - x1)⁻¹
      let x3 := l ^ 2 - x1 - x2
      some (x3.val, (-y1 - l * (x3 - x1)).val)

/-- `point_mult`. -/
noncomputable def pointMult (p a : Nat) : Nat → nist.Point → nist.Point
  | 0, _ => none
  | n + 1, P => add p a P (pointMult p a n P)

/-! ## `SEC1v2_0.thy`, 2.3 -/

/-- `point_to_octets_nocomp`. -/
def pointToOctetsNocomp (p x y : Nat) : Octets :=
  let l := wordLength 8 p
  let X := natToWordsLen 8 x l
  let Y := natToWordsLen 8 y l
  4 :: X ++ Y

/-- `point_to_octets_comp`. -/
def pointToOctetsComp (p x y : Nat) : Octets :=
  let l := wordLength 8 p
  let X := natToWordsLen 8 x l
  let Y := [2 + y % 2]
  Y ++ X

/-- `point_to_octets`. -/
def pointToOctets (p : Nat) (P : nist.Point) (Compress : Bool) : Octets :=
  match P with
  | none => [0]
  | some (x, y) => if Compress then pointToOctetsComp p x y else pointToOctetsNocomp p x y

/-- `octets_to_point_nocomp_validInput`. -/
def octetsToPointNocompValidInput (p a b : Nat) (M : Octets) : Prop :=
  let W := M.headD 0
  let M' := M.drop 1
  let l := wordLength 8 p
  let X := M'.take l
  let x := wordsToNat 8 X
  let Y := M'.drop l
  let y := wordsToNat 8 Y
  let P := some (x, y)
  wordsValid 8 M ∧ W = 4 ∧ onCurve p a b P ∧ M.length = 2 * l + 1

open Classical in
/-- `octets_to_point_nocomp`. -/
noncomputable def octetsToPointNocomp (p a b : Nat) (M : Octets) : Option nist.Point :=
  let M' := M.drop 1
  let l := wordLength 8 p
  let X := M'.take l
  let x := wordsToNat 8 X
  let Y := M'.drop l
  let y := wordsToNat 8 Y
  let P := some (x, y)
  if octetsToPointNocompValidInput p a b M then some P else none

/-- `octets_to_point_comp_validInput`. -/
def octetsToPointCompValidInput (p a b : Nat) (M : Octets) : Prop :=
  let Y := M.headD 0
  let T := Y = 2 ∨ Y = 3
  let l := wordLength 8 p
  let X := M.drop 1
  let x := wordsToNat 8 X
  let α := (x ^ 3 + a * x + b) % p
  wordsValid 8 M ∧ x < p ∧ T ∧ (α = 0 → Y = 2) ∧ QuadRes' p α ∧ M.length = l + 1

open Classical in
/-- `octets_to_point_comp`. -/
noncomputable def octetsToPointComp (p a b : Nat) (M : Octets) : Option nist.Point :=
  let Y := M.headD 0
  let y := Y - 2
  let X := M.drop 1
  let x := wordsToNat 8 X
  let α := (x ^ 3 + a * x + b) % p
  let β := someRootNat p α
  let y' := if β % 2 = y then β else p - β
  let P := some (x, y')
  if octetsToPointCompValidInput p a b M then some P else none

/-- `octets_to_point`. -/
noncomputable def octetsToPoint (p a b : Nat) (M : Octets) : Option nist.Point :=
  let lp := wordLength 8 p
  let lM := M.length
  if M = [0] then some none
  else if lM = lp + 1 then octetsToPointComp p a b M
  else if lM = 2 * lp + 1 then octetsToPointNocomp p a b M
  else none

/-! ## `SEC1v2_0.thy`, 3.2 and 3.3 -/

/-- `ECprivateKeyValid`. -/
def ecPrivateKeyValid (n d : Nat) : Prop := 0 < d ∧ d < n

/-- `ECkeyGen`. -/
noncomputable def ecKeyGen (p a : Nat) (G : nist.Point) (d : Nat) : nist.Point := pointMult p a d G

/-- `ECDHprim`. -/
noncomputable def ecdhPrim (p a dU : Nat) (QV : nist.Point) : Option Nat :=
  let P := pointMult p a dU QV
  match P with
  | none => none
  | some (xP, _) => some xP

/-! ## `SEC1v2_0.thy`, 4.1 -/

/-- `ECDSA_compute_e`. -/
def ecdsaComputeE (n : Nat) (Hash : Octets → Octets) (M : Octets) : Nat :=
  let H := Hash M
  let Hbar := octetsToBitsLen H
  let x := wordLength 1 n
  let Ebar := Hbar.take x
  wordsToNat 1 Ebar

/-- `ECDSA_Sign_e`. -/
def ecdsaSignE (n dU e k : Nat) (P : nist.Point) : Option (Nat × Nat) :=
  match P with
  | none => none
  | some (xP, _) =>
    let r := xP % n
    let kinv := invMod n k
    let s := kinv * (e + r * dU) % n
    if r = 0 then none else if s = 0 then none else some (r, s)

/-- `ECDSA_Verify_e`. -/
def ecdsaVerifyE (p a n : Nat) (G QU : nist.Point) (e : Nat) (S : Nat × Nat) : Prop :=
  let r := S.1
  let s := S.2
  let sinv := invMod n s
  let u1 := e * sinv % n
  let u2 := r * sinv % n
  let P := add p a (pointMult p a u1 G) (pointMult p a u2 QU)
  match P with
  | none => False
  | some (x, _) => 0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ x % n = r

/-! ## `FIPS186_4_Curves.thy` -/

/-- `P384_p`. -/
def P384_p : Nat :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

/-- `P384_n`. -/
def P384_n : Nat :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

/-- `P384_a`. -/
def P384_a : Nat := P384_p - 3

/-- `P384_b`. -/
def P384_b : Nat :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

/-- `P384_G`, of `P384_Gx` and `P384_Gy`. -/
def P384_G : nist.Point := some (
  0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
  0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)

/-- `P521_p`. -/
def P521_p : Nat :=
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151

/-- `P521_n`. -/
def P521_n : Nat :=
  6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

/-- `P521_a`. -/
def P521_a : Nat := P521_p - 3

/-- `P521_b`. -/
def P521_b : Nat :=
  0x051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- `P521_G`, of `P521_Gx` and `P521_Gy`. -/
def P521_G : nist.Point := some (
  0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
  0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650)

/-- The theories' P-384 is the one `Rind.Nist` states its group over. -/
theorem p384_eq : P384_p = p384 ∧ P384_n = n384 ∧ P384_a = p384 - 3 ∧ P384_b = b384 ∧ P384_G = p384G := by
  simp only [P384_p, P384_n, P384_a, P384_b, P384_G, p384, n384, b384, p384G]; decide

/-- The theories' P-521 is the one `Rind.Nist` states its group over. -/
theorem p521_eq : P521_p = p521 ∧ P521_n = n521 ∧ P521_a = p521 - 3 ∧ P521_b = b521 ∧ P521_G = p521G := by
  simp only [P521_p, P521_n, P521_a, P521_b, P521_G, p521, n521, b521, p521G]; decide

/-! ## Words are digits -/

theorem natToWordsRec_eq {w : Nat} (hw : w ≠ 0) (n : Nat) (nl : List Nat) :
    natToWordsRec w n nl = (Nat.digits (2 ^ w) n).reverse ++ nl := by
  induction n using Nat.strong_induction_on generalizing nl with
  | _ n ih =>
    unfold natToWordsRec
    by_cases hn : n = 0
    · simp [hw, hn]
    · have h1 := Nat.one_lt_two_pow hw
      rw [dite_eq_right hw, dite_eq_right hn, ih _ (Nat.div_lt_self (by omega) h1),
        Nat.digits_def' h1 (by omega : 0 < n)]
      simp

theorem natToWords_eq {w : Nat} (hw : w ≠ 0) (n : Nat) : natToWords w n = (Nat.digits (2 ^ w) n).reverse := by
  rw [natToWords, natToWordsRec_eq hw, List.append_nil]

theorem wordsToNat_snoc (w : Nat) (ws : List Nat) (a : Nat) :
    wordsToNat w (ws ++ [a]) = 2 ^ w * wordsToNat w ws + a := by
  simp [wordsToNat]

theorem wordsToNat_eq (w : Nat) (ws : List Nat) : wordsToNat w ws = Nat.ofDigits (2 ^ w) ws.reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws a ih =>
    rw [wordsToNat_snoc, ih, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, Nat.add_comm]

theorem wordLength_eq {w n k : Nat} (hw : w ≠ 0) (h1 : (2 ^ w) ^ k ≤ n) (h2 : n < (2 ^ w) ^ (k + 1)) :
    wordLength w n = k + 1 := by
  have hb := Nat.one_lt_two_pow hw
  rw [wordLength, natToWords_eq hw, List.length_reverse]
  exact le_antisymm ((Nat.digits_length_le_iff hb n).mpr h2) ((Nat.lt_digits_length_iff hb n).mpr h1)

theorem natToWordsLen_length {w n len : Nat} (hw : w ≠ 0) (h : n < (2 ^ w) ^ len) :
    (natToWordsLen w n len).length = len := by
  have := (Nat.digits_length_le_iff (Nat.one_lt_two_pow hw) n).mpr h
  simp only [natToWordsLen, natToWords_eq hw, List.length_append, List.length_replicate, List.length_reverse]
  omega

theorem wordsToNat_natToWordsLen {w : Nat} (hw : w ≠ 0) (n len : Nat) :
    wordsToNat w (natToWordsLen w n len) = n := by
  simp only [natToWordsLen, natToWords_eq hw, wordsToNat_eq, List.reverse_append, List.reverse_reverse,
    List.reverse_replicate, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

theorem natToWordsLen_valid {w : Nat} (hw : w ≠ 0) (n len : Nat) : wordsValid w (natToWordsLen w n len) := by
  intro b hb
  simp only [natToWordsLen, natToWords_eq hw, List.mem_append, List.mem_replicate, List.mem_reverse] at hb
  rcases hb with ⟨-, rfl⟩ | hb
  · positivity
  · exact Nat.digits_lt_base (Nat.one_lt_two_pow hw) hb

/-- Two strings of as many words, each in its range, that are one number are
one string. -/
theorem wordsToNat_inj {w : Nat} (hw : w ≠ 0) {xs ys : List Nat} (hl : xs.length = ys.length)
    (hx : wordsValid w xs) (hy : wordsValid w ys) (h : wordsToNat w xs = wordsToNat w ys) : xs = ys := by
  rw [wordsToNat_eq, wordsToNat_eq] at h
  exact List.reverse_injective (Nat.ofDigits_inj_of_len_eq (Nat.one_lt_two_pow hw) (by simpa using hl)
    (fun d hd => hx d (List.mem_reverse.mp hd)) (fun d hd => hy d (List.mem_reverse.mp hd)) h)

theorem natToWordsLen_eq_iff {w n len : Nat} (hw : w ≠ 0) (h : n < (2 ^ w) ^ len) {xs : List Nat}
    (hx : wordsValid w xs) : xs = natToWordsLen w n len ↔ xs.length = len ∧ wordsToNat w xs = n := by
  constructor
  · rintro rfl
    exact ⟨natToWordsLen_length hw h, wordsToNat_natToWordsLen hw n len⟩
  · rintro ⟨hl, hn⟩
    exact wordsToNat_inj hw (hl.trans (natToWordsLen_length hw h).symm) hx (natToWordsLen_valid hw n len)
      (hn.trans (wordsToNat_natToWordsLen hw n len).symm)

/-- The leading `x` words of a string are its number without the rest. -/
theorem wordsToNat_take {w : Nat} (hw : w ≠ 0) {ws : List Nat} (hv : wordsValid w ws) (x : Nat) :
    wordsToNat w (ws.take x) = wordsToNat w ws / (2 ^ w) ^ (ws.length - x) := by
  have hs : wordsToNat w ws =
      wordsToNat w (ws.drop x) + (2 ^ w) ^ (ws.length - x) * wordsToNat w (ws.take x) := by
    conv_lhs => rw [← List.take_append_drop x ws]
    rw [wordsToNat_eq, List.reverse_append, Nat.ofDigits_append, List.length_reverse, List.length_drop,
      ← wordsToNat_eq, ← wordsToNat_eq]
  have hd : wordsToNat w (ws.drop x) < (2 ^ w) ^ (ws.length - x) := by
    rw [wordsToNat_eq]
    have := Nat.ofDigits_lt_base_pow_length (Nat.one_lt_two_pow hw)
      (l := (ws.drop x).reverse) fun b hb => hv b (List.mem_of_mem_drop (List.mem_reverse.mp hb))
    simpa using this
  rw [hs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hd, Nat.zero_add]

/-! ## Octets are bytes -/

open Aeneas.Std (U8)

/-- Bytes as octets. -/
def octets (b : List U8) : Octets := b.map (·.val)

theorem octets_valid (b : List U8) : wordsValid 8 (octets b) := by
  intro x hx
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
  exact u.hBounds

theorem octets_length (b : List U8) : (octets b).length = b.length := by simp [octets]

theorem octets_injective : Function.Injective octets :=
  List.map_injective_iff.2 fun _ _ h => Aeneas.Std.UScalar.eq_of_val_eq h

theorem octets_take (b : List U8) (k : Nat) : (octets b).take k = octets (b.take k) := by
  simp [octets, List.map_take]

theorem octets_drop (b : List U8) (k : Nat) : (octets b).drop k = octets (b.drop k) := by
  simp [octets, List.map_drop]

/-- `octets_to_nat` reads bytes big-endian. -/
theorem wordsToNat_octets (b : List U8) : wordsToNat 8 (octets b) = beNat b := by
  rw [wordsToNat_eq, octets, ← List.map_reverse]; rfl

theorem beNat_take (b : List U8) (k : Nat) : beNat (b.take k) = beNat b / 256 ^ (b.length - k) := by
  rw [← wordsToNat_octets, ← octets_take, wordsToNat_take (by decide) (octets_valid b), wordsToNat_octets,
    octets_length]
  rfl

/-- `nat_to_octets_len`, of a number that fits. -/
theorem octets_eq_natToWordsLen_iff {n len : Nat} (h : n < 256 ^ len) (b : List U8) :
    octets b = natToWordsLen 8 n len ↔ b.length = len ∧ beNat b = n := by
  rw [natToWordsLen_eq_iff (by decide) h (octets_valid b), octets_length, wordsToNat_octets]

/-! ## Digests -/

/-- `ECDSA_compute_e` of the bytes `D` a hash gives: its first `k`, where `k`
bytes are as long as the order, or where they and the order's bits hold all
of `D`. -/
theorem ecdsaComputeE_eq {n k : Nat} {Hash : Octets → Octets} {M : Octets} {D : List U8} (hD : Hash M = octets D)
    (h : 8 * k = wordLength 1 n ∨ D.length ≤ k ∧ 8 * D.length ≤ wordLength 1 n) :
    ecdsaComputeE n Hash M = beNat (D.take k) := by
  have hlt : beNat D < (2 ^ 1) ^ (8 * D.length) := by
    have := beNat_lt D
    rwa [pow_one, pow_mul]
  have hb : (octetsToBitsLen (octets D)).length = 8 * D.length := by
    rw [octetsToBitsLen, octets_length, wordsToNat_octets, natToWordsLen_length one_ne_zero hlt]
  have hn : wordsToNat 1 (octetsToBitsLen (octets D)) = beNat D := by
    rw [octetsToBitsLen, wordsToNat_natToWordsLen one_ne_zero, wordsToNat_octets]
  have hv : wordsValid 1 (octetsToBitsLen (octets D)) := natToWordsLen_valid one_ne_zero _ _
  simp only [ecdsaComputeE, hD]
  rw [wordsToNat_take one_ne_zero hv, hn, hb, beNat_take, pow_one]
  rcases h with h | ⟨h1, h2⟩
  · rw [← h, ← Nat.mul_sub, pow_mul]; rfl
  · rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, pow_zero, pow_zero]

/-! ## Point encodings

Each is over a curve whose `p` is `l` bytes long. -/

/-- The coordinates an uncompressed point of `l`-byte numbers names. -/
def coords (l : Nat) (b : List U8) : Nat × Nat := (beNat (b.slice 1 (l + 1)), beNat (b.slice (l + 1) (2 * l + 1)))

theorem coords_cons {l : Nat} {t : U8} {xy : List U8} (hl : xy.length = 2 * l) :
    coords l (t :: xy) = (beNat (xy.take l), beNat (xy.drop l)) := by
  have h : (xy.drop l).take (2 * l - l) = xy.drop l := List.take_of_length_le (by simp; omega)
  simp only [coords, List.slice, List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel,
    show 2 * l + 1 - (l + 1) = 2 * l - l by omega, h]

theorem headD_octets (t : U8) (xs : List U8) : (octets (t :: xs)).headD 0 = t.val := rfl

section Curve

variable {p : ℕ}

/-- `point_to_octets`, uncompressed: a tag of 4 and the coordinates. -/
theorem octets_eq_pointToOctets_iff {l x y : ℕ} (hl : wordLength 8 p = l) (hx : x < 256 ^ l) (hy : y < 256 ^ l)
    (b : List U8) : octets b = pointToOctets p (some (x, y)) false ↔
      b.length = 2 * l + 1 ∧ b.head? = some 4#u8 ∧ coords l b = (x, y) := by
  have hX : (natToWordsLen 8 x l).length = l := natToWordsLen_length (by decide) hx
  have hY : (natToWordsLen 8 y l).length = l := natToWordsLen_length (by decide) hy
  have h4 (t : U8) : t.val = 4 ↔ t = 4#u8 := ⟨fun h => Aeneas.Std.UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  simp only [pointToOctets, pointToOctetsNocomp, hl, Bool.false_eq_true, ↓reduceIte]
  rcases b with _ | ⟨t, xy⟩
  · simp [octets]
  have ho : octets (t :: xy) = t.val :: octets xy := rfl
  rw [ho, List.cons_append, List.cons.injEq, h4]
  have hs : octets xy = natToWordsLen 8 x l ++ natToWordsLen 8 y l ↔
      xy.length = 2 * l ∧ octets (xy.take l) = natToWordsLen 8 x l ∧
        octets (xy.drop l) = natToWordsLen 8 y l := by
    rw [← octets_take, ← octets_drop]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [← octets_length, h, List.length_append, hX, hY]; omega
      · rw [h, List.take_append_of_le_length hX.ge, List.take_of_length_le hX.le]
      · rw [h, List.drop_append_of_le_length hX.ge, List.drop_of_length_le hX.le, List.nil_append]
    · rintro ⟨-, h1, h2⟩
      rw [← h1, ← h2, List.take_append_drop]
  rw [hs, octets_eq_natToWordsLen_iff hx, octets_eq_natToWordsLen_iff hy]
  simp only [List.length_cons, List.head?_cons, Option.some.injEq, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨h1, h2, ⟨-, h3⟩, -, h5⟩
    exact ⟨h2, h1, by rw [coords_cons h2, h3, h5]⟩
  · rintro ⟨h1, h2, h3⟩
    rw [coords_cons h1, Prod.mk.injEq] at h3
    exact ⟨h2, h1, ⟨by simp; omega, h3.1⟩, by simp; omega, h3.2⟩

/-- `point_to_octets`, compressed, of the point `b` encodes uncompressed. -/
theorem octets_compress {l : ℕ} (hl : wordLength 8 p = l) (hl0 : 0 < l) (b : List U8) (hb : b.length = 2 * l + 1) :
    octets ((2#u8 ||| (b.getLastD 0#u8 &&& 1#u8)) :: b.slice 1 (l + 1)) =
      pointToOctets p (some (coords l b)) true := by
  obtain ⟨t, xy, rfl⟩ : ∃ t xy, b = t :: xy := by
    cases b with
    | nil => simp at hb
    | cons t xy => exact ⟨t, xy, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
  obtain ⟨ys, y, rfl⟩ : ∃ ys y, xy = ys ++ [y] := by
    rcases List.eq_nil_or_concat xy with rfl | ⟨ys, y, rfl⟩
    · simp at hb; omega
    · exact ⟨ys, y, by simp⟩
  have hlast : (t :: (ys ++ [y])).getLastD 0#u8 = y := by
    rw [← List.cons_append, List.getLastD_concat]
  have hy : beNat ((ys ++ [y]).drop l) % 2 = y.val % 2 := by
    simp only [List.length_append, List.length_singleton] at hb
    have h1 : beNat [y] = y.val := by simp [beNat, leNat]
    rw [List.drop_append_of_le_length (by omega), beNat_append, h1, List.length_singleton]
    omega
  have hv : ∀ v : BitVec 8, (2#8 ||| (v &&& 1#8)).toNat = 2 + v.toNat % 2 := by decide
  have hx : octets ((ys ++ [y]).take l) = natToWordsLen 8 (beNat ((ys ++ [y]).take l)) l := by
    have h1 : ((ys ++ [y]).take l).length = l := by rw [List.length_take]; omega
    refine (octets_eq_natToWordsLen_iff ?_ _).mpr ⟨h1, rfl⟩
    have := beNat_lt ((ys ++ [y]).take l)
    rwa [h1] at this
  rw [hlast, coords_cons hb]
  simp only [pointToOctets, pointToOctetsComp, hl, ↓reduceIte, hy, List.singleton_append, ← hx, List.slice,
    List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel]
  exact congrArg₂ List.cons (hv y.bv) rfl

variable [Fact p.Prime]

/-- `on_curve` is `nist.OnCurve`. -/
theorem onCurve_iff {b : ℕ} (P : nist.Point) : onCurve p (p - 3) b P ↔ nist.OnCurve p b P := by
  match P with
  | none => exact Iff.rfl
  | some (x, y) =>
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff' (y ^ 2)]
    push_cast
    rfl

/-- `octets_to_point_nocomp`: the coordinates after a tag of 4, if they are a
point of the curve. -/
theorem octetsToPointNocomp_eq {c l : ℕ} (hl : wordLength 8 p = l) (b : List U8) :
    octetsToPointNocomp p (p - 3) c (octets b) =
      if b.length = 2 * l + 1 ∧ b.head? = some 4#u8 ∧ nist.OnCurve p c (some (coords l b)) then
        some (some (coords l b))
      else none := by
  rcases b with _ | ⟨t, xy⟩
  · simp [octetsToPointNocomp, octetsToPointNocompValidInput, octets]
  by_cases hb : xy.length = 2 * l
  swap
  · rw [ite_eq_right (by simp [hb]), octetsToPointNocomp, ite_eq_right]
    rintro ⟨-, -, -, h⟩
    rw [octets_length, List.length_cons, hl] at h
    omega
  have h4 : t.val = 4 ↔ t = 4#u8 := ⟨fun h => Aeneas.Std.UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  have hd : (octets (t :: xy)).drop 1 = octets xy := rfl
  simp only [octetsToPointNocomp, octetsToPointNocompValidInput, hl, hd, headD_octets, octets_take, octets_drop,
    wordsToNat_octets, onCurve_iff, octets_length, coords_cons hb, List.length_cons, hb, List.head?_cons,
    Option.some.injEq, h4, octets_valid, true_and, and_true]

/-- The point a compressed key names, computed: `p` is 3 mod 4, so its y is
the right side to the (p + 1)/4, or that negated, if the right side has a
root. -/
def decompress (p c l : ℕ) : List U8 → Option (Nat × Nat)
  | [] => none
  | tag :: xs =>
    if xs.length = l ∧ (tag.val = 2 ∨ tag.val = 3) ∧ beNat xs < p then
      let x : ZMod p := beNat xs
      let rhs := x ^ 3 - 3 * x + c
      let y := rhs ^ ((p + 1) / 4)
      if y ^ 2 = rhs then some (x.val, (if y.val % 2 = tag.val % 2 then y else -y).val)
      else none
    else none

/-- A square's root by its (p + 1)/4th power. -/
theorem isRoot_iff (hp4 : p % 4 = 3) {α : ℕ} {rhs : ZMod p} (hα : (α : ZMod p) = rhs) :
    QuadRes' p α ↔ (rhs ^ ((p + 1) / 4)) ^ 2 = rhs := by
  constructor
  · rintro ⟨s, -, hs⟩
    have hs : (s : ZMod p) ^ 2 = rhs := by
      rw [← hα, ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs, Nat.cast_pow]
    rw [← hs, ← pow_mul, ← pow_mul, show 2 * ((p + 1) / 4 * 2) = p + 1 by omega, pow_succ, ZMod.pow_card, sq]
  · intro h
    refine ⟨(rhs ^ ((p + 1) / 4)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id', id, h, hα]

/-- The root of a given parity is one number, whichever root is taken first. -/
theorem root_parity (hp2 : p % 2 = 1) {β t : ℕ} {y : ZMod p} (hβ : β < p) (hy0 : y ≠ 0)
    (h : (β : ZMod p) ^ 2 = y ^ 2) (ht : t = 2 ∨ t = 3) :
    (if β % 2 = t - 2 then β else p - β) = (if y.val % 2 = t % 2 then y else -y).val := by
  have hyl := ZMod.val_lt y
  have hy1 : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 ((ZMod.val_eq_zero y).mp h)
  have hn : (-y).val = p - y.val := by
    rw [ZMod.neg_val, ite_eq_right hy0]
  have hβv : β = y.val ∨ β = p - y.val := by
    rw [← hn, ← ZMod.val_natCast_of_lt hβ]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp (congrArg _) (congrArg _)
  split_ifs <;> try rw [hn]
  all_goals omega

variable [Fact (3 < p)]

theorem natCast_a : ((p - 3 : ℕ) : ZMod p) = -3 := by
  rw [Nat.cast_sub nist.three_le, ZMod.natCast_self]; simp

/-- What `decompress` gives is on the curve. -/
theorem decompress_onCurve {c l : ℕ} {b : List U8} {P : ℕ × ℕ} (h : decompress p c l b = some P) :
    nist.OnCurve p c (some P) := by
  rcases b with _ | ⟨t, xs⟩
  · cases h
  rw [decompress] at h
  split at h
  swap
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc hq
  obtain rfl := Option.some.inj h
  refine (onCurve_iff _).mp ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id', id, id, natCast_a]
  split <;> simp only [neg_sq, hq] <;> ring

/-- `octets_to_point_comp` is `decompress`, on a curve with no point of order
2: the theory refuses a tag of 3 for such a point's y, which is 0. -/
theorem octetsToPointComp_eq {c l : ℕ} (hl : wordLength 8 p = l) (hp4 : p % 4 = 3) (hr : nist.noRoot p c = true)
    (b : List U8) :
    octetsToPointComp p (p - 3) c (octets b) = (decompress p c l b).map some := by
  rcases b with _ | ⟨t, xs⟩
  · simp [octetsToPointComp, octetsToPointCompValidInput, octets, decompress]
  have hd : (octets (t :: xs)).drop 1 = octets xs := rfl
  obtain ⟨α, hα⟩ : ∃ α, α = (beNat xs ^ 3 + (p - 3) * beNat xs + c) % p := ⟨_, rfl⟩
  obtain ⟨rhs, hrhs⟩ : ∃ rhs : ZMod p, rhs = (beNat xs : ZMod p) ^ 3 - 3 * (beNat xs : ZMod p) + c := ⟨_, rfl⟩
  have hαr : (α : ZMod p) = rhs := by
    rw [hα, hrhs, ZMod.natCast_mod]
    push_cast [natCast_a]
    ring
  have hr0 : rhs ≠ 0 := hrhs ▸ nist.no_root hr _
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hr0 (by rw [← hαr, Nat.cast_zero])
  simp only [octetsToPointComp, octetsToPointCompValidInput, hd, headD_octets, wordsToNat_octets, hl, ← hα, hα0,
    octets_valid, false_implies, true_and, octets_length, List.length_cons, Nat.add_right_cancel_iff,
    isRoot_iff hp4 hαr, decompress, ← hrhs]
  by_cases hc : xs.length = l ∧ (t.val = 2 ∨ t.val = 3) ∧ beNat xs < p
  swap
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.2.2.2, h.2.1, h.1⟩), Option.map_none]
  by_cases hq : (rhs ^ ((p + 1) / 4)) ^ 2 = rhs
  swap
  · rw [ite_eq_left hc, ite_eq_right hq, ite_eq_right (fun h => hq h.2.2.1), Option.map_none]
  rw [ite_eq_left hc, ite_eq_left hq, ite_eq_left ⟨hc.2.2, hc.2.1, hq, hc.1⟩, Option.map_some,
    ZMod.val_natCast_of_lt hc.2.2]
  obtain ⟨hβ, hβ2⟩ : someRootNat p α < p ∧ someRootNat p α ^ 2 ≡ α [MOD p] :=
    Classical.epsilon_spec (p := fun b => b < p ∧ b ^ 2 ≡ α [MOD p]) ((isRoot_iff hp4 hαr).mpr hq)
  have hβ3 : (someRootNat p α : ZMod p) ^ 2 = (rhs ^ ((p + 1) / 4)) ^ 2 := by
    rw [hq, ← hαr, ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hβ2, Nat.cast_pow]
  rw [root_parity (by omega) hβ (pow_ne_zero _ hr0) hβ3 hc.2.1]

/-- `octets_to_point` finds a finite point in `b` when `b` is that point's
uncompressed or compressed encoding. -/
theorem octetsToPoint_iff {c l : ℕ} (hl : wordLength 8 p = l) (hl0 : 0 < l) (hp4 : p % 4 = 3)
    (hr : nist.noRoot p c = true) (b : List U8) (P : ℕ × ℕ) :
    octetsToPoint p (p - 3) c (octets b) = some (some P) ↔
      (b.length = 2 * l + 1 ∧ b.head? = some 4#u8 ∧ nist.OnCurve p c (some (coords l b))) ∧ coords l b = P ∨
        decompress p c l b = some P := by
  have hd (h : decompress p c l b = some P) : b.length = l + 1 := by
    rcases b with _ | ⟨t, xs⟩
    · cases h
    · by_contra hn
      rw [decompress, ite_eq_right (fun h => hn (by simp [h.1]))] at h
      cases h
  simp only [octetsToPoint, hl, octets_length, octetsToPointComp_eq hl hp4 hr, octetsToPointNocomp_eq hl]
  by_cases h0 : octets b = [0]
  · have hb : b.length = 1 := by rw [← octets_length, h0]; rfl
    rw [ite_eq_left h0]
    refine iff_of_false (by simp) ?_
    rintro (h | h)
    · omega
    · have := hd h; omega
  rw [ite_eq_right h0]
  by_cases h1 : b.length = l + 1
  · rw [ite_eq_left h1, or_iff_right (by rintro ⟨h, -⟩; omega)]
    simp
  rw [ite_eq_right h1, or_iff_left (fun h => h1 (hd h))]
  by_cases h2 : b.length = 2 * l + 1
  · rw [ite_eq_left h2]
    split <;> simp_all
  · rw [ite_eq_right h2]
    simp [h2]

/-! ## The group law -/

/-- `add` is the group's sum, `nist.add`, of points on the curve. -/
theorem add_fromM {b : ℕ} (X Y : (nist.curve p b).Point) :
    add p (p - 3) (nist.fromM X) (nist.fromM Y) = nist.fromM (X + Y) := by
  rw [← nist.fromM_add]
  rcases X with _ | ⟨x1, y1, h1⟩ <;> rcases Y with _ | ⟨x2, y2, h2⟩
  · rfl
  · rfl
  · rfl
  simp only [nist.fromM, nist.add_val, nist.addF, add, (ZMod.val_injective p).eq_iff, ZMod.natCast_val,
    ZMod.cast_id', id, natCast_a]
  by_cases hx : x1 = x2
  · subst hx
    have hy := WeierstrassCurve.Affine.Y_eq_of_X_eq h1.1 h2.1 rfl
    rw [nist.negY_eq] at hy
    by_cases hn : y1 = -y2
    · have : ¬ (y1 = y2 ∧ y1 ≠ 0) := by
        rintro ⟨rfl, h0⟩
        exact h0 ((mul_eq_zero.mp (by linear_combination hn : (2 : ZMod p) * y1 = 0)).resolve_left
          nist.two_ne_zero')
      simp only [hn, ↓reduceIte] at this ⊢
      simp only [this, ↓reduceIte]
    · obtain rfl := hy.resolve_right hn
      have h0 : y1 ≠ 0 := by rintro rfl; exact hn neg_zero.symm
      simp only [hn, h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      congr 3; ring
  · simp only [hx, ↓reduceIte]
    congr 3 <;> ring

/-- `point_mult` is `group_pow`, on the curve. -/
theorem pointMult_fromM {b : ℕ} (X : (nist.curve p b).Point) (n : ℕ) :
    pointMult p (p - 3) n (nist.fromM X) = nist.fromM (n • X) := by
  induction n with
  | zero => simp [pointMult, nist.fromM]
  | succ n ih => rw [pointMult, ih, add_fromM, succ_nsmul']

theorem pointMult_eq {b : ℕ} {P : nist.Point} (hP : ∃ X : (nist.curve p b).Point, nist.fromM X = P) (n : ℕ) :
    pointMult p (p - 3) n P = nist.pow p P n := by
  obtain ⟨X, rfl⟩ := hP
  rw [pointMult_fromM, nist.pow_fromM]

/-! ## ECDSA -/

variable {n : ℕ} [Fact n.Prime]

omit [Fact p.Prime] [Fact (3 < p)] in
/-- `inv_mod` is the inverse, by Fermat's little theorem. -/
theorem invMod_cast (hn : 2 < n) (x : ℕ) : (invMod n x : ZMod n) = (x : ZMod n)⁻¹ := by
  rw [invMod, ZMod.natCast_mod, Nat.cast_pow]
  by_cases hx : (x : ZMod n) = 0
  · rw [hx, inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx

omit [Fact p.Prime] [Fact (3 < p)] in
theorem mul_invMod (hn : 2 < n) (a x : ℕ) : a * invMod n x % n = ((a : ZMod n) * (x : ZMod n)⁻¹).val := by
  rw [← invMod_cast hn, ← Nat.cast_mul, ZMod.val_natCast]

/-- `ECDSA_Sign_e`, with the ephemeral point the `k` it takes gives, is
`nist.ecdsaSign`, but refuses an r or s of 0. -/
theorem ecdsaSignE_iff {c : ℕ} (hn : 2 < n) {G : nist.Point} (hG : ∃ X : (nist.curve p c).Point, nist.fromM X = G)
    (d k e r s : ℕ) :
    ecdsaSignE n d e k (pointMult p (p - 3) k G) = some (r, s) ↔
      nist.ecdsaSign p n G d k e = some (r, s) ∧ r ≠ 0 ∧ s ≠ 0 := by
  simp only [pointMult_eq hG, nist.ecdsaSign]
  rcases nist.pow p G k with _ | ⟨x, y⟩
  · simp [ecdsaSignE]
  have hs : invMod n k * (e + x % n * d) % n = (((e + x % n * d : ℕ) : ZMod n) * (k : ZMod n)⁻¹).val := by
    rw [Nat.mul_comm, mul_invMod hn]
  simp only [ecdsaSignE, hs]
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq, false_iff]
    rintro ⟨⟨rfl, -⟩, h, -⟩; exact h h1
  · simp only [Option.some.injEq, Prod.mk.injEq, false_iff]
    rintro ⟨⟨-, rfl⟩, -, h⟩; exact h h2
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, h1, h2⟩
    · exact fun h => h.1

/-- `ECDSA_Verify_e` is `nist.ecdsaVerifies`. -/
theorem ecdsaVerifyE_iff {c : ℕ} (hn : 2 < n) {G Q : nist.Point}
    (hG : ∃ X : (nist.curve p c).Point, nist.fromM X = G) (hQ : ∃ X : (nist.curve p c).Point, nist.fromM X = Q)
    (e r s : ℕ) : ecdsaVerifyE p (p - 3) n G Q e (r, s) ↔ nist.ecdsaVerifies p n G Q e r s := by
  have ha (i j : ℕ) : add p (p - 3) (pointMult p (p - 3) i G) (pointMult p (p - 3) j Q) =
      nist.add p (nist.pow p G i) (nist.pow p Q j) := by
    obtain ⟨X, rfl⟩ := hG
    obtain ⟨Y, rfl⟩ := hQ
    rw [pointMult_fromM, pointMult_fromM, add_fromM, nist.pow_fromM, nist.pow_fromM, nist.fromM_add]
  simp only [ecdsaVerifyE, nist.ecdsaVerifies, mul_invMod hn, ha]
  rcases nist.add p (nist.pow p G _) (nist.pow p Q _) with _ | ⟨x, y⟩
  · simp
  · exact Iff.rfl

end Curve

/-! ## `Rind.Nist`'s ECDSA on P-384 and P-521 -/

/-- `ECDSA_Sign_e` on P-384 gives what `ecdsaP384Sign` does, when neither r
nor s is 0: exactly what the signing proofs show of every signature rind
returns. -/
theorem ecdsaP384Sign_iff (d k e r s : ℕ) :
    ecdsaSignE P384_n d e k (pointMult P384_p P384_a k P384_G) = some (r, s) ↔
      ecdsaP384Sign d k e = some (r, s) ∧ r ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p384_eq
  rw [hp, hn, ha, hG]
  exact ecdsaSignE_iff (by simp [n384]) (p384_exists_fromM _ p384OnCurve_G) d k e r s

/-- `ECDSA_Verify_e` on P-384 is `ecdsaP384Verifies`, for a key on the curve. -/
theorem ecdsaP384Verifies_iff {Q : nist.Point} (hQ : p384OnCurve Q) (e r s : ℕ) :
    ecdsaVerifyE P384_p P384_a P384_n P384_G Q e (r, s) ↔ ecdsaP384Verifies Q e r s := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p384_eq
  rw [hp, hn, ha, hG]
  exact ecdsaVerifyE_iff (by simp [n384]) (p384_exists_fromM _ p384OnCurve_G) (p384_exists_fromM _ hQ) e r s

/-- `ECDSA_Sign_e` on P-521 gives what `ecdsaP521Sign` does, when neither r
nor s is 0. -/
theorem ecdsaP521Sign_iff (d k e r s : ℕ) :
    ecdsaSignE P521_n d e k (pointMult P521_p P521_a k P521_G) = some (r, s) ↔
      ecdsaP521Sign d k e = some (r, s) ∧ r ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p521_eq
  rw [hp, hn, ha, hG]
  exact ecdsaSignE_iff (by simp [n521]) (p521_exists_fromM _ p521OnCurve_G) d k e r s

/-- `ECDSA_Verify_e` on P-521 is `ecdsaP521Verifies`, for a key on the curve. -/
theorem ecdsaP521Verifies_iff {Q : nist.Point} (hQ : p521OnCurve Q) (e r s : ℕ) :
    ecdsaVerifyE P521_p P521_a P521_n P521_G Q e (r, s) ↔ ecdsaP521Verifies Q e r s := by
  obtain ⟨hp, hn, ha, -, hG⟩ := p521_eq
  rw [hp, hn, ha, hG]
  exact ecdsaVerifyE_iff (by simp [n521]) (p521_exists_fromM _ p521OnCurve_G) (p521_exists_fromM _ hQ) e r s

/-! ## The curves' lengths -/

theorem p384_octets : wordLength 8 p384 = 48 :=
  wordLength_eq (by decide) (by simp [p384]) (by simp [p384])

theorem p521_octets : wordLength 8 p521 = 66 :=
  wordLength_eq (by decide) (by simp [p521]) (by simp [p521])

theorem n256_bits : wordLength 1 n256 = 256 :=
  wordLength_eq (by decide) (by simp [n256]) (by simp [n256])

set_option exponentiation.threshold 600 in
theorem n384_bits : wordLength 1 n384 = 384 :=
  wordLength_eq (by decide) (by simp [n384]) (by simp [n384])

set_option exponentiation.threshold 600 in
theorem n521_bits : wordLength 1 n521 = 521 :=
  wordLength_eq (by decide) (by simp [n521]) (by simp [n521])

end rind.spec.afp
