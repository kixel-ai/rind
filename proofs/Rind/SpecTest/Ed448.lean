module
public import Rind.Curve448
public import Rind.Curve448Group
public import Rind.SpecTest.Nist
@[expose] public section

set_option exponentiation.threshold 512

/-!
# Executable Ed448 spec operations (`Rind.SpecTest.Ed448`)

Provides fast, executable twins of the RFC 8032 PureEd448 specifications in
`Rind.Curve448` and proves every one equal/equivalent to its mathematical
specification (zero `sorry`, zero extra axioms):

- `ed448DecodeC` — computes RFC 8032 §5.2.3 decompression using
  `x² = (1 - y²) / (1 - d·y²)` and `x = (x²)^((p448 + 1) / 4)` (since `p448 ≡ 3 (mod 4)`),
  proven exact in `ed448DecodeC_spec`.
- `ed448AddC`, `ed448PowC` — executable projective-to-affine untwisted Edwards448
  addition and double-and-add scalar multiplication, proven equal to `ed448Add` and
  `ed448Pow` on all curve points via `Rind.Curve448Group.projMulNat_spec`.
- `ed448PublicKeyC`, `ed448SignC`, `ed448VerifiesC` — proven identical to
  `ed448PublicKey`, `ed448Sign`, and `ed448Verifies` for `Rind.SpecTest.Server`.
-/

open Aeneas Aeneas.Std rind.curve448_group

namespace rind.spec

instance : DecidablePred ed448OnCurve := fun P => by unfold ed448OnCurve; infer_instance

local notation "Fp448" => ZMod p448

private theorem p448_pos : 0 < p448 := by unfold p448; decide
private theorem p448_odd : p448 % 2 = 1 := by unfold p448; decide
private theorem p448_lt_pow455 : p448 < 2 ^ 455 := by unfold p448; decide

private theorem cast448_eq_of_emod {a b : Int} (h : a % (p448 : Int) = b % (p448 : Int)) :
    (a : Fp448) = b :=
  (ZMod.intCast_eq_intCast_iff' a b p448).mpr h

private theorem d448_cast_eq : (d448 : Fp448) = -(39081 : Fp448) := by
  have h1 : ((d448 + 39081 : Nat) : Fp448) = 0 := by
    rw [show d448 + 39081 = p448 by unfold d448 p448; decide, ZMod.natCast_self]
  push_cast at h1
  linear_combination h1

private theorem onCurve448_eq {x y : Int} (h : ed448OnCurve (x, y)) :
    (x : Fp448) ^ 2 + (y : Fp448) ^ 2 = 1 + (d448 : Fp448) * (x : Fp448) ^ 2 * (y : Fp448) ^ 2 := by
  have := cast448_eq_of_emod h.2.2.2.2
  push_cast at this
  linear_combination this

private theorem one_sub_d448_ne : (1 : Fp448) - (d448 : Fp448) ≠ 0 := by
  rw [d448_cast_eq]
  intro h
  have h' : ((39082 : Nat) : Fp448) = 0 := by push_cast; linear_combination h
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h'
  exact absurd h' (by unfold p448; decide)

/-- `1 - d·y²` is never zero on Edwards448: it would force `y² = 1` and `d = 1`. -/
private theorem ed448_denom_ne {x y : Fp448}
    (h : x ^ 2 + y ^ 2 = 1 + (d448 : Fp448) * x ^ 2 * y ^ 2) :
    1 - (d448 : Fp448) * y ^ 2 ≠ 0 := by
  intro hv
  have hy : y ^ 2 = 1 := by linear_combination h - x ^ 2 * hv
  exact one_sub_d448_ne (by rw [hy, mul_one] at hv; exact hv)

private theorem ed448_x_sq {x y : Fp448}
    (h : x ^ 2 + y ^ 2 = 1 + (d448 : Fp448) * x ^ 2 * y ^ 2) :
    x ^ 2 = (1 - y ^ 2) * (1 - (d448 : Fp448) * y ^ 2)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (ed448_denom_ne h)]
  linear_combination h

private theorem sq_eq_448 {a b : Fp448} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

private theorem eq_of_sq_448 {a b : Nat} (ha : a < p448) (hb : b < p448)
    (hab : (a : Fp448) ^ 2 = (b : Fp448) ^ 2) (hpar : a % 2 = b % 2) : a = b := by
  rcases sq_eq_448 hab with h | h
  · have := (ZMod.natCast_eq_natCast_iff' a b p448).mp h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · have h0 : ((a + b : Nat) : Fp448) = 0 := by push_cast; linear_combination h
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hodd := p448_odd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith

/-- Two Edwards448 curve points with the same encoding are identical. -/
theorem ed448Encode_inj {P Q : Ed448Point} (hP : ed448OnCurve P) (hQ : ed448OnCurve Q)
    (h : ed448Encode P = ed448Encode Q) : P = Q := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  have e1 := onCurve448_eq hP
  have e2 := onCurve448_eq hQ
  obtain ⟨hx1, hx1', hy1, hy1', -⟩ := hP
  obtain ⟨hx2, hx2', hy2, hy2', -⟩ := hQ
  simp only [ed448Encode, ed448ModEncode, Int.emod_eq_of_lt hx1 hx1', Int.emod_eq_of_lt hx2 hx2',
    Int.emod_eq_of_lt hy1 hy1', Int.emod_eq_of_lt hy2 hy2'] at h
  have hlt := p448_lt_pow455
  have hy : y1.toNat = y2.toNat := by omega
  have hpar : x1.toNat % 2 = x2.toNat % 2 := by omega
  have hy' : y1 = y2 := by omega
  subst hy'
  have hx : x1.toNat = x2.toNat := by
    apply eq_of_sq_448 (by omega) (by omega) _ hpar
    have c1 : ((x1.toNat : Int) : Fp448) = (x1 : Fp448) := by rw [Int.toNat_of_nonneg hx1]
    have c2 : ((x2.toNat : Int) : Fp448) = (x2 : Fp448) := by rw [Int.toNat_of_nonneg hx2]
    push_cast at c1 c2
    rw [c1, c2, ed448_x_sq e1, ed448_x_sq e2]
  congr 1; omega

/-- RFC 8032 §5.2.3 candidate decompression of `n` before checking curve membership and encoding. -/
def ed448Candidate (n : Nat) : Ed448Point :=
  let p := p448
  let y := n % 2 ^ 455
  let y2 := y * y % p
  let u := (1 + p - y2) % p
  let v := (1 + 39081 * y2) % p
  let w := u * nist.invC p v % p
  let x0 := powMod p 448 w ((p + 1) / 4)
  let x := if x0 % 2 = n / 2 ^ 455 % 2 then x0 else (p - x0) % p
  ((x : Int), (y : Int))

/-- Executable `ed448Decode`: returns `some P` iff `n` is a valid canonical point encoding. -/
def ed448DecodeC (n : Nat) : Option Ed448Point :=
  let P := ed448Candidate n
  if ed448OnCurve P ∧ ed448Encode P = n then some P else none

private theorem ed448DecodeC_sound {n : Nat} {P : Ed448Point} (h : ed448DecodeC n = some P) :
    ed448Decode n = P := by
  dsimp only [ed448DecodeC] at h
  split_ifs at h with hc
  cases h
  have hs := Classical.epsilon_spec (p := fun P => ed448OnCurve P ∧ ed448Encode P = n) ⟨_, hc⟩
  exact ed448Encode_inj hs.1 hc.1 (hs.2.trans hc.2.symm)

private theorem sqrt_pow_sq_448 (X : Fp448) :
    ((X ^ 2) ^ ((p448 + 1) / 4)) ^ 2 = X ^ 2 := by
  by_cases hX : X = 0
  · subst hX; rw [zero_pow two_ne_zero, zero_pow (by unfold p448; decide), zero_pow two_ne_zero]
  · have hf : X ^ (p448 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hX
    have hk : 2 * ((p448 + 1) / 4 * 2) = (p448 - 1) + 2 := by unfold p448; decide
    rw [← pow_mul, ← pow_mul, hk, pow_add, hf, one_mul]

private theorem ed448Candidate_eq {n : Nat} {P : Ed448Point}
    (hP : ed448OnCurve P) (hn : ed448Encode P = n) : ed448Candidate n = P := by
  obtain ⟨x, y⟩ := P
  have e1 := onCurve448_eq hP
  obtain ⟨hx0, hxp, hy0, hyp, -⟩ := hP
  set xn := x.toNat with hxn
  set yn := y.toNat with hyn
  have hlt := p448_lt_pow455
  have hxv : x = (xn : Int) := (Int.toNat_of_nonneg hx0).symm
  have hyv : y = (yn : Int) := (Int.toNat_of_nonneg hy0).symm
  have hxp' : xn < p448 := by omega
  have hyp' : yn < p448 := by omega
  simp only [ed448Encode, ed448ModEncode, Int.emod_eq_of_lt hx0 hxp, Int.emod_eq_of_lt hy0 hyp] at hn
  have hlo : n % 2 ^ 455 = yn := by omega
  have hhi : n / 2 ^ 455 % 2 = xn % 2 := by omega
  rw [hxv, hyv] at e1
  push_cast at e1
  set X : Fp448 := (xn : Fp448)
  set Y : Fp448 := (yn : Fp448)
  unfold ed448Candidate
  simp only [hlo, hhi]
  set y2 := yn * yn % p448 with hy2
  have hy2_lt : y2 < p448 := Nat.mod_lt _ p448_pos
  have hy2F : (y2 : Fp448) = Y ^ 2 := by
    rw [hy2, ZMod.natCast_mod]; push_cast; ring
  set v := (1 + 39081 * y2) % p448 with hv
  have hvF : (v : Fp448) = 1 - (d448 : Fp448) * Y ^ 2 := by
    rw [hv, ZMod.natCast_mod]; push_cast; rw [hy2F, d448_cast_eq]; ring
  have hvlt : v < p448 := Nat.mod_lt _ p448_pos
  have hinv : (nist.invC p448 v : Fp448) = (v : Fp448)⁻¹ := by
    simp only [nist.invC, hvlt, ↓reduceIte, ZMod.natCast_val, ZMod.cast_id', id_eq]
  set w := (1 + p448 - y2) % p448 * nist.invC p448 v % p448 with hw
  have hwF : (w : Fp448) = X ^ 2 := by
    rw [hw, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_sub (by omega : y2 ≤ 1 + p448), Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, add_zero, hy2F, hinv, hvF, ed448_x_sq e1]
  set x0 := powMod p448 448 w ((p448 + 1) / 4) with hx0_def
  have hx0v : x0 = w ^ ((p448 + 1) / 4) % p448 :=
    powMod_eq p448 448 w ((p448 + 1) / 4) (by unfold p448; decide)
  have hx0lt : x0 < p448 := by rw [hx0v]; exact Nat.mod_lt _ p448_pos
  have hx0sq : (x0 : Fp448) ^ 2 = X ^ 2 := by
    rw [hx0v, ZMod.natCast_mod, Nat.cast_pow, hwF, sqrt_pow_sq_448]
  clear_value x0 w v y2
  congr 1
  · split_ifs with hpar
    · rw [eq_of_sq_448 hx0lt hxp' hx0sq hpar, hxv]
    · have hpos : 0 < x0 := by
        rcases Nat.eq_zero_or_pos x0 with h | h
        · subst h
          have hX : X = 0 := by simpa using hx0sq.symm
          have hxn0 : xn = 0 :=
            Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff xn p448).mp hX) hxp'
          simp [hxn0] at hpar
        · exact h
      have hodd := p448_odd
      have hlt' : p448 - x0 < p448 := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have hneg : ((p448 - x0 : Nat) : Fp448) = -(x0 : Fp448) := by
        rw [Nat.cast_sub hx0lt.le, ZMod.natCast_self, zero_sub]
      rw [eq_of_sq_448 hlt' hxp' (by rw [hneg, neg_sq, hx0sq]) (by omega), hxv]
  · rw [hyv]

theorem ed448DecodeC_valid {n : Nat} (h : ed448ValidEncode n) :
    ed448DecodeC n = some (ed448Decode n) := by
  obtain ⟨P, hP, hn⟩ := h
  have hc := ed448Candidate_eq hP hn
  have hd : ed448DecodeC n = some P := by
    dsimp only [ed448DecodeC]; rw [hc]; simp only [hP, hn, and_self, ite_true]
  rw [hd, ed448DecodeC_sound hd]

theorem ed448DecodeC_some {n : Nat} {P : Ed448Point} (h : ed448DecodeC n = some P) :
    ed448OnCurve P ∧ ed448Encode P = n := by
  dsimp only [ed448DecodeC] at h
  split_ifs at h with hc
  cases h; exact hc

theorem ed448DecodeC_none {n : Nat} (h : ed448DecodeC n = none) : ¬ ed448ValidEncode n :=
  fun hv => by rw [ed448DecodeC_valid hv] at h; cases h

/-- `ed448DecodeC` is `ed448Decode` on valid encodings and `none` on all others. -/
theorem ed448DecodeC_spec (n : Nat) :
    (ed448ValidEncode n → ed448DecodeC n = some (ed448Decode n)) ∧
    (ed448DecodeC n = none ↔ ¬ ed448ValidEncode n) :=
  ⟨ed448DecodeC_valid, ed448DecodeC_none, fun hn => by
    cases h : ed448DecodeC n with
    | none => rfl
    | some P =>
      exact absurd ⟨P, by dsimp only [ed448DecodeC] at h; split_ifs at h with hc; cases h; exact hc⟩ hn⟩

/-! ## Fast executable Edwards448 group operations proven equal to `ed448Add` / `ed448Pow` -/

/-- Convert a projective representation `(X, Y, Z)` back to canonical affine `Ed448Point`. -/
def projToAffineC (P : Nat × Nat × Nat) : Ed448Point :=
  let (X, Y, Z) := P
  let zInv := nist.invC p448 (Z % p448)
  (((X % p448 * zInv % p448 : Nat) : Int), ((Y % p448 * zInv % p448 : Nat) : Int))

private theorem projToAffineC_spec {P : Nat × Nat × Nat} {Q : UntwPoint d448F}
    (h : ProjRep P Q) : projToAffineC P = ofUntwPoint Q := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hZ, hX, hY⟩ := h
  dsimp only [projToAffineC, ofUntwPoint]
  have hZmod : ((Z % p448 : Nat) : Fp448) = (Z : Fp448) := ZMod.natCast_mod Z p448
  have hZlt : Z % p448 < p448 := Nat.mod_lt Z p448_pos
  have hinv : (nist.invC p448 (Z % p448) : Fp448) = (Z : Fp448)⁻¹ := by
    simp only [nist.invC, hZlt, ↓reduceIte, ZMod.natCast_val, ZMod.cast_id', id_eq, hZmod]
  have hxf : ((X % p448 * nist.invC p448 (Z % p448) % p448 : Nat) : Fp448) = Q.1.1 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hinv, hX]
    exact mul_inv_cancel_right₀ hZ Q.1.1
  have hyf : ((Y % p448 * nist.invC p448 (Z % p448) % p448 : Nat) : Fp448) = Q.1.2 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hinv, hY]
    exact mul_inv_cancel_right₀ hZ Q.1.2
  have hx_eq : X % p448 * nist.invC p448 (Z % p448) % p448 = Q.1.1.val := by
    have := congrArg ZMod.val hxf
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ p448_pos)] at this
  have hy_eq : Y % p448 * nist.invC p448 (Z % p448) % p448 = Q.1.2.val := by
    have := congrArg ZMod.val hyf
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ p448_pos)] at this
  rw [hx_eq, hy_eq]

private theorem affine_projRep {P : Ed448Point} (hP : ed448OnCurve P) :
    ProjRep (P.1.toNat, P.2.toNat, 1) (toUntwPoint P hP) := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · dsimp only [toUntwPoint]
    rw [Nat.cast_one, mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg hP.1]
  · dsimp only [toUntwPoint]
    rw [Nat.cast_one, mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg hP.2.2.1]

/-- Fast executable untwisted Edwards448 addition. -/
def ed448AddC (P Q : Ed448Point) : Ed448Point :=
  projToAffineC (projAddNat (P.1.toNat, P.2.toNat, 1) (Q.1.toNat, Q.2.toNat, 1))

theorem ed448AddC_eq {P Q : Ed448Point} (hP : ed448OnCurve P) (hQ : ed448OnCurve Q) :
    ed448AddC P Q = ed448Add P Q := by
  unfold ed448AddC
  rw [projToAffineC_spec (projAddNat_spec (affine_projRep hP) (affine_projRep hQ)),
      ← ed448Add_ofUntwPoint, ofUntwPoint_toUntwPoint, ofUntwPoint_toUntwPoint]

/-- Fuelled executable scalar multiplication. -/
def ed448PowFuel (P : Ed448Point) (fuel n : Nat) : Ed448Point :=
  projToAffineC (projMulNat (P.1.toNat, P.2.toNat, 1) fuel n)

theorem ed448PowFuel_eq {P : Ed448Point} (hP : ed448OnCurve P) (fuel n : Nat) (hlt : n < 2 ^ fuel) :
    ed448PowFuel P fuel n = ed448Pow P n := by
  unfold ed448PowFuel
  rw [projToAffineC_spec (projMulNat_spec (affine_projRep hP) fuel n hlt),
      ← ed448Pow_ofUntwPoint, ofUntwPoint_toUntwPoint]

/-- Fast executable untwisted Edwards448 scalar multiplication (`O(log n)` projective steps + 1 inversion). -/
def ed448PowC (P : Ed448Point) (n : Nat) : Ed448Point :=
  ed448PowFuel P (n.log2 + 1) n

theorem ed448PowC_eq {P : Ed448Point} (hP : ed448OnCurve P) (n : Nat) :
    ed448PowC P n = ed448Pow P n :=
  ed448PowFuel_eq hP (n.log2 + 1) n (by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n)

theorem ed448B_onCurve : ed448OnCurve ed448B := by
  rw [← ofUntwPoint_B448]
  exact ed448OnCurve_ofUntwPoint B448

theorem ed448OnCurve_pow {P : Ed448Point} (hP : ed448OnCurve P) (n : Nat) :
    ed448OnCurve (ed448Pow P n) := by
  rw [← ofUntwPoint_toUntwPoint P hP, ed448Pow_ofUntwPoint]
  exact ed448OnCurve_ofUntwPoint _

theorem ed448OnCurve_add {P Q : Ed448Point} (hP : ed448OnCurve P) (hQ : ed448OnCurve Q) :
    ed448OnCurve (ed448Add P Q) := by
  rw [← ofUntwPoint_toUntwPoint P hP, ← ofUntwPoint_toUntwPoint Q hQ, ed448Add_ofUntwPoint]
  exact ed448OnCurve_ofUntwPoint _

/-! ## Executable PureEd448 keygen, signing, verification, and small-order check -/

/-- Executable `ed448PublicKey`. -/
def ed448PublicKeyC (seed : List U8) : List U8 :=
  leBytesOf448 57 (ed448Encode (ed448PowC ed448B (ed448Scalar seed)))

theorem ed448PublicKeyC_eq (seed : List U8) : ed448PublicKeyC seed = ed448PublicKey seed := by
  unfold ed448PublicKeyC ed448PublicKey
  rw [ed448PowC_eq ed448B_onCurve]

/-- Executable `ed448Sign`. -/
def ed448SignC (seed msg : List U8) : List U8 :=
  let h := shake256 (u8ToBytes seed) 114
  let prefixBytes := h.drop 57
  let r := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ prefixBytes ++ u8ToBytes msg) 114)) % n448
  let R := leBytesOf448 57 (ed448Encode (ed448PowC ed448B r))
  let pubKey := ed448PublicKeyC seed
  let k := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes R ++ u8ToBytes pubKey ++ u8ToBytes msg) 114)) % n448
  R ++ leBytesOf448 57 ((k * ed448Scalar seed + r) % n448)

theorem ed448SignC_eq (seed msg : List U8) : ed448SignC seed msg = ed448Sign seed msg := by
  unfold ed448SignC ed448Sign
  simp only [ed448PowC_eq ed448B_onCurve, ed448PublicKeyC_eq]

/-- Executable core of `ed448Verifies`, taking the decoded `R` option directly. -/
def ed448VerifiesOpt (A : Ed448Point) (len s k : Nat) (opt : Option Ed448Point) : Bool :=
  if len = 114 then
    if s < n448 then
      opt.elim false fun R =>
        ed448PowC (ed448PowC ed448B s) 4 == ed448PowC (ed448AddC R (ed448PowC A k)) 4
    else false
  else false

/-- Executable `ed448Verifies`. -/
def ed448VerifiesC (A : Ed448Point) (key msg sig : List U8) : Bool :=
  let k := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes (sig.take 57) ++ u8ToBytes key ++ u8ToBytes msg) 114)) % n448
  ed448VerifiesOpt A sig.length (leNat (sig.drop 57)) k (ed448DecodeC (leNat (sig.take 57)))

private theorem ed448Verifies_step {A R : Ed448Point} (hA : ed448OnCurve A) (hR : ed448OnCurve R)
    (s k : Nat) :
    (ed448PowC (ed448PowC ed448B s) 4 == ed448PowC (ed448AddC R (ed448PowC A k)) 4) = true ↔
      ed448Pow (ed448Pow ed448B s) 4 = ed448Pow (ed448Add R (ed448Pow A k)) 4 := by
  rw [beq_iff_eq,
      ed448PowC_eq ed448B_onCurve,
      ed448PowC_eq (ed448OnCurve_pow ed448B_onCurve s),
      ed448PowC_eq hA,
      ed448AddC_eq hR (ed448OnCurve_pow hA k),
      ed448PowC_eq (ed448OnCurve_add hR (ed448OnCurve_pow hA k))]

private theorem ed448VerifiesOpt_iff {A : Ed448Point} (hA : ed448OnCurve A)
    (len s k r : Nat) (opt : Option Ed448Point)
    (hnone : opt = none → ¬ ed448ValidEncode r)
    (hsome : ∀ R, opt = some R → ed448OnCurve R ∧ ed448Encode R = r) :
    (len = 114 ∧ s < n448 ∧
      ∃ R, ed448OnCurve R ∧ ed448Encode R = r ∧
        ed448Pow (ed448Pow ed448B s) 4 = ed448Pow (ed448Add R (ed448Pow A k)) 4) ↔
    ed448VerifiesOpt A len s k opt = true := by
  unfold ed448VerifiesOpt
  by_cases hlen : len = 114
  · rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)]
    by_cases hs : s < n448
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]
      cases opt with
      | none =>
        exact ⟨fun ⟨_, _, R, hR, hRenc, _⟩ => False.elim (hnone rfl ⟨R, hR, hRenc⟩),
          fun h => Bool.noConfusion h⟩
      | some R =>
        rw [Option.elim_some]
        have hRc := hsome R rfl
        have hstep := ed448Verifies_step hA hRc.1 s k
        constructor
        · rintro ⟨_, _, R', hR', hR'enc, heq⟩
          have hreq : R' = R := ed448Encode_inj hR' hRc.1 (hR'enc.trans hRc.2.symm)
          subst hreq
          exact hstep.mpr heq
        · intro heq
          exact ⟨hlen, hs, R, hRc.1, hRc.2, hstep.mp heq⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
      exact ⟨fun h => False.elim (hs h.2.1), fun h => Bool.noConfusion h⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)]
    exact ⟨fun h => False.elim (hlen h.1), fun h => Bool.noConfusion h⟩

theorem ed448VerifiesC_iff {A : Ed448Point} (hA : ed448OnCurve A) (key msg sig : List U8) :
    ed448Verifies A key msg sig ↔ ed448VerifiesC A key msg sig = true := by
  unfold ed448Verifies ed448VerifiesC
  dsimp only
  exact ed448VerifiesOpt_iff hA sig.length (leNat (sig.drop 57))
    (leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes (sig.take 57) ++ u8ToBytes key ++ u8ToBytes msg) 114)) % n448)
    (leNat (sig.take 57)) (ed448DecodeC (leNat (sig.take 57)))
    ed448DecodeC_none (fun _ => ed448DecodeC_some)

/-- Executable check whether `[n]A = (0, 1)`. -/
def ed448IsOrderDivC (n : Nat) (A : Ed448Point) : Bool :=
  ed448PowC A n == ed448Id

theorem ed448IsOrderDivC_iff {A : Ed448Point} (hA : ed448OnCurve A) (n : Nat) :
    ed448IsOrderDivC n A = true ↔ ed448Pow A n = ed448Id := by
  unfold ed448IsOrderDivC
  rw [beq_iff_eq, ed448PowC_eq hA n]

/-- Executable small-order check: true iff `[4]A = (0, 1)`. -/
abbrev ed448IsSmallOrderC (A : Ed448Point) : Bool :=
  ed448IsOrderDivC 4 A

theorem ed448IsSmallOrderC_iff {A : Ed448Point} (hA : ed448OnCurve A) :
    ed448IsSmallOrderC A = true ↔ ed448Pow A 4 = ed448Id :=
  ed448IsOrderDivC_iff hA 4

end rind.spec
