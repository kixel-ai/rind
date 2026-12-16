module
public import Rind.Curve448
public import Rind.Curve448Group
public import Rind.X86_64.Curve448.Funs
public import Rind.X86_64.Curve448Field
@[expose] public section
open rind.x86_64.p448

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
# Unconditional verification of Curve448 precomputed basepoint tables

Proves directly against the Aeneas-translated Rust `static`s in
`rind-low/src/low/generic/curve448_tables.rs` (zero `sorry`, zero axioms):
- `BASEPOINT_ODD_MULTIPLES` (64 entries: `(2i + 1) • B448`)
- `BASEPOINT_223_ODD_MULTIPLES` (64 entries: `((2i + 1) * 2^223) • B448`)
- `BASEPOINT_COMB_TABLE` (9 × 16 = 144 entries: `combEntryCoeff c idx • B448`)

All 272 `AffineNielsPoint` entries are checked via a verified inversion-free
projective checker evaluated inside Lean's kernel (`decide +kernel`).
-/

open Aeneas Aeneas.Std Result
open rind.spec rind.curve448_group
open rind.x86_64.curve448
open rind.x86_64.curve448.low.generic.curve448
open rind.x86_64.curve448.Field

namespace rind.x86_64.curve448.Tables

scoped instance : Inhabited AffineNielsPoint :=
  ⟨⟨Array.repeat 8#usize 0#u64, Array.repeat 8#usize 0#u64, Array.repeat 8#usize 0#u64⟩⟩

scoped instance [Inhabited α] : Inhabited (Array α n) :=
  ⟨Array.repeat n default⟩

/-- Tight `AffineNielsPoint` representing `psi448 P` with `((y + x)/2, (y - x)/2, d'·x·y)`. -/
def AffNielsRepr (np : AffineNielsPoint) (P : UntwPoint d448F) : Prop :=
  FeTight np.y_plus_x ∧ FeTight np.y_minus_x ∧ FeTight np.td ∧
  feVal np.y_plus_x = ((psi448 P).2 + (psi448 P).1) / 2 ∧
  feVal np.y_minus_x = ((psi448 P).2 - (psi448 P).1) / 2 ∧
  feVal np.td = dTw448F * (psi448 P).1 * (psi448 P).2

/-- Signed comb table coefficient for comb `c < 9`, index `idx < 16`. -/
def combEntryCoeff (c idx : Nat) : Int :=
  (2 : Int) ^ (10 * c) *
    ((2 : Int) ^ 360 +
      (if idx % 2 = 1 then 1 else -1) +
      (if (idx / 2) % 2 = 1 then 1 else -1) * (2 : Int) ^ 90 +
      (if (idx / 4) % 2 = 1 then 1 else -1) * (2 : Int) ^ 180 +
      (if (idx / 8) % 2 = 1 then 1 else -1) * (2 : Int) ^ 270)

/-! ## Strict projective helpers on `UntwPoint d448F` -/

private def b448Proj : Nat × Nat × Nat :=
  (ed448B.1.toNat, ed448B.2.toNat, 1)

private theorem b448Proj_rep : ProjRep b448Proj B448 := by
  refine ⟨one_ne_zero, ?_, ?_⟩ <;>
  · simp [b448Proj, B448, toUntwPoint, ed448B]

private def projNegNat (P : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (X, Y, Z) := P
  ((p448 - X % p448) % p448, Y, Z)

private theorem projNegNat_spec {P : Nat × Nat × Nat} {Q : UntwPoint d448F}
    (h : ProjRep P Q) : ProjRep (projNegNat P) (-Q) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hZ, hX, hY⟩ := h
  have hp_pos : 0 < p448 := by unfold p448; decide
  have hle : X % p448 ≤ p448 := le_of_lt (Nat.mod_lt X hp_pos)
  refine ⟨hZ, ?_, ?_⟩
  · dsimp only [projNegNat, UntwPoint.val_neg]
    rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub, hX]
    ring
  · exact hY

private def forceProj {α : Type} (P : Nat × Nat × Nat) (k : Nat × Nat × Nat → α) : α :=
  force448 P.1 fun x => force448 P.2.1 fun y => force448 P.2.2 fun z => k (x, y, z)

private theorem forceProj_eq {α : Type} (P : Nat × Nat × Nat) (k : Nat × Nat × Nat → α) :
    forceProj P k = k P := by
  simp only [forceProj, force448_eq]

private def projDoubleStrict (P : Nat × Nat × Nat) : Nat × Nat × Nat :=
  forceProj (projDoubleNat P) id

private theorem projDoubleStrict_eq (P : Nat × Nat × Nat) :
    projDoubleStrict P = projDoubleNat P := by
  simp only [projDoubleStrict, forceProj_eq, id]

private def projAddStrict (P Q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  forceProj (projAddNat P Q) id

private theorem projAddStrict_eq (P Q : Nat × Nat × Nat) :
    projAddStrict P Q = projAddNat P Q := by
  simp only [projAddStrict, forceProj_eq, id]

private def projDoubleN (P : Nat × Nat × Nat) : Nat → Nat × Nat × Nat
  | 0 => P
  | n + 1 => forceProj (projDoubleStrict P) fun Q => projDoubleN Q n

private theorem projDoubleN_spec : ∀ (n : Nat) {P : Nat × Nat × Nat} {Q : UntwPoint d448F},
    ProjRep P Q → ProjRep (projDoubleN P n) (2 ^ n • Q)
  | 0, P, Q, h => by simpa [projDoubleN] using h
  | n + 1, P, Q, h => by
    unfold projDoubleN
    simp only [forceProj_eq, projDoubleStrict_eq]
    have hD : ProjRep (projDoubleNat P) (2 • Q) := by
      rw [two_nsmul]; exact projDoubleNat_spec h
    have hrec := projDoubleN_spec n hD
    rw [← mul_nsmul', show 2 ^ n * 2 = 2 ^ (n + 1) by ring] at hrec
    exact hrec

/-! ## Verified inversion-free `AffNielsRepr` checker -/

private def feTightCheck (a : Fe) : Bool :=
  a.val.all fun x => decide (x.val ≤ 2 ^ 56)

private theorem feTightCheck_sound (a : Fe) (h : feTightCheck a = true) : FeTight a := by
  intro i hi
  have hlen : a.val.length = 8 := a.property
  have hall := List.all_eq_true.mp h
  rw [getElem!_pos a.val i (by omega)]
  exact of_decide_eq_true (hall a.val[i] (List.getElem_mem (by omega)))

private def affNielsCheck (np : AffineNielsPoint) (P : Nat × Nat × Nat) : Bool :=
  let (X, Y, Z) := P
  let xx := X * X % p448
  let yy := Y * Y % p448
  let zz := Z * Z % p448
  let u := 2 * X * Y % p448
  let f := (yy + p448 - xx) % p448
  let e := (xx + yy) % p448
  let g := (2 * zz % p448 + p448 - e) % p448
  let fg := f * g % p448
  let ef := e * f % p448
  let ug := u * g % p448
  feTightCheck np.y_plus_x &&
  feTightCheck np.y_minus_x &&
  feTightCheck np.td &&
  decide ((2 * feNat np.y_plus_x * fg) % p448 = (ef + ug) % p448) &&
  decide ((2 * feNat np.y_minus_x * fg + ug) % p448 = ef) &&
  decide ((feNat np.td * fg + 39082 * u % p448 * e) % p448 = 0)

private theorem affNielsCheck_sound (np : AffineNielsPoint) (P : Nat × Nat × Nat) (Q : UntwPoint d448F)
    (hrep : ProjRep P Q) (hchk : affNielsCheck np P = true) :
    AffNielsRepr np Q := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hZ, hX, hY⟩ := hrep
  dsimp only [affNielsCheck] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, heq1⟩, heq2⟩, heq3⟩ := hchk
  have hp_pos : 0 < p448 := by unfold p448; decide
  have hxx_le : X * X % p448 ≤ Y * Y % p448 + p448 := by
    have := Nat.mod_lt (X * X) hp_pos; omega
  have he_le : (X * X % p448 + Y * Y % p448) % p448 ≤ 2 * (Z * Z % p448) % p448 + p448 := by
    have := Nat.mod_lt (X * X % p448 + Y * Y % p448) hp_pos; omega
  set x := Q.1.1
  set y := Q.1.2
  set z := (Z : ZMod p448)
  have hf : (((Y * Y % p448 + p448 - X * X % p448 : Nat) : ZMod p448)) =
      (y ^ 2 - x ^ 2) * z ^ 2 := by
    rw [Nat.cast_sub hxx_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX, hY]; ring
  have hg : (((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448 : Nat) : ZMod p448)) =
      (2 - (x ^ 2 + y ^ 2)) * z ^ 2 := by
    rw [Nat.cast_sub he_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX, hY]; ring
  have hf_ne : y ^ 2 - x ^ 2 ≠ 0 := untw_ysq_sub_xsq_ne_zero Q
  have hg_ne : 2 - (x ^ 2 + y ^ 2) ≠ 0 := untw_two_sub_sum_sq_ne_zero Q
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hfg_ne : (y ^ 2 - x ^ 2) * z ^ 2 * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf_ne hz2_ne) (mul_ne_zero hg_ne hz2_ne)
  have h2_ne : (2 : ZMod p448) ≠ 0 := two_ne_zero_448
  refine ⟨feTightCheck_sound _ ht1, feTightCheck_sound _ ht2, feTightCheck_sound _ ht3, ?_, ?_, ?_⟩
  · have hcast : (((2 * feNat np.y_plus_x * ((Y * Y % p448 + p448 - X * X % p448) % p448 *
        ((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448) % p448) % p448) % p448 : Nat) : ZMod p448)) =
        ((((((X * X % p448 + Y * Y % p448) % p448 * ((Y * Y % p448 + p448 - X * X % p448) % p448) % p448 +
          2 * X * Y % p448 * ((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448) % p448) % p448) % p448) : Nat) : ZMod p448)) :=
      congrArg (Nat.cast : Nat → ZMod p448) heq1
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    rw [hf, hg, hX, hY] at hcast
    change (feNat np.y_plus_x : ZMod p448) = ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)) + 2 * x * y / (y ^ 2 - x ^ 2)) / 2
    rw [eq_div_iff h2_ne]
    apply mul_right_cancel₀ hfg_ne
    have hdiv : ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)) + 2 * x * y / (y ^ 2 - x ^ 2)) *
        ((y ^ 2 - x ^ 2) * z ^ 2 * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2)) =
        (x * z * (x * z) + y * z * (y * z)) * ((y ^ 2 - x ^ 2) * z ^ 2) +
        2 * (x * z) * (y * z) * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2) := by
      field_simp [hf_ne, hg_ne]
    rw [hdiv]
    linear_combination hcast
  · have hcast : ((((2 * feNat np.y_minus_x * ((Y * Y % p448 + p448 - X * X % p448) % p448 *
        ((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448) % p448) % p448) +
        2 * X * Y % p448 * ((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448) % p448) % p448) % p448 : Nat) : ZMod p448)) =
        ((((X * X % p448 + Y * Y % p448) % p448 * ((Y * Y % p448 + p448 - X * X % p448) % p448) % p448 : Nat) : ZMod p448)) :=
      congrArg (Nat.cast : Nat → ZMod p448) heq2
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    rw [hf, hg, hX, hY] at hcast
    change (feNat np.y_minus_x : ZMod p448) = ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)) - 2 * x * y / (y ^ 2 - x ^ 2)) / 2
    rw [eq_div_iff h2_ne]
    apply mul_right_cancel₀ hfg_ne
    have hdiv : ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)) - 2 * x * y / (y ^ 2 - x ^ 2)) *
        ((y ^ 2 - x ^ 2) * z ^ 2 * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2)) =
        (x * z * (x * z) + y * z * (y * z)) * ((y ^ 2 - x ^ 2) * z ^ 2) -
        2 * (x * z) * (y * z) * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2) := by
      field_simp [hf_ne, hg_ne]
    rw [hdiv]
    linear_combination hcast
  · have hcast : ((((feNat np.td * ((Y * Y % p448 + p448 - X * X % p448) % p448 *
        ((2 * (Z * Z % p448) % p448 + p448 - (X * X % p448 + Y * Y % p448) % p448) % p448) % p448) +
        39082 * (2 * X * Y % p448) % p448 * ((X * X % p448 + Y * Y % p448) % p448)) % p448 : Nat) : ZMod p448)) = 0 := by
      simpa using congrArg (Nat.cast : Nat → ZMod p448) heq3
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    rw [hf, hg, hX, hY] at hcast
    change (feNat np.td : ZMod p448) = dTw448F * (2 * x * y / (y ^ 2 - x ^ 2)) * ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)))
    rw [dTw448F_eq]
    apply mul_right_cancel₀ hfg_ne
    have hdiv : (-39082 * (2 * x * y / (y ^ 2 - x ^ 2)) * ((x ^ 2 + y ^ 2) / (2 - (x ^ 2 + y ^ 2)))) *
        ((y ^ 2 - x ^ 2) * z ^ 2 * ((2 - (x ^ 2 + y ^ 2)) * z ^ 2)) =
        -39082 * (2 * (x * z) * (y * z)) * (x * z * (x * z) + y * z * (y * z)) := by
      field_simp [hf_ne, hg_ne]
    rw [hdiv]
    linear_combination hcast

/-! ## Checking odd-multiple tables (`BASEPOINT_ODD_MULTIPLES`, `BASEPOINT_223_ODD_MULTIPLES`) -/

private def checkOddSeq (entries : List AffineNielsPoint) (cur step : Nat × Nat × Nat) : Bool :=
  match entries with
  | [] => true
  | e :: rest =>
    if affNielsCheck e cur then
      let nxt := projAddStrict cur step
      force448 nxt.1 fun nx => force448 nxt.2.1 fun ny => force448 nxt.2.2 fun nz =>
        checkOddSeq rest (nx, ny, nz) step
    else false

private theorem checkOddSeq_sound :
    ∀ (entries : List AffineNielsPoint) (cur step : Nat × Nat × Nat) (Q D : UntwPoint d448F),
      ProjRep cur Q → ProjRep step D →
      checkOddSeq entries cur step = true →
      ∀ i < entries.length, AffNielsRepr entries[i]! (Q + i • D)
  | [], _, _, _, _, _, _, _, i, hi => by simp at hi
  | e :: rest, cur, step, Q, D, hcur, hstep, hchk, i, hi => by
    unfold checkOddSeq at hchk
    split_ifs at hchk with h0
    simp only [force448_eq, projAddStrict_eq] at hchk
    cases i with
    | zero =>
      simp only [List.getElem!_cons_zero, zero_smul, add_zero]
      exact affNielsCheck_sound e cur Q hcur h0
    | succ m =>
      have hm : m < rest.length := by simp at hi; omega
      have ih := checkOddSeq_sound rest (projAddNat cur step) step (Q + D) D
        (projAddNat_spec hcur hstep) hstep hchk m hm
      have hpt : Q + (m + 1) • D = (Q + D) + m • D := by
        rw [add_nsmul, one_nsmul]; abel
      simpa [hpt] using ih

private theorem checkOddSeq_odd_spec (tbl : Array AffineNielsPoint 64#usize)
    (hchk : checkOddSeq tbl.val b448Proj (projDoubleStrict b448Proj) = true) :
    ∀ i < 64, AffNielsRepr tbl.val[i]! ((2 * i + 1) • B448) := by
  have hstep : ProjRep (projDoubleStrict b448Proj) (2 • B448) := by
    rw [projDoubleStrict_eq, two_nsmul]; exact projDoubleNat_spec b448Proj_rep
  intro i hi
  have hlen : tbl.val.length = 64 := tbl.property
  have h := checkOddSeq_sound _ _ _ B448 (2 • B448) b448Proj_rep hstep hchk i (by omega)
  have hpt : B448 + i • (2 • B448) = (2 * i + 1) • B448 := by
    rw [← mul_nsmul', add_nsmul, one_nsmul, Nat.mul_comm i 2, add_comm]
  rwa [hpt] at h

/-- Unconditional proof of `BASEPOINT_ODD_MULTIPLES`: all 64 entries match `(2i + 1) • B448`. -/
@[step]
theorem BASEPOINT_ODD_MULTIPLES_spec :
    low.generic.curve448_tables.BASEPOINT_ODD_MULTIPLES ⦃ tbl =>
      ∀ i < 64, AffNielsRepr tbl.val[i]! ((2 * i + 1) • B448) ⦄ := by
  unfold low.generic.curve448_tables.BASEPOINT_ODD_MULTIPLES
    low.p448.fiat_p448_tight_field_element.from_u56_limbs
  simp only [bind_ok, WP.spec_ok]
  exact checkOddSeq_odd_spec _ (by decide +kernel)

private theorem checkOddSeq_223_spec (tbl : Array AffineNielsPoint 64#usize)
    (hchk_strict :
      forceProj (projDoubleN b448Proj 223) (fun base223 =>
        forceProj (projDoubleStrict base223) fun step =>
          checkOddSeq tbl.val base223 step) = true) :
    ∀ i < 64, AffNielsRepr tbl.val[i]! (((2 * i + 1) * 2 ^ 223) • B448) := by
  simp only [forceProj_eq] at hchk_strict
  have hbase : ProjRep (projDoubleN b448Proj 223) (2 ^ 223 • B448) :=
    projDoubleN_spec 223 b448Proj_rep
  have hstep : ProjRep (projDoubleStrict (projDoubleN b448Proj 223)) (2 • (2 ^ 223 • B448)) := by
    rw [projDoubleStrict_eq, two_nsmul]; exact projDoubleNat_spec hbase
  intro i hi
  have hlen : tbl.val.length = 64 := tbl.property
  have h := checkOddSeq_sound _ _ _ (2 ^ 223 • B448) (2 • (2 ^ 223 • B448)) hbase hstep hchk_strict i (by omega)
  have hpt : 2 ^ 223 • B448 + i • (2 • (2 ^ 223 • B448)) = ((2 * i + 1) * 2 ^ 223) • B448 := by
    rw [← mul_nsmul', ← mul_nsmul', ← add_nsmul]
    congr 1; ring
  rwa [hpt] at h

/-- Unconditional proof of `BASEPOINT_223_ODD_MULTIPLES`: all 64 entries match `((2i + 1) * 2^223) • B448`. -/
@[step]
theorem BASEPOINT_223_ODD_MULTIPLES_spec :
    low.generic.curve448_tables.BASEPOINT_223_ODD_MULTIPLES ⦃ tbl =>
      ∀ i < 64, AffNielsRepr tbl.val[i]! (((2 * i + 1) * 2 ^ 223) • B448) ⦄ := by
  unfold low.generic.curve448_tables.BASEPOINT_223_ODD_MULTIPLES
    low.p448.fiat_p448_tight_field_element.from_u56_limbs
  simp only [bind_ok, WP.spec_ok]
  exact checkOddSeq_223_spec _ (by decide +kernel)

/-! ## Checking `BASEPOINT_COMB_TABLE` (9 × 16 = 144 entries) -/

/-- Compute `g4 ± g0 ± g1 ± g2 ± g3` for a 4-bit index `idx < 16` via a 4-level binary tree. -/
private def combRowPoints (g0 g1 g2 g3 g4 : Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  forceProj (projNegNat g0) fun ng0 =>
  forceProj (projNegNat g1) fun ng1 =>
  forceProj (projNegNat g2) fun ng2 =>
  forceProj (projNegNat g3) fun ng3 =>
  let step := fun (pts : List (Nat × Nat × Nat)) (pos neg : Nat × Nat × Nat) =>
    pts.flatMap fun p =>
      forceProj (projAddStrict p neg) fun pn =>
      forceProj (projAddStrict p pos) fun pp =>
        [pn, pp]
  -- Bits ordered MSB-first so index `b3*8 + b2*4 + b1*2 + b0` maps directly to position `idx`!
  let l1 := step [g4] g3 ng3
  let l2 := step l1 g2 ng2
  let l3 := step l2 g1 ng1
  step l3 g0 ng0

private theorem flatMap_pair_getElem {α β : Type} [Inhabited α] [Inhabited β] (f0 f1 : α → β) :
    ∀ (xs : List α) (k : Nat), k < 2 * xs.length →
      (xs.flatMap fun x => [f0 x, f1 x])[k]! =
        if k % 2 = 0 then f0 xs[k / 2]! else f1 xs[k / 2]!
  | [], k, hk => by simp at hk
  | x :: rest, k, hk => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hm : m < 2 * rest.length := by simp at hk; omega
      have ih := flatMap_pair_getElem f0 f1 rest m hm
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      have hmod : (m + 2) % 2 = m % 2 := by omega
      simpa [hdiv, hmod] using ih

private theorem flatMap_pair_length {α β : Type} (f0 f1 : α → β) :
    ∀ (xs : List α), (xs.flatMap fun x => [f0 x, f1 x]).length = 2 * xs.length
  | [] => rfl
  | x :: rest => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
      flatMap_pair_length]
    omega

private theorem combRowPoints_length (g0 g1 g2 g3 g4 : Nat × Nat × Nat) :
    (combRowPoints g0 g1 g2 g3 g4).length = 16 := by
  unfold combRowPoints
  dsimp only
  simp only [forceProj_eq, projAddStrict_eq]
  rw [flatMap_pair_length, flatMap_pair_length, flatMap_pair_length, flatMap_pair_length]
  rfl

private theorem combRowPoints_spec {g0 g1 g2 g3 g4 : Nat × Nat × Nat} {G0 G1 G2 G3 G4 : UntwPoint d448F}
    (h0 : ProjRep g0 G0) (h1 : ProjRep g1 G1) (h2 : ProjRep g2 G2)
    (h3 : ProjRep g3 G3) (h4 : ProjRep g4 G4) :
    ∀ idx < 16,
      ProjRep (combRowPoints g0 g1 g2 g3 g4)[idx]!
        (G4 +
          (if (idx / 8) % 2 = 1 then G3 else -G3) +
          (if (idx / 4) % 2 = 1 then G2 else -G2) +
          (if (idx / 2) % 2 = 1 then G1 else -G1) +
          (if idx % 2 = 1 then G0 else -G0)) := by
  intro idx hidx
  have hstep : ∀ (xs : List (Nat × Nat × Nat)) (Qs : Nat → UntwPoint d448F)
      (g : Nat × Nat × Nat) (G : UntwPoint d448F),
      ProjRep g G →
      (∀ k < xs.length, ProjRep xs[k]! (Qs k)) →
      ∀ k < 2 * xs.length,
        ProjRep (xs.flatMap fun p => [projAddNat p (projNegNat g), projAddNat p g])[k]!
          (Qs (k / 2) + if k % 2 = 1 then G else -G) := by
    intro xs Qs g G hG hxs k hk
    rw [flatMap_pair_getElem (fun p => projAddNat p (projNegNat g)) (fun p => projAddNat p g) xs k hk]
    have hq := hxs (k / 2) (by omega)
    by_cases hm : k % 2 = 0
    · simp only [hm, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
      exact projAddNat_spec hq (projNegNat_spec hG)
    · have hm1 : k % 2 = 1 := by omega
      simp only [hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact projAddNat_spec hq hG
  unfold combRowPoints
  dsimp only
  simp only [forceProj_eq, projAddStrict_eq]
  have hl0 : ∀ k < ([g4] : List _).length, ProjRep ([g4] : List _)[k]! ((fun _ => G4) k) := by
    intro k hk; cases k with | zero => exact h4 | succ _ => simp at hk
  have hl1 := hstep [g4] (fun _ => G4) g3 G3 h3 hl0
  have hl1_len : ([g4].flatMap fun p => [projAddNat p (projNegNat g3), projAddNat p g3]).length = 2 := by
    rw [flatMap_pair_length]; rfl
  have hl2 := hstep _ (fun k => G4 + if k % 2 = 1 then G3 else -G3) g2 G2 h2
    (fun k hk => hl1 k (by rw [hl1_len] at hk; exact hk))
  have hl2_len : (([g4].flatMap fun p => [projAddNat p (projNegNat g3), projAddNat p g3]).flatMap
      fun p => [projAddNat p (projNegNat g2), projAddNat p g2]).length = 4 := by
    rw [flatMap_pair_length, hl1_len]
  have hl3 := hstep _ (fun k => G4 + (if (k / 2) % 2 = 1 then G3 else -G3) + if k % 2 = 1 then G2 else -G2)
    g1 G1 h1 (fun k hk => hl2 k (by rw [hl2_len] at hk; rw [hl1_len]; exact hk))
  have hl3_len : ((([g4].flatMap fun p => [projAddNat p (projNegNat g3), projAddNat p g3]).flatMap
      fun p => [projAddNat p (projNegNat g2), projAddNat p g2]).flatMap
      fun p => [projAddNat p (projNegNat g1), projAddNat p g1]).length = 8 := by
    rw [flatMap_pair_length, hl2_len]
  have hl4 := hstep _ (fun k => G4 + (if (k / 4) % 2 = 1 then G3 else -G3) +
      (if (k / 2) % 2 = 1 then G2 else -G2) + if k % 2 = 1 then G1 else -G1)
    g0 G0 h0 (fun k hk => by
      have h := hl3 k (by rw [hl3_len] at hk; rw [hl2_len]; exact hk)
      rwa [show k / 2 / 2 = k / 4 by omega] at h)
  have hres := hl4 idx (by rw [hl3_len]; omega)
  have hd8 : idx / 2 / 4 = idx / 8 := by omega
  have hd4 : idx / 2 / 2 = idx / 4 := by omega
  simpa [hd8, hd4] using hres

private def checkZip (es : List AffineNielsPoint) (ps : List (Nat × Nat × Nat)) : Bool :=
  match es, ps with
  | [], [] => true
  | e :: er, p :: pr => affNielsCheck e p && checkZip er pr
  | _, _ => false

private theorem checkZip_sound :
    ∀ (es : List AffineNielsPoint) (ps : List (Nat × Nat × Nat)) (Qs : Nat → UntwPoint d448F),
      checkZip es ps = true →
      es.length = ps.length →
      (∀ i < ps.length, ProjRep ps[i]! (Qs i)) →
      ∀ i < es.length, AffNielsRepr es[i]! (Qs i)
  | [], [], _, _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, hchk, _, _, _, _ => by simp [checkZip] at hchk
  | [], _ :: _, _, hchk, _, _, _, _ => by simp [checkZip] at hchk
  | e :: er, p :: pr, Qs, hchk, hlen, hps, i, hi => by
    simp only [checkZip, Bool.and_eq_true] at hchk
    cases i with
    | zero =>
      exact affNielsCheck_sound e p (Qs 0) (by simpa using hps 0 (by simp)) hchk.1
    | succ m =>
      have hm : m < er.length := by simp at hi; omega
      have hps' : ∀ j < pr.length, ProjRep pr[j]! (Qs (j + 1)) := fun j hj => by
        simpa using hps (j + 1) (by simp; omega)
      exact checkZip_sound er pr (fun j => Qs (j + 1)) hchk.2 (by simpa using hlen) hps' m hm

private def checkCombRows (g0 g1 g2 g3 g4 : Nat × Nat × Nat) :
    List (Array AffineNielsPoint 16#usize) → Bool
  | [] => true
  | [row] =>
    checkZip row.val (combRowPoints g0 g1 g2 g3 g4)
  | row :: rest =>
    if checkZip row.val (combRowPoints g0 g1 g2 g3 g4) then
      forceProj (projDoubleN g0 10) fun g0' =>
      forceProj (projDoubleN g1 10) fun g1' =>
      forceProj (projDoubleN g2 10) fun g2' =>
      forceProj (projDoubleN g3 10) fun g3' =>
      forceProj (projDoubleN g4 10) fun g4' =>
        checkCombRows g0' g1' g2' g3' g4' rest
    else false

private def checkCombTable (rows : List (Array AffineNielsPoint 16#usize)) : Bool :=
  forceProj b448Proj fun g0 =>
  forceProj (projDoubleN g0 90) fun g1 =>
  forceProj (projDoubleN g1 90) fun g2 =>
  forceProj (projDoubleN g2 90) fun g3 =>
  forceProj (projDoubleN g3 90) fun g4 =>
    checkCombRows g0 g1 g2 g3 g4 rows

private theorem combEntryCoeff_smul (c idx : Nat) :
    combEntryCoeff c idx • B448 =
      2 ^ (10 * (c + 36)) • B448 +
      (if (idx / 8) % 2 = 1 then 2 ^ (10 * (c + 27)) • B448 else -(2 ^ (10 * (c + 27)) • B448)) +
      (if (idx / 4) % 2 = 1 then 2 ^ (10 * (c + 18)) • B448 else -(2 ^ (10 * (c + 18)) • B448)) +
      (if (idx / 2) % 2 = 1 then 2 ^ (10 * (c + 9)) • B448 else -(2 ^ (10 * (c + 9)) • B448)) +
      (if idx % 2 = 1 then 2 ^ (10 * c) • B448 else -(2 ^ (10 * c) • B448)) := by
  unfold combEntryCoeff
  have hite : ∀ (b : Bool) (n : Nat),
      ((if b then (1 : Int) else -1) * (2 : Int) ^ n) • B448 =
      if b then (2 ^ n : Nat) • B448 else -((2 ^ n : Nat) • B448) := by
    intro b n; cases b <;> simp [← natCast_zsmul]
  have hite0 : ∀ (b : Bool) (n : Nat),
      ((2 : Int) ^ n * (if b then (1 : Int) else -1)) • B448 =
      if b then (2 ^ n : Nat) • B448 else -((2 ^ n : Nat) • B448) := by
    intro b n; cases b <;> simp [← natCast_zsmul]
  have hp : ∀ a b : Nat, (2 : Int) ^ a * (2 : Int) ^ b = (2 : Int) ^ (a + b) := fun a b => by
    rw [← pow_add]
  have hexp :
      (2 : Int) ^ (10 * c) *
        ((2 : Int) ^ 360 +
          (if idx % 2 = 1 then 1 else -1) +
          (if (idx / 2) % 2 = 1 then 1 else -1) * (2 : Int) ^ 90 +
          (if (idx / 4) % 2 = 1 then 1 else -1) * (2 : Int) ^ 180 +
          (if (idx / 8) % 2 = 1 then 1 else -1) * (2 : Int) ^ 270) =
      (2 : Int) ^ (10 * (c + 36)) +
      (if (idx / 8) % 2 = 1 then (1 : Int) else -1) * (2 : Int) ^ (10 * (c + 27)) +
      (if (idx / 4) % 2 = 1 then (1 : Int) else -1) * (2 : Int) ^ (10 * (c + 18)) +
      (if (idx / 2) % 2 = 1 then (1 : Int) else -1) * (2 : Int) ^ (10 * (c + 9)) +
      (2 : Int) ^ (10 * c) * (if idx % 2 = 1 then (1 : Int) else -1) := by
    have h36 : 10 * (c + 36) = 10 * c + 360 := by omega
    have h27 : 10 * (c + 27) = 10 * c + 270 := by omega
    have h18 : 10 * (c + 18) = 10 * c + 180 := by omega
    have h9 : 10 * (c + 9) = 10 * c + 90 := by omega
    rw [h36, h27, h18, h9, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hexp, add_zsmul, add_zsmul, add_zsmul, add_zsmul]
  have ht36 : ((2 : Int) ^ (10 * (c + 36))) • B448 = (2 ^ (10 * (c + 36)) : Nat) • B448 := by
    rw [← natCast_zsmul]; norm_cast
  rw [ht36]
  have h1 := hite (decide ((idx / 8) % 2 = 1)) (10 * (c + 27))
  have h2 := hite (decide ((idx / 4) % 2 = 1)) (10 * (c + 18))
  have h3 := hite (decide ((idx / 2) % 2 = 1)) (10 * (c + 9))
  have h0 := hite0 (decide (idx % 2 = 1)) (10 * c)
  simp only [decide_eq_true_eq] at h1 h2 h3 h0
  rw [h1, h2, h3, h0]

private theorem checkCombTable_spec
    (tbl : Array (Array AffineNielsPoint 16#usize) 9#usize)
    (hchk : checkCombTable tbl.val = true) :
    ∀ c < 9, ∀ idx < 16,
      AffNielsRepr (tbl.val[c]!.val[idx]!) (combEntryCoeff c idx • B448) := by
  unfold checkCombTable at hchk
  simp only [forceProj_eq] at hchk
  have hmul : ∀ (a b : Nat), 2 ^ a • (2 ^ b • B448) = 2 ^ (a + b) • B448 := fun a b => by
    rw [← mul_nsmul', ← pow_add]
  have hstep10 : ∀ {g : Nat × Nat × Nat} {k : Nat},
      ProjRep g (2 ^ (10 * k) • B448) →
      ProjRep (projDoubleN g 10) (2 ^ (10 * (k + 1)) • B448) := fun {g k} hg => by
    have h := projDoubleN_spec 10 hg
    rwa [hmul, show 10 + 10 * k = 10 * (k + 1) by omega] at h
  have hgo : ∀ (rows : List (Array AffineNielsPoint 16#usize)) (c0 : Nat)
      (g0 g1 g2 g3 g4 : Nat × Nat × Nat),
      ProjRep g0 (2 ^ (10 * c0) • B448) →
      ProjRep g1 (2 ^ (10 * (c0 + 9)) • B448) →
      ProjRep g2 (2 ^ (10 * (c0 + 18)) • B448) →
      ProjRep g3 (2 ^ (10 * (c0 + 27)) • B448) →
      ProjRep g4 (2 ^ (10 * (c0 + 36)) • B448) →
      checkCombRows g0 g1 g2 g3 g4 rows = true →
      ∀ dc < rows.length, ∀ idx < 16,
        AffNielsRepr (rows[dc]!.val[idx]!) (combEntryCoeff (c0 + dc) idx • B448) := by
    intro rows
    induction rows with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ dc hdc; simp at hdc
    | cons row rest ih =>
      intro c0 g0 g1 g2 g3 g4 h0 h1 h2 h3 h4 hchk_go dc hdc idx hidx
      have hpts := combRowPoints_spec h0 h1 h2 h3 h4
      cases rest with
      | nil =>
        unfold checkCombRows at hchk_go
        have hdc0 : dc = 0 := by simp at hdc; omega
        subst hdc0
        simp only [List.getElem!_cons_zero, add_zero]
        have hrow := checkZip_sound row.val _ _ hchk_go
          (by rw [row.property, combRowPoints_length]; scalar_tac)
          (fun j hj => hpts j (by rw [combRowPoints_length] at hj; exact hj))
          idx (by rw [row.property]; scalar_tac)
        rwa [← combEntryCoeff_smul] at hrow
      | cons row2 rest2 =>
        unfold checkCombRows at hchk_go
        split_ifs at hchk_go with hzip
        simp only [forceProj_eq] at hchk_go
        cases dc with
        | zero =>
          simp only [List.getElem!_cons_zero, add_zero]
          have hrow := checkZip_sound row.val _ _ hzip
            (by rw [row.property, combRowPoints_length]; scalar_tac)
            (fun j hj => hpts j (by rw [combRowPoints_length] at hj; exact hj))
            idx (by rw [row.property]; scalar_tac)
          rwa [← combEntryCoeff_smul] at hrow
        | succ m =>
          have hm : m < (row2 :: rest2).length := Nat.lt_of_succ_lt_succ hdc
          have hrec := ih (c0 + 1) _ _ _ _ _
            (hstep10 h0)
            (by simpa [show c0 + 9 + 1 = c0 + 1 + 9 by omega] using hstep10 h1)
            (by simpa [show c0 + 18 + 1 = c0 + 1 + 18 by omega] using hstep10 h2)
            (by simpa [show c0 + 27 + 1 = c0 + 1 + 27 by omega] using hstep10 h3)
            (by simpa [show c0 + 36 + 1 = c0 + 1 + 36 by omega] using hstep10 h4)
            hchk_go m hm idx hidx
          simpa [show c0 + 1 + m = c0 + (m + 1) by omega] using hrec
  have hg0 : ProjRep b448Proj (2 ^ (10 * 0) • B448) := by simpa using b448Proj_rep
  have hg1 : ProjRep (projDoubleN b448Proj 90) (2 ^ (10 * (0 + 9)) • B448) := by
    simpa using projDoubleN_spec 90 b448Proj_rep
  have hg2 : ProjRep (projDoubleN (projDoubleN b448Proj 90) 90) (2 ^ (10 * (0 + 18)) • B448) := by
    have h := projDoubleN_spec 90 hg1; rwa [hmul] at h
  have hg3 : ProjRep (projDoubleN (projDoubleN (projDoubleN b448Proj 90) 90) 90) (2 ^ (10 * (0 + 27)) • B448) := by
    have h := projDoubleN_spec 90 hg2; rwa [hmul] at h
  have hg4 : ProjRep (projDoubleN (projDoubleN (projDoubleN (projDoubleN b448Proj 90) 90) 90) 90) (2 ^ (10 * (0 + 36)) • B448) := by
    have h := projDoubleN_spec 90 hg3; rwa [hmul] at h
  intro c hc idx hidx
  have hlen : tbl.val.length = 9 := tbl.property
  simpa using hgo tbl.val 0 _ _ _ _ _
    hg0 hg1 hg2 hg3 hg4 hchk c (by omega) idx hidx

/-- Unconditional proof of `BASEPOINT_COMB_TABLE`: all 9 × 16 = 144 entries match `combEntryCoeff c idx • B448`. -/
@[step]
theorem BASEPOINT_COMB_TABLE_spec :
    low.generic.curve448_tables.BASEPOINT_COMB_TABLE ⦃ tbl =>
      ∀ c < 9, ∀ idx < 16,
        AffNielsRepr (tbl.val[c]!.val[idx]!) (combEntryCoeff c idx • B448) ⦄ := by
  unfold low.generic.curve448_tables.BASEPOINT_COMB_TABLE
    low.p448.fiat_p448_tight_field_element.from_u56_limbs
  simp only [bind_ok, WP.spec_ok]
  exact checkCombTable_spec _ (by decide +kernel)

end rind.x86_64.curve448.Tables
