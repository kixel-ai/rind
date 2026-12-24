module

public import VerifiedGarbage.Impl.Bignum.AArch64.R2Div
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Bignum.AArch64.R2
import VerifiedGarbage.Proof.Bignum.AArch64.Bytes
import VerifiedGarbage.Proof.Bignum.AArch64.R2dRecip
import VerifiedGarbage.Proof.Bignum.AArch64.R2dQuot
import VerifiedGarbage.Proof.Bignum.AArch64.R2dSub
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Bignum.WordStep
import VerifiedGarbage.Proof.Bignum.WordStepNorm
import VerifiedGarbage.Proof.Bignum.AArch64.Rounds
import VerifiedGarbage.Proof.Bignum.AArch64.Row

/-! ### `Bignum.AArch64.R2dStep`, which this module and modules that import it used -/

section

/-!
# `R² mod m` by long division on AArch64: a step

`step` makes `x := x 2^64 mod m` for `x < m` (array `aR2`), `m` of `w ≥ 2`
words (array `aN`) with its top bit set, and its reciprocal `v` in the first
word of array `aTmp` (`r2dStep_ok`): `quot` estimates the quotient from the
top two words of `x` and the top word of `m`, `quot3` corrects it with the
next words (`r2dQuot3_ok`) to `q̂ = r2dQ X M w`, within one of the quotient
(`r2dQ_bounds`, `WordStep.qhat3_norm`), `mulSub` computes `x 2^64 - q̂ m`
in place of `x`, and `m` is added back once if that is negative
(`WordStep.wordStepQ1_val`, `r2dFin_ok`). So does `stepPub`, whose
`addBackPub` branches on the sign that `addBack` masks by
(`r2dStepPub_ok`): both are `r2dStepWith_ok` for a program that does what
`addBack` does (`AddBackSpec`).
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.Bignum.AArch64 VG.Impl.Bignum.AArch64.R2Div
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep eval_zero)

/-- A number of `w ≥ 2` words: its top two words and the rest. -/
theorem wv_split2 (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 2 ≤ w) :
    wv m B e w = (word m B (e + 8 * (w - 1))).toNat * 2 ^ (64 * (w - 1)) +
      (word m B (e + 8 * (w - 2))).toNat * 2 ^ (64 * (w - 2)) + wv m B e (w - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega_arith⟩
  rw [show k + 2 - 1 = k + 1 by omega_arith, show k + 2 - 2 = k by omega_arith, wv, wv]
  rw [Nat.mul_comm (2 ^ (64 * (k + 1))), Nat.mul_comm (2 ^ (64 * k))]
  omega_arith

/-- A number of `w ≥ 1` words: its top word and the rest. -/
theorem wv_split1 (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 1 ≤ w) :
    wv m B e w = (word m B (e + 8 * (w - 1))).toNat * 2 ^ (64 * (w - 1)) + wv m B e (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega_arith⟩
  rw [show k + 1 - 1 = k by omega_arith, wv, Nat.mul_comm]
  omega_arith

/-- The low `n` words are the number, if it is below `2^(64 n)`. -/
theorem wv_low_top (m : Mem) (B : Addr) (e n : Nat) (h : wv m B e (n + 1) < 2 ^ (64 * n)) :
    wv m B e n = wv m B e (n + 1) := by
  have e1 : wv m B e (n + 1) = wv m B e n + 2 ^ (64 * n) * (word m B (e + 8 * n)).toNat := rfl
  rcases Nat.eq_zero_or_pos (word m B (e + 8 * n)).toNat with h0 | h0
  · rw [e1, h0, Nat.mul_zero, Nat.add_zero]
  · have := Nat.mul_le_mul_left (2 ^ (64 * n)) h0
    omega_arith

/-- The top word of `x < m` is at most that of `m`. -/
theorem r2d_top_le {m : Mem} {B : Addr} {eX eM w : Nat} (hw : 1 ≤ w)
    (h : wv m B eX w < wv m B eM w) :
    (word m B (eX + 8 * (w - 1))).toNat ≤ (word m B (eM + 8 * (w - 1))).toNat := by
  have hx := wv_split1 m B eX hw
  have hm := wv_split1 m B eM hw
  have lx := wv_lt m B eX (w - 1)
  have lm := wv_lt m B eM (w - 1)
  have dx : wv m B eX w / 2 ^ (64 * (w - 1)) = (word m B (eX + 8 * (w - 1))).toNat := by
    rw [hx, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lx, Nat.zero_add]
  have dm : wv m B eM w / 2 ^ (64 * (w - 1)) = (word m B (eM + 8 * (w - 1))).toNat := by
    rw [hm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lm, Nat.zero_add]
  rw [← dx, ← dm]
  exact Nat.div_le_div_right (Nat.le_of_lt h)

/-- The top two of three words. -/
theorem div64_3 {a b c : Nat} (hc : c < 2 ^ 64) : (a * 2 ^ 128 + b * 2 ^ 64 + c) / 2 ^ 64 = a * 2 ^ 64 + b := by
  have e : a * 2 ^ 128 + b * 2 ^ 64 + c = c + 2 ^ 64 * (a * 2 ^ 64 + b) := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
    generalize (2 : Nat) ^ 64 = W
    rw [Nat.mul_add]; ac_rfl
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hc, Nat.zero_add]

/-- The top of two words. -/
theorem div64_2 {a c : Nat} (hc : c < 2 ^ 64) : (a * 2 ^ 64 + c) / 2 ^ 64 = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hc, Nat.zero_add]

/-- The top word of `m` of `w ≥ 1` words. -/
theorem wv_top1 (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 1 ≤ w) :
    wv m B e w / 2 ^ (64 * (w - 1)) = (word m B (e + 8 * (w - 1))).toNat := by
  rw [wv_split1 m B e hw, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (wv_lt m B e (w - 1)), Nat.zero_add]

/-- The top three words of `x 2^64`, for `x` of `w ≥ 2` words: its top
words and, for `w ≥ 3`, its word `w - 3`. -/
theorem wv_top3 (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 2 ≤ w) :
    wv m B e w * 2 ^ 64 / 2 ^ (64 * (w - 2)) = (word m B (e + 8 * (w - 1))).toNat * 2 ^ 128 +
      (word m B (e + 8 * (w - 2))).toNat * 2 ^ 64 + (if w = 2 then 0 else (word m B (e + 8 * w - 24)).toNat) := by
  have h1 := wv_split2 m B e hw
  by_cases h2 : w = 2
  · subst h2
    rw [h1]
    simp only [↓reduceIte]
    generalize (word m B (e + 8 * (2 - 1))).toNat = b
    generalize (word m B (e + 8 * (2 - 2))).toNat = a
    rw [show wv m B e (2 - 2) = 0 from rfl, show 64 * (2 - 2) = 0 from rfl, show 64 * (2 - 1) = 64 from rfl,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.add_zero, Nat.div_one, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
    generalize (2 : Nat) ^ 64 = W
    rw [Nat.add_mul, Nat.mul_assoc]
  · simp only [h2, ↓reduceIte]
    have h0 := wv_split1 m B e (show 1 ≤ w - 2 by omega_arith)
    have hl := wv_lt m B e (w - 2 - 1)
    rw [show e + 8 * (w - 2 - 1) = e + 8 * w - 24 by omega_arith] at h0
    have p1 : 2 ^ (64 * (w - 1)) = 2 ^ (64 * (w - 2 - 1)) * 2 ^ 128 := by
      rw [← Nat.pow_add]; congr 1; omega_arith
    have p2 : 2 ^ (64 * (w - 2)) = 2 ^ (64 * (w - 2 - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega_arith
    rw [p2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 64), h1, h0, p1, p2]
    generalize 2 ^ (64 * (w - 2 - 1)) = P at hl ⊢
    generalize (word m B (e + 8 * (w - 1))).toNat = a
    generalize (word m B (e + 8 * (w - 2))).toNat = b
    generalize (word m B (e + 8 * w - 24)).toNat = c
    generalize wv m B e (w - 2 - 1) = l at hl ⊢
    have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    rw [show a * (P * 2 ^ 128) + b * (P * 2 ^ 64) + (c * P + l) = l + P * (a * 2 ^ 128 + b * 2 ^ 64 + c) by
      rw [Nat.mul_add, Nat.mul_add]; ac_rfl,
      Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The top two words of `m` of `w ≥ 2` words. -/
theorem wv_top2 (m : Mem) (B : Addr) (e : Nat) {w : Nat} (hw : 2 ≤ w) :
    wv m B e w * 2 ^ 64 / 2 ^ (64 * (w - 1)) =
      (word m B (e + 8 * (w - 1))).toNat * 2 ^ 64 + (word m B (e + 8 * (w - 2))).toNat := by
  have h := wv_split2 m B e hw
  have hl := wv_lt m B e (w - 2)
  have e1 : 2 ^ (64 * (w - 1)) = 2 ^ (64 * (w - 2)) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega_arith
  rw [e1, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 64), h, e1]
  generalize 2 ^ (64 * (w - 2)) = P at hl ⊢
  generalize (word m B (e + 8 * (w - 1))).toNat = a
  generalize (word m B (e + 8 * (w - 2))).toNat = b
  generalize wv m B e (w - 2) = l at hl ⊢
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  rw [show a * (P * 2 ^ 64) + b * P + l = l + P * (a * 2 ^ 64 + b) by rw [Nat.mul_add]; ac_rfl,
    Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The estimate of a step's quotient: `min(⌊U / D⌋, 2^64 - 1)` for the top
three words `U` of `X 2^64` and the top two `D` of `M`, of `w` words. -/
def r2dQ (X M w : Nat) : Nat := min (X * 2 ^ 64 / 2 ^ (64 * (w - 2)) / (M * 2 ^ 64 / 2 ^ (64 * (w - 1)))) (2 ^ 64 - 1)

theorem r2dQ_K {w : Nat} (hw : 2 ≤ w) : 64 * (w - 1) = 64 * (w - 2) + 64 := by omega_arith

/-- The estimate is within one of the quotient (`WordStep.qhat3_norm`), for
`X < M` and `M`'s top word at least `2^63`; and `U < (2^64 + 1) D`, and the
2-by-1 estimate from `U`'s and `D`'s top words is at most 2 above it. -/
theorem r2dQ_norm {X M w : Nat} (hw : 2 ≤ w) (hXM : X < M) (hd : 2 ^ 63 ≤ M / 2 ^ (64 * (w - 1))) :
    X * 2 ^ 64 / 2 ^ (64 * (w - 2)) < (2 ^ 64 + 1) * (M * 2 ^ 64 / 2 ^ (64 * (w - 1))) ∧
      r2dQ X M w ≤ min (X * 2 ^ 64 / 2 ^ (64 * (w - 2)) / 2 ^ 64 / (M * 2 ^ 64 / 2 ^ (64 * (w - 1)) / 2 ^ 64))
        (2 ^ 64 - 1) ∧
      min (X * 2 ^ 64 / 2 ^ (64 * (w - 2)) / 2 ^ 64 / (M * 2 ^ 64 / 2 ^ (64 * (w - 1)) / 2 ^ 64)) (2 ^ 64 - 1) ≤
        r2dQ X M w + 2 ∧
      X * 2 ^ 64 / M ≤ r2dQ X M w ∧ r2dQ X M w ≤ X * 2 ^ 64 / M + 1 := by
  have e : ∀ Y, Y * 2 ^ 64 / 2 ^ (64 * (w - 2) + 64) = Y / 2 ^ (64 * (w - 2)) := fun Y => by
    rw [Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 64)]
  have hd' : 2 ^ 63 ≤ M * 2 ^ 64 / 2 ^ (64 * (w - 2) + 64) / 2 ^ 64 := by
    rw [e, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← r2dQ_K hw]; exact hd
  have h := WordStep.qhat3_norm (P := 2 ^ 64) (K := 64 * (w - 2)) (Nat.two_pow_pos 64) hXM hd'
  rw [← r2dQ_K hw] at h
  exact h

/-! ## The pieces of a step -/

/-- The registers of a step after `bases`. -/
structure StepRegs (t : State) (B : Addr) (w : Nat) : Prop where
  x9 : t.gpr .x9 = off B (slot w aN)
  x11 : t.gpr .x11 = off B (slot w aR2)
  x6 : t.gpr .x6 = off B (slot w aTmp)
  x12 : t.gpr .x12 = BitVec.ofNat 64 w
  x7 : t.gpr .x7 = 0

theorem StepRegs.keep {t t' : State} {B : Addr} {w : Nat} (h : StepRegs t B w) {rs : List Reg} (k : Keep rs t t')
    (h9 : Reg.x9 ∉ rs := by decide) (h11 : Reg.x11 ∉ rs := by decide)
    (h6 : Reg.x6 ∉ rs := by decide) (h12 : Reg.x12 ∉ rs := by decide) (h7 : Reg.x7 ∉ rs := by decide) :
    StepRegs t' B w :=
  ⟨(k.gpr .x9 h9).trans h.x9, (k.gpr .x11 h11).trans h.x11,
    (k.gpr .x6 h6).trans h.x6, (k.gpr .x12 h12).trans h.x12, (k.gpr .x7 h7).trans h.x7⟩

/-- `bases`: the registers of a step. -/
theorem r2dBasesRun_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) : WP isa (.block R2Div.bases) t fun t' => (StepRegs t' B w ∧ t'.mem = t.mem) ∧
      Keep [.x6, .x7, .x9, .x11, .x12] t t' := by
  have hs := hg.scr
  have hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; have := slot_le (w := w) (show 7 < 8 by decide); omega_arith)
  refine WP.keep [.x6, .x7, .x9, .x11, .x12] (Q := fun t' => StepRegs t' B w ∧ t'.mem = t.mem)
    (WP.mono (Q := fun (t' : State) => (t'.gpr .x9 = off B (slot w aN) ∧
        t'.gpr .x11 = off B (slot w aR2) ∧ t'.gpr .x6 = off B (slot w aTmp) ∧ t'.gpr .x12 = BitVec.ofNat 64 w ∧
        t'.gpr .x7 = 0) ∧ t'.mem = t.mem) ?_ fun t' ⟨⟨a, b, c, d, e⟩, g⟩ => ⟨⟨a, b, c, d, e⟩, g⟩)
    (by decide) (by decide) (by decide +kernel)
  brun [R2Div.bases, hg.x0, hdr_enc (show sArr aN < 32 by decide),
    hdr_enc (show sArr aR2 < 32 by decide), hdr_enc (show sArr aTmp < 32 by decide),
    hdr_enc (show sW < 32 by decide), hl (sArr aN) (by decide),
    hl (sArr aR2) (by decide), hl (sArr aTmp) (by decide), hl sW (by decide),
    hg.hdr.harr aN (by decide), hg.hdr.harr aR2 (by decide),
    hg.hdr.harr aTmp (by decide), hg.hdr.hw]

/-- `bases` and `quot`: the registers, `q̂₀` in `x1`, and `x`'s and `m`'s top
words in `x2` and `x5`. -/
theorem r2dHead_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hu : (word t.mem B (slot w aR2 + 8 * (w - 1))).toNat ≤ (word t.mem B (slot w aN + 8 * (w - 1))).toNat)
    (hd : 2 ^ 63 ≤ (word t.mem B (slot w aN + 8 * (w - 1))).toNat)
    (hv : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / (word t.mem B (slot w aN + 8 * (w - 1))).toNat - 2 ^ 64) :
    WP isa (.block (R2Div.bases ++ quot)) t fun t' => StepRegs t' B w ∧
      t'.gpr .x1 = BitVec.ofNat 64 (min (((word t.mem B (slot w aR2 + 8 * (w - 1))).toNat * 2 ^ 64 +
        (word t.mem B (slot w aR2 + 8 * (w - 2))).toNat) / (word t.mem B (slot w aN + 8 * (w - 1))).toNat)
          (2 ^ 64 - 1)) ∧
      t'.gpr .x2 = word t.mem B (slot w aR2 + 8 * (w - 1)) ∧ t'.gpr .x5 = word t.mem B (slot w aN + 8 * (w - 1)) ∧
      t'.mem = t.mem ∧ Keep mmRegs t t' := by
  have hs := hg.scr
  have sl : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  rw [WP.block_append_iff]
  refine WP.mono (r2dBasesRun_ok hg hZ) fun t₁ ⟨⟨hr, hm₁⟩, k₁⟩ => ?_
  have hs₁ := hs.congr k₁.wr
  rw [← hm₁] at hu hd hv
  refine WP.mono (r2dQuot_ok hs₁ hr.x11 hr.x9 hr.x12 hr.x6 hr.x7 hw hw' (by have := sl aR2 (by decide); omega_arith)
    (by have := sl aN (by decide); omega_arith) (by have := sl aTmp (by decide); omega_arith) hu hd hv)
    fun t' ⟨h1, h2, h5, hm, k⟩ => ⟨hr.keep k, by rw [h1, hm₁], by rw [h2, hm₁], by rw [h5, hm₁], by rw [hm, hm₁],
      (k₁.trans k).mono (by decide)⟩

/-- `8 w - 24` added to an offset `e ≥ 8`, as `quot3Load` computes it. -/
theorem off_w24 (B : Addr) {e w : Nat} (he : 8 ≤ e) (hw : 2 ≤ w) (hw' : w < 2 ^ 61) :
    off B e + (BitVec.ofNat 64 w <<< 3 - BitVec.ofNat 64 24) = off B (e + 8 * w - 24) := by
  rw [r2d_ofNat_shl3 hw']
  apply BitVec.eq_of_toNat_eq
  have := B.isLt
  simp only [off, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_arith

/-- `w - 2` is zero iff `w = 2`, as `quot3Load` tests it. -/
theorem w2_test {w : Nat} (hw : 2 ≤ w) (hw' : w < 2 ^ 61) :
    decide ((BitVec.ofNat 64 w - BitVec.ofNat 64 2 &&& BitVec.ofNat 64 w - BitVec.ofNat 64 2) = 0) = decide (w = 2) := by
  rw [BitVec.and_self]
  apply decide_eq_decide.mpr
  rw [BitVec.sub_eq_iff_eq_add, show (0 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 2 from rfl]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith : w < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)] at this
    exact this
  · rintro rfl; rfl

/-- `quot3Load`: `u₁ = x[w - 2]` (`x3`), `u₀ = x[w - 3]` or 0 for `w = 2`
(`x4`), and `dₗ = m[w - 2]` (`x15`). -/
theorem quot3Load_ok {t : State} {B : Addr} {Z w eX eM : Nat} (hs : Scr t B Z)
    (h11 : t.gpr .x11 = off B eX) (h9 : t.gpr .x9 = off B eM) (h12 : t.gpr .x12 = BitVec.ofNat 64 w)
    (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hX8 : 8 ≤ eX) (hM8 : 8 ≤ eM) (hX : eX + 8 * w ≤ Z) (hM : eM + 8 * w ≤ Z) :
    WP isa (.block quot3Load) t fun t' => (t'.gpr .x3 = word t.mem B (eX + 8 * (w - 2)) ∧
      t'.gpr .x4 = (if w = 2 then 0 else word t.mem B (eX + 8 * w - 24)) ∧
      t'.gpr .x15 = word t.mem B (eM + 8 * (w - 2)) ∧ t'.mem = t.mem) ∧
      Keep [.x3, .x4, .x13, .x14, .x15, .x16, .x17] t t' := by
  have hn := hs.nowrap
  have e1 : eX + 8 * w - 24 + 8 = eX + 8 * (w - 2) := by omega_arith
  have e2 : eM + 8 * w - 24 + 8 = eM + 8 * (w - 2) := by omega_arith
  refine WP.keep _ ?_ (by decide) (by decide) (by decide +kernel)
  brun [quot3Load, h11, h9, h12, off_w24 B hX8 hw (show w < 2 ^ 61 by omega_arith),
    off_w24 B hM8 hw (show w < 2 ^ 61 by omega_arith), e1, e2, r2d_exec_tst, r2d_exec_cselc, CondCode.holds,
    w2_test hw (show w < 2 ^ 61 by omega_arith), hs.ld (show eX + 8 * (w - 2) + 8 ≤ Z by omega_arith),
    hs.ld (show eX + 8 * w - 24 + 8 ≤ Z by omega_arith), hs.ld (show eM + 8 * (w - 2) + 8 ≤ Z by omega_arith)]
  by_cases h2 : w = 2
  · subst h2; simp
  · simp [h2]

/-- `quot3`, after `quot` (`q̂₀` in `x1`, `x`'s and `m`'s top words `u₂` and
`d` in `x2` and `x5`), for the top three words `U` of `x 2^64` and the top
two `D` of `m`: `min(⌊U / D⌋, 2^64 - 1)` in `x1`. -/
theorem r2dQuot3Gen_ok {t : State} {B : Addr} {Z w eX eM U D : Nat} (hs : Scr t B Z)
    (h11 : t.gpr .x11 = off B eX) (h9 : t.gpr .x9 = off B eM) (h12 : t.gpr .x12 = BitVec.ofNat 64 w)
    (h7 : t.gpr .x7 = 0) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hX8 : 8 ≤ eX) (hM8 : 8 ≤ eM) (hX : eX + 8 * w ≤ Z)
    (hM : eM + 8 * w ≤ Z) {u2 d : BitVec 64}
    (h2 : t.gpr .x2 = u2) (h5 : t.gpr .x5 = d) (hd : 2 ^ 63 ≤ d.toNat)
    (hU : U = u2.toNat * 2 ^ 128 + (word t.mem B (eX + 8 * (w - 2))).toNat * 2 ^ 64 +
      (if w = 2 then 0 else (word t.mem B (eX + 8 * w - 24)).toNat))
    (hD : D = d.toNat * 2 ^ 64 + (word t.mem B (eM + 8 * (w - 2))).toNat)
    (hUD : U < (2 ^ 64 + 1) * D)
    (h1 : t.gpr .x1 = BitVec.ofNat 64 (min ((u2.toNat * 2 ^ 64 + (word t.mem B (eX + 8 * (w - 2))).toNat) / d.toNat)
      (2 ^ 64 - 1)))
    (hle : min (U / D) (2 ^ 64 - 1) ≤ min (U / 2 ^ 64 / (D / 2 ^ 64)) (2 ^ 64 - 1))
    (hge : min (U / 2 ^ 64 / (D / 2 ^ 64)) (2 ^ 64 - 1) ≤ min (U / D) (2 ^ 64 - 1) + 2) :
    WP isa (.block quot3) t fun t' => ((t'.gpr .x1).toNat = min (U / D) (2 ^ 64 - 1) ∧ t'.mem = t.mem) ∧
      Keep [.x1, .x2, .x3, .x4, .x13, .x14, .x15, .x16, .x17] t t' := by
  have l1 := (word t.mem B (eX + 8 * (w - 2))).isLt
  have hU2 : U / 2 ^ 64 = u2.toNat * 2 ^ 64 + (word t.mem B (eX + 8 * (w - 2))).toNat := by
    rw [hU]; split
    · exact div64_3 (by decide)
    · exact div64_3 (BitVec.isLt _)
  have hD2 : D / 2 ^ 64 = d.toNat := by rw [hD]; exact div64_2 (BitVec.isLt _)
  have hD0 : 0 < D := by
    rw [hD]; exact Nat.lt_of_lt_of_le (Nat.mul_pos (by omega_arith) (Nat.two_pow_pos 64)) (Nat.le_add_right _ _)
  rw [hU2, hD2] at hle hge
  unfold quot3
  refine WP.block_append (WP.mono (quot3Load_ok hs h11 h9 h12 hw hw' hX8 hM8 hX hM) fun t₁ ⟨⟨h3, h4, h15, hm₁⟩, k₁⟩ => ?_)
  have q0 : (t₁.gpr .x1).toNat = min ((u2.toNat * 2 ^ 64 + (word t.mem B (eX + 8 * (w - 2))).toNat) / d.toNat)
      (2 ^ 64 - 1) := by
    rw [k₁.gpr .x1 (by decide), h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (by decide))]
  refine WP.mono (quot3Core_ok t₁ ((k₁.gpr .x7 (by decide)).trans h7) (U := U) (D := D) ?_ ?_ hD0 hUD
    (by rw [q0]; exact hle) (by rw [q0]; exact hge)) fun t' ⟨⟨ht1, hm⟩, k⟩ =>
      ⟨⟨ht1, by rw [hm, hm₁]⟩, (k₁.trans k).mono (by decide)⟩
  · have e4 : (t₁.gpr .x4).toNat = if w = 2 then 0 else (word t.mem B (eX + 8 * w - 24)).toNat := by
      rw [h4]; exact apply_ite BitVec.toNat _ _ _
    rw [k₁.gpr .x2 (by decide), h2, h3, e4, hU]
  · rw [k₁.gpr .x5 (by decide), h5, h15, hD]

/-- `quot3`, after `quot`: `q̂ = r2dQ X M w` in `x1`, for `X < M` of `w`
words at `x11` and `x9` and `M`'s top word at least `2^63`. -/
theorem r2dQuot3_ok {t : State} {B : Addr} {Z w eX eM : Nat} (hs : Scr t B Z)
    (h11 : t.gpr .x11 = off B eX) (h9 : t.gpr .x9 = off B eM) (h12 : t.gpr .x12 = BitVec.ofNat 64 w)
    (h7 : t.gpr .x7 = 0) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hX8 : 8 ≤ eX) (hM8 : 8 ≤ eM) (hX : eX + 8 * w ≤ Z)
    (hM : eM + 8 * w ≤ Z)
    (h1 : t.gpr .x1 = BitVec.ofNat 64 (min (((word t.mem B (eX + 8 * (w - 1))).toNat * 2 ^ 64 +
        (word t.mem B (eX + 8 * (w - 2))).toNat) / (word t.mem B (eM + 8 * (w - 1))).toNat) (2 ^ 64 - 1)))
    (h2 : t.gpr .x2 = word t.mem B (eX + 8 * (w - 1))) (h5 : t.gpr .x5 = word t.mem B (eM + 8 * (w - 1)))
    (hXM : wv t.mem B eX w < wv t.mem B eM w) (hd : 2 ^ 63 ≤ (word t.mem B (eM + 8 * (w - 1))).toNat) :
    WP isa (.block quot3) t fun t' =>
      ((t'.gpr .x1).toNat = r2dQ (wv t.mem B eX w) (wv t.mem B eM w) w ∧ t'.mem = t.mem) ∧
      Keep [.x1, .x2, .x3, .x4, .x13, .x14, .x15, .x16, .x17] t t' := by
  have hd' : 2 ^ 63 ≤ wv t.mem B eM w / 2 ^ (64 * (w - 1)) := by
    rw [wv_top1 t.mem B eM (by omega_arith)]; exact hd
  obtain ⟨hUD, hle, hge, -, -⟩ := r2dQ_norm hw hXM hd'
  exact r2dQuot3Gen_ok hs h11 h9 h12 h7 hw hw' hX8 hM8 hX hM h2 h5 hd (wv_top3 t.mem B eX hw)
    (wv_top2 t.mem B eM hw) hUD h1 hle hge

/-! ## Adding `m` back -/

/-- What `addBack` does (`r2dAddBack_ok`): `m` (the `w` words at `x9`) added
to the `w + 1` words `t` of `x` (at `x11`) if `t` is negative. -/
def AddBackSpec (ab : Prog isa) : Prop :=
  ∀ {s : State} {B : Addr} {Z w eA eM : Nat}, Scr s B Z → s.gpr .x11 = off B eA → s.gpr .x9 = off B eM →
    s.gpr .x12 = BitVec.ofNat 64 w → s.gpr .x7 = 0 → 1 ≤ w → w < 2 ^ 31 → eA + 8 * (w + 1) ≤ Z →
    eM + 8 * w ≤ Z → (eA + 8 * (w + 1) ≤ eM ∨ eM + 8 * w ≤ eA) →
    WP isa ab s fun t => ∃ c : Bool,
      wv t.mem B eA (w + 1) + 2 ^ (64 * (w + 1)) * c.toNat =
        wv s.mem B eA (w + 1) + (if 2 ^ (64 * (w + 1)) / 2 ≤ wv s.mem B eA (w + 1) then wv s.mem B eM w else 0) ∧
      Outside B eA (8 * (w + 1)) s.mem t.mem ∧ Keep [.x3, .x4, .x13, .x14, .x15, .x16, .x17] s t

theorem addBack_spec : AddBackSpec addBack := r2dAddBack_ok

/-- `signTest`: the sign of `t` into `x3`. -/
theorem signTest_ok {s : State} {B : Addr} {Z w eA : Nat} (hs : Scr s B Z) (h11 : s.gpr .x11 = off B eA)
    (h12 : s.gpr .x12 = BitVec.ofNat 64 w) (hw' : w < 2 ^ 31) (hA : eA + 8 * (w + 1) ≤ Z) :
    WP isa (.block signTest) s fun t =>
      (t.gpr .x3 = BitVec.ofNat 64 (decide (2 ^ 63 ≤ (word s.mem B (eA + 8 * w)).toNat)).toNat ∧ t.mem = s.mem) ∧
        Keep [.x3, .x13] s t := by
  have hn := hs.nowrap
  refine WP.keep [.x3, .x13] (Q := fun t =>
      t.gpr .x3 = BitVec.ofNat 64 (decide (2 ^ 63 ≤ (word s.mem B (eA + 8 * w)).toNat)).toNat ∧ t.mem = s.mem)
    ?_ (by decide) (by decide) (by decide +kernel)
  refine WP.mono (Q := fun (t : State) => t.gpr .x3 = word s.mem B (eA + 8 * w) >>> 63 ∧ t.mem = s.mem) ?_
    fun t ⟨h3, hm⟩ => ⟨by rw [h3, shr63_toNat], hm⟩
  brun [signTest, h11, h12, r2d_ofNat_shl3 (show w < 2 ^ 61 by omega_arith), hs.ld (show eA + 8 * w + 8 ≤ Z by omega_arith)]

/-- `addBackPub` does what `addBack` does: when `t` is not negative, `addBack`
adds nothing, and `addBackPub` skips it. -/
theorem addBackPub_spec : AddBackSpec addBackPub := by
  intro s B Z w eA eM hs h11 h9 h12 h7 hw hw' hA hM sM
  unfold addBackPub
  refine WP.seq (WP.mono (signTest_ok hs h11 h12 hw' hA) fun t₁ ⟨⟨h3, hm₁⟩, k₁⟩ => ?_)
  have hT : (2 ^ (64 * (w + 1)) / 2 ≤ wv s.mem B eA (w + 1)) ↔ 2 ^ 63 ≤ (word s.mem B (eA + 8 * w)).toNat :=
    (decide_eq_decide.mp (sign_top s.mem B eA w)).symm
  by_cases hneg : 2 ^ 63 ≤ (word s.mem B (eA + 8 * w)).toNat
  · refine WP.ite false (by rw [eval_zero, h3, decide_eq_true hneg]; rfl) (by simp) fun _ => ?_
    refine WP.mono (addBack_spec (hs.congr k₁.wr) ((k₁.gpr .x11 (by decide)).trans h11)
      ((k₁.gpr .x9 (by decide)).trans h9) ((k₁.gpr .x12 (by decide)).trans h12)
      ((k₁.gpr .x7 (by decide)).trans h7) hw hw' hA hM sM) fun t ⟨c, hv, o, k⟩ =>
      ⟨c, by rw [hm₁] at hv; exact hv, by rw [← hm₁]; exact o, (k₁.trans k).mono (by decide)⟩
  · refine WP.ite true (by rw [eval_zero, h3, decide_eq_false hneg]; rfl) (fun _ => ?_) (by simp)
    refine WP.block_nil ⟨false, ?_, by rw [hm₁]; exact Outside.refl _ _ _ _, k₁.mono (by decide)⟩
    simp only [hT, hneg, ↓reduceIte, hm₁, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]

/-! ## A step -/

/-- A step's first pieces: `t = x 2^64 - q̂ m` in place of `x`, its `w + 1`
words, with a borrow `b`, for `q̂ = r2dQ X M w`. -/
theorem r2dStepPre_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D : Nat} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv t.mem B (slot w aN) w = M)
    (hD : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D) (hd : 2 ^ 63 ≤ D)
    (hv : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv t.mem B (slot w aR2) w < M) :
    WP isa (seqs [.block (R2Div.bases ++ quot), .block quot3, mulSub]) t fun t₃ =>
      Good t₃ B Z w minv ∧ StepRegs t₃ B w ∧ wv t₃.mem B (slot w aN) w = M ∧
      (∃ b : Bool, wv t₃.mem B (slot w aR2) (w + 1) + r2dQ (wv t.mem B (slot w aR2) w) M w * M =
        2 ^ 64 * wv t.mem B (slot w aR2) w + 2 ^ (64 * (w + 1)) * b.toNat) ∧
      Arrays B w [aR2] t.mem t₃.mem ∧ Keep mmRegs t t₃ := by
  have hs := hg.scr
  have hn := hs.nowrap
  have sl : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  have lM := sl aN (by decide)
  have lX := sl aR2 (by decide)
  have sXM := slot_sep (w := w) (show aR2 ≠ aN by decide)
  have h8X : 8 ≤ slot w aR2 := by have := hdr_lt_slot w aR2 (show 0 < 32 by decide); omega_arith
  have h8M : 8 ≤ slot w aN := by have := hdr_lt_slot w aN (show 0 < 32 by decide); omega_arith
  have hu := r2d_top_le (m := t.mem) (B := B) (by omega_arith : 1 ≤ w) (hM ▸ hX)
  simp only [seqs]
  refine WP.seq (WP.mono (r2dHead_ok hg hZ hw hw' hu (by rw [hD]; exact hd) (by rw [hv, hD]))
    fun t₁ ⟨r₁, h1, h2, h5, hm₁, k₁⟩ => ?_)
  have hs₁ := hs.congr k₁.wr
  rw [← hm₁] at h1 h2 h5
  refine WP.seq (WP.mono (r2dQuot3_ok hs₁ r₁.x11 r₁.x9 r₁.x12 r₁.x7 hw hw' h8X h8M (by omega_arith) (by omega_arith)
    h1 h2 h5 (by rw [hm₁, hM]; exact hX) (by rw [hm₁, hD]; exact hd)) fun t₂ ⟨⟨hq₂, hm₂⟩, k₂⟩ => ?_)
  rw [hm₁, hM] at hq₂
  have r₂ := r₁.keep k₂
  have hs₂ := hs₁.congr k₂.wr
  generalize hXv : wv t.mem B (slot w aR2) w = X at hX hq₂ ⊢
  generalize hQ : r2dQ X M w = q at hq₂ ⊢
  have hqB : q < 2 ^ 64 := by rw [← hQ]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  refine WP.mono (mulSub_ok hs₂ r₂.x11 r₂.x9 r₂.x12 r₂.x7 (by rw [← hq₂, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hqB
    (by omega_arith) hw' (by omega_arith) (by omega_arith) (by omega_arith)) fun t₃ ⟨b, hv₃, o₃, k₃⟩ => ?_
  rw [hm₂, hm₁, hM, hXv] at hv₃
  have kk : Keep mmRegs t t₃ := ((k₁.trans k₂).trans k₃).mono (by decide)
  have ha : Arrays B w [aR2] t.mem t₃.mem := by
    rw [← hm₁, ← hm₂]
    exact Arrays.of_outside (List.mem_singleton_self _) o₃ (Nat.le_refl _) (by omega_arith)
  exact ⟨⟨hs₂.congr k₃.wr, (kk.gpr .x0 (by decide)).trans hg.x0, ha.hdr hg.hdr⟩, r₂.keep k₃,
    by rw [o₃.wv (by omega_arith) (by omega_arith), hm₂, hm₁, hM], ⟨b, hv₃⟩, ha, kk⟩

/-- The end of a step: `m` added back to `t = x 2^64 - q̂ m` by `ab`, which
does what `addBack` does, for `q ≤ q̂ ≤ q + 1` (`WordStep.wordStepQ1_val`):
`x 2^64 mod m` in `x`. -/
theorem r2dStepFin_ok {ab : Prog isa} (hab : AddBackSpec ab) {t : State} {B : Addr} {Z w : Nat}
    {minv : BitVec 64} {M X q : Nat} (hg : Good t B Z w minv) (r : StepRegs t B w)
    (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31) (hM : wv t.mem B (slot w aN) w = M) (hXM : X < M)
    (hge : X * 2 ^ 64 / M ≤ q) (hle : q ≤ X * 2 ^ 64 / M + 1)
    (hT : ∃ b : Bool, wv t.mem B (slot w aR2) (w + 1) + q * M = 2 ^ 64 * X + 2 ^ (64 * (w + 1)) * b.toNat) :
    WP isa ab t fun t' => Good t' B Z w minv ∧ wv t'.mem B (slot w aR2) w = X * 2 ^ 64 % M ∧
      Arrays B w [aR2] t.mem t'.mem ∧ Keep [.x3, .x4, .x13, .x14, .x15, .x16, .x17] t t' := by
  have hs := hg.scr
  have hn := hs.nowrap
  have sl : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  have lM := sl aN (by decide)
  have lX := sl aR2 (by decide)
  have sXM := slot_sep (w := w) (show aR2 ≠ aN by decide)
  have hMB : M < 2 ^ (64 * w) := hM ▸ wv_lt _ _ _ _
  obtain ⟨b, hT⟩ := hT
  refine WP.mono (hab hs r.x11 r.x9 r.x12 r.x7 hw hw' (by omega_arith) (by omega_arith) (by omega_arith))
    fun t' ⟨c, hv, o, k⟩ => ?_
  rw [hM] at hv
  have hW : 2 * M < 2 ^ (64 * (w + 1)) / 2 := by
    rw [pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
    have : 2 ^ (64 * w) ≤ 2 ^ (64 * w) * 2 ^ 62 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [show (2 : Nat) ^ 63 = 2 * 2 ^ 62 from rfl]
    omega_arith
  have hT2 : wv t'.mem B (slot w aR2) (w + 1) = X * 2 ^ 64 % M :=
    WordStep.wordStepQ1_val (W := 2 ^ (64 * (w + 1))) (by omega_arith) hW hge hle (wv_lt _ _ _ _) (Bool.toNat_lt b)
      (by rw [Nat.mul_comm X]; exact hT) (wv_lt _ _ _ _) (Bool.toNat_lt c) hv
  have hMod : X * 2 ^ 64 % M < 2 ^ (64 * w) := Nat.lt_trans (Nat.mod_lt _ (by omega_arith)) hMB
  have ha : Arrays B w [aR2] t.mem t'.mem :=
    Arrays.of_outside (List.mem_singleton_self _) o (Nat.le_refl _) (by omega_arith)
  refine ⟨⟨hs.congr k.wr, (k.gpr .x0 (by decide)).trans hg.x0, ha.hdr hg.hdr⟩, ?_, ha, k⟩
  rw [wv_low_top t'.mem B (slot w aR2) w (by rw [hT2]; exact hMod), hT2]

/-- `x := x 2^64 mod m` by a step whose `ab` does what `addBack` does: `x < m`
(array `aR2`) for `m` (array `aN`) of `w ≥ 2` words, its top word
`D ≥ 2^63`, and `v` for `D` in the first word of `aTmp`. -/
theorem r2dStepWith_ok {ab : Prog isa} (hab : AddBackSpec ab) {t : State} {B : Addr} {Z w : Nat}
    {minv : BitVec 64} {M D : Nat} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv t.mem B (slot w aN) w = M)
    (hD : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D) (hd : 2 ^ 63 ≤ D)
    (hv : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv t.mem B (slot w aR2) w < M) :
    WP isa (seqs [.block (R2Div.bases ++ quot), .block quot3, mulSub, ab]) t fun t' =>
      Good t' B Z w minv ∧
      wv t'.mem B (slot w aR2) w = wv t.mem B (slot w aR2) w * 2 ^ 64 % M ∧
      Arrays B w [aAcc, aR2] t.mem t'.mem ∧ Keep mmRegs t t' := by
  have hd' : 2 ^ 63 ≤ M / 2 ^ (64 * (w - 1)) := by
    rw [← hM, wv_top1 t.mem B _ (by omega_arith), hD]; exact hd
  obtain ⟨-, -, -, hge, hle⟩ := r2dQ_norm hw hX hd'
  refine wp_seqs_append (a := [.block (R2Div.bases ++ quot), .block quot3, mulSub]) (b := [ab]) (by simp) (by simp)
    (WP.mono (r2dStepPre_ok hg hZ hw hw' hM hD hd hv hX) fun t₃ ⟨g₃, r₃, M₃, hT, a₃, k₃⟩ => ?_)
  refine WP.mono (r2dStepFin_ok hab g₃ r₃ hZ (by omega_arith) hw' M₃ hX hge hle hT) fun t' ⟨g', hx, a', k'⟩ =>
    ⟨g', hx, (a₃.trans a').mono (fun j hj => by simp only [List.mem_singleton] at hj; subst hj; decide),
      (k₃.trans k').mono (by decide)⟩

/-- `step`: `x := x 2^64 mod m` (`r2dStepWith_ok`). -/
theorem r2dStep_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D : Nat} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv t.mem B (slot w aN) w = M)
    (hD : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D) (hd : 2 ^ 63 ≤ D)
    (hv : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv t.mem B (slot w aR2) w < M) :
    WP isa step t fun t' => Good t' B Z w minv ∧
      wv t'.mem B (slot w aR2) w = wv t.mem B (slot w aR2) w * 2 ^ 64 % M ∧
      Arrays B w [aAcc, aR2] t.mem t'.mem ∧ Keep mmRegs t t' :=
  r2dStepWith_ok addBack_spec hg hZ hw hw' hM hD hd hv hX

/-- `stepPub`: `x := x 2^64 mod m` (`r2dStepWith_ok`). -/
theorem r2dStepPub_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D : Nat} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv t.mem B (slot w aN) w = M)
    (hD : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D) (hd : 2 ^ 63 ≤ D)
    (hv : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv t.mem B (slot w aR2) w < M) :
    WP isa stepPub t fun t' => Good t' B Z w minv ∧
      wv t'.mem B (slot w aR2) w = wv t.mem B (slot w aR2) w * 2 ^ 64 % M ∧
      Arrays B w [aAcc, aR2] t.mem t'.mem ∧ Keep mmRegs t t' :=
  r2dStepWith_ok addBackPub_spec hg hZ hw hw' hM hD hd hv hX

/-! ## A step with a word below `x` -/

/-- `r2dQ X M w` is within one of the quotient of `x 2^64 + u`, `u` a word,
for `w ≥ 3`: `u` is below the three words of `x 2^64 + u` it is estimated
from (`WordStep.shift_u`, `WordStep.qhat3_div` with `P = 2^64`). -/
theorem r2dQ_div {X M w u : Nat} (hw : 3 ≤ w) (hu : u < 2 ^ 64) (hXM : X < M)
    (hd : 2 ^ 63 ≤ M / 2 ^ (64 * (w - 1))) :
    (X * 2 ^ 64 + u) / M ≤ r2dQ X M w ∧ r2dQ X M w ≤ (X * 2 ^ 64 + u) / M + 1 := by
  have e1 : 64 * (w - 2) + 64 = 64 * (w - 3) + 128 := by omega_arith
  have e2 : 64 * (w - 3) + 64 = 64 * (w - 2) := by omega_arith
  have e3 : 64 * (w - 2) + 64 = 64 * (w - 1) := by omega_arith
  have hYM : X * 2 ^ 64 + u < M * 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt hXM)
    rw [Nat.succ_mul] at this
    omega_arith
  have hd' : 2 ^ 63 ≤ M * 2 ^ 64 / 2 ^ (64 * (w - 2) + 64) / 2 ^ 64 := by
    rw [e3, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 * (w - 1) + 64 = 64 * (w - 1) + 64 from rfl,
      Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 64)]
    exact hd
  obtain ⟨-, -, -, hge, hle⟩ := WordStep.qhat3_div (Y := X * 2 ^ 64 + u) (M := M) (P := 2 ^ 64)
    (K := 64 * (w - 2)) (Nat.two_pow_pos 64) hYM hd'
  have hs := WordStep.shift_u (X := X) (u := u) (z := 64) (K := 64 * (w - 3)) (Nat.le_refl _) hu
  have e4 : 64 * (w - 3) + 128 = 64 * (w - 1) := by omega_arith
  rw [e1, hs, e2, e4] at hge hle
  exact ⟨hge, hle⟩

/-- `stepU`: `x := (x 2^64 + u) mod m` for `u` in `x10`, `x < m` the `w ≥ 3`
words at `x11` (its word `w` overwritten), `m` the `w` words at `x9` with
its top word `D ≥ 2^63`, and `v` for `D` at `x6`. -/
theorem r2dStepU_ok {t : State} {B : Addr} {Z w eX eM eV : Nat} (hs : Scr t B Z)
    (h11 : t.gpr .x11 = off B eX) (h9 : t.gpr .x9 = off B eM) (h12 : t.gpr .x12 = BitVec.ofNat 64 w)
    (h6 : t.gpr .x6 = off B eV) (h7 : t.gpr .x7 = 0) (hw : 3 ≤ w) (hw' : w < 2 ^ 31) (hX8 : 8 ≤ eX) (hM8 : 8 ≤ eM)
    (hX : eX + 8 * (w + 1) ≤ Z) (hM : eM + 8 * w ≤ Z) (hV : eV + 8 ≤ Z)
    (sXM : eX + 8 * (w + 1) ≤ eM ∨ eM + 8 * w ≤ eX)
    (hd : 2 ^ 63 ≤ (word t.mem B (eM + 8 * (w - 1))).toNat)
    (hv : (word t.mem B eV).toNat = (2 ^ 128 - 1) / (word t.mem B (eM + 8 * (w - 1))).toNat - 2 ^ 64)
    (hXM : wv t.mem B eX w < wv t.mem B eM w) :
    WP isa stepU t fun t' =>
      wv t'.mem B eX (w + 1) = (wv t.mem B eX w * 2 ^ 64 + (t.gpr .x10).toNat) % wv t.mem B eM w ∧
      Outside B eX (8 * (w + 1)) t.mem t'.mem ∧
      Keep [.x1, .x2, .x3, .x4, .x5, .x13, .x14, .x15, .x16, .x17] t t' := by
  have hn := hs.nowrap
  have hu := r2d_top_le (m := t.mem) (B := B) (by omega_arith : 1 ≤ w) hXM
  have hd' : 2 ^ 63 ≤ wv t.mem B eM w / 2 ^ (64 * (w - 1)) := by
    rw [wv_top1 t.mem B eM (by omega_arith)]; exact hd
  generalize hXv : wv t.mem B eX w = X at hXM
  generalize hMv : wv t.mem B eM w = M at hXM hd'
  generalize hUv : t.gpr .x10 = U
  obtain ⟨hge, hle⟩ := r2dQ_div (u := U.toNat) hw U.isLt hXM hd'
  unfold stepU
  simp only [seqs]
  refine WP.seq (WP.mono (r2dQuot_ok hs h11 h9 h12 h6 h7 (by omega_arith) hw' (by omega_arith) hM hV hu hd hv)
    fun t₁ ⟨h1, h2, h5, hm₁, k₁⟩ => ?_)
  have hs₁ := hs.congr k₁.wr
  rw [← hm₁] at h1 h2 h5
  refine WP.seq (WP.mono (r2dQuot3_ok hs₁ ((k₁.gpr .x11 (by decide)).trans h11) ((k₁.gpr .x9 (by decide)).trans h9)
    ((k₁.gpr .x12 (by decide)).trans h12) ((k₁.gpr .x7 (by decide)).trans h7) (by omega_arith) hw' hX8 hM8
    (by omega_arith) hM h1 h2 h5 (by rw [hm₁, hXv, hMv]; exact hXM) (by rw [hm₁]; exact hd))
    fun t₂ ⟨⟨hq₂, hm₂⟩, k₂⟩ => ?_)
  rw [hm₁, hXv, hMv] at hq₂
  have k₁₂ := k₁.trans k₂
  have hs₂ := hs.congr k₁₂.wr
  generalize hQ : r2dQ X M w = q at hq₂ hge hle
  have hqB : q < 2 ^ 64 := by rw [← hQ]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  refine WP.seq (WP.mono (mulSubU_ok hs₂ ((k₁₂.gpr .x11 (by decide)).trans h11)
    ((k₁₂.gpr .x9 (by decide)).trans h9) ((k₁₂.gpr .x12 (by decide)).trans h12)
    ((k₁₂.gpr .x7 (by decide)).trans h7) (by rw [← hq₂, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hqB
    (by omega_arith) hw' hX hM sXM) fun t₃ ⟨b, hv₃, o₃, k₃⟩ => ?_)
  rw [hm₂, hm₁, hXv, hMv, k₁₂.gpr .x10 (by decide), hUv] at hv₃
  have k₁₃ := k₁₂.trans k₃
  have hs₃ := hs.congr k₁₃.wr
  refine WP.mono (r2dAddBack_ok hs₃ ((k₁₃.gpr .x11 (by decide)).trans h11) ((k₁₃.gpr .x9 (by decide)).trans h9)
    ((k₁₃.gpr .x12 (by decide)).trans h12) ((k₁₃.gpr .x7 (by decide)).trans h7) (by omega_arith) hw' hX hM sXM)
    fun t' ⟨c, hv', o', k'⟩ => ?_
  have hM₃ : wv t₃.mem B eM w = M := by
    rw [o₃.wv (by omega_arith) (by omega_arith), hm₂, hm₁, hMv]
  rw [hM₃] at hv'
  have hM0 : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hXM
  have hMB : M < 2 ^ (64 * w) := hMv ▸ wv_lt _ _ _ _
  have hW : 2 * M < 2 ^ (64 * (w + 1)) / 2 := by
    rw [pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide)]
    have : 2 ^ (64 * w) ≤ 2 ^ (64 * w) * 2 ^ 62 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [show (2 : Nat) ^ 63 = 2 * 2 ^ 62 from rfl]
    omega_arith
  have h1' : wv t₃.mem B eX (w + 1) + q * M = X * 2 ^ 64 + U.toNat + 2 ^ (64 * (w + 1)) * b.toNat := by
    rw [hv₃, Nat.mul_comm (2 ^ 64) X]
  refine ⟨WordStep.wordStepQ1_div (W := 2 ^ (64 * (w + 1))) hM0 hW hge hle (wv_lt _ _ _ _) (Bool.toNat_lt b)
    h1' (wv_lt _ _ _ _) (Bool.toNat_lt c) hv', ?_, (k₁₃.trans k').mono (by decide)⟩
  rw [hm₂, hm₁] at o₃
  exact o₃.trans o'

end VG.Proof.Bignum.AArch64

end

end

/-!
# `R² mod m` by long division on AArch64

`steps` runs `step` `c` times, counted in slot `sCnt` (`r2dSteps_ok`): `x 2^(64 c) mod m`.
`fast` sets `x := R - m`, `v`, and runs `w` steps (`r2dFast_ok`): `R² mod m`, for
`m` odd with its top bit set. `choice old` takes `fast` for those and `old`
otherwise (`r2dChoice_ok`). Each is proved for any step, steps or `fast` that
does what `step`, `steps` or `fast` does (`r2dStepsWith_ok`, `r2dFastWith_ok`,
`r2dChoiceWith_ok`), so that `stepsPub`, `fastPub` and `choicePub` follow
too (`r2dStepsPub_ok`, `r2dFastPub_ok`, `r2dChoicePub_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.Bignum.AArch64 VG.Impl.Bignum.AArch64.R2Div
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep count_loop eval_zero eval_nonzero eq_zero_iff)

/-- `sqs`' count: the count `c ≥ 1` in slot `sCnt` less one, there and in `x13`. -/
theorem sqCount_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) {c : Nat} (hc : 1 ≤ c) (hc' : c < 2 ^ 64)
    (hcnt : word t.mem B (8 * sCnt) = BitVec.ofNat 64 c) :
    WP isa (.block (dblCount sCnt)) t fun t' => Good t' B Z w minv ∧
      word t'.mem B (8 * sCnt) = BitVec.ofNat 64 (c - 1) ∧ t'.gpr .x13 = BitVec.ofNat 64 (c - 1) ∧
      Outside B (8 * sCnt) 8 t.mem t'.mem ∧ Keep [.x13] t t' := by
  have hn := hg.scr.nowrap
  obtain hhs : ∀ j, 8 * sCnt + 8 ≤ slot w j := fun j => hdr_lt_slot w j (by decide)
  obtain hld : InRegions (t.rd ++ t.wr) (off B (8 * sCnt)) 8 := hg.scr.ld (by have := hhs 8; omega_arith)
  refine WP.mono (WP.keep [.x13] (Q := fun t' => t'.mem = t.mem.writeW (off B (8 * sCnt))
      (BitVec.ofNat 64 (c - 1)) ∧ t'.gpr .x13 = BitVec.ofNat 64 (c - 1)) (by
    brun [hg.x0, hdr_enc (show sCnt < 32 by decide), hld,
      hg.scr.st (show 8 * sCnt + 8 ≤ Z by have := hhs 8; omega_arith), hcnt, ofNat_sub_one' hc hc']) rfl rfl rfl) fun t' ⟨⟨hm', h13'⟩, k'⟩ => ?_
  exact ⟨⟨hg.scr.congr k'.wr, (k'.gpr .x0 (by decide)).trans hg.x0,
    by rw [hm']; exact Hdr.store hg.hdr (by decide) (by decide) _⟩, by rw [hm', word_writeW_self], h13',
    by rw [hm']; exact writeW_outside _ _ _ (by have := hhs 8; omega_arith), k'⟩

/-! ## The steps -/

/-- What `step` does (`r2dStep_ok`): `x := x 2^64 mod m`. -/
def StepSpec (st : Prog isa) : Prop :=
  ∀ {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D : Nat}, Good t B Z w minv → slot w 8 ≤ Z →
    2 ≤ w → w < 2 ^ 31 → wv t.mem B (slot w aN) w = M → (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D →
    2 ^ 63 ≤ D → (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64 →
    wv t.mem B (slot w aR2) w < M →
    WP isa st t fun t' => Good t' B Z w minv ∧
      wv t'.mem B (slot w aR2) w = wv t.mem B (slot w aR2) w * 2 ^ 64 % M ∧
      Arrays B w [aAcc, aR2] t.mem t'.mem ∧ Keep mmRegs t t'

theorem step_spec : StepSpec step := r2dStep_ok
theorem stepPub_spec : StepSpec stepPub := r2dStepPub_ok

/-- The steps of `st`, as `steps` runs `step`'s. -/
def stepsOf (st : Prog isa) : Prog isa :=
  .seq (.block [sth .x13 sCnt]) (.loop (.seq st (.block (dblCount sCnt))) (.nonzero .x .x13))

theorem stepsPub_eq_of : stepsPub = stepsOf stepPub := rfl

theorem eval_count {t : State} {j c : Nat} (hj : j < c) (h : (t.gpr .x13).toNat ≠ 0 ↔ j + 1 ≠ c) :
    isa.eval (.nonzero .x .x13) t = some (decide (j + 1 < c)) := by
  rw [eval_nonzero]
  congr 1
  by_cases hc : j + 1 < c
  · have hne : t.gpr .x13 ≠ 0 := fun e => by
      rw [e] at h; exact absurd (h.mpr (by omega_arith)) (by simp)
    rw [bne_iff_ne.mpr hne, decide_eq_true hc]
  · have he : t.gpr .x13 = 0 := BitVec.eq_of_toNat_eq (by
      by_contra hne; exact (h.mp (by simpa using hne)) (by omega_arith))
    rw [he, decide_eq_false hc]; rfl


/-- After `j` of `steps`' `c` steps from `s`, which started at `x = X₀`. -/
structure R2dStepsInv (s : State) (B : Addr) (Z w : Nat) (minv : BitVec 64) (M D X0 c j : Nat) (t : State) :
    Prop where
  g : Good t B Z w minv
  cnt : word t.mem B (8 * sCnt) = BitVec.ofNat 64 (c - j)
  x : wv t.mem B (slot w aR2) w = X0 * 2 ^ (64 * j) % M
  n : wv t.mem B (slot w aN) w = M
  top : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = D
  v : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64
  frm : Frm B (r2Ranges w) s.mem t.mem
  keep : Keep mmRegs s t

theorem stepsIterWith_ok {st : Prog isa} (hst : StepSpec st) {s t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D X0 c j : Nat}
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hd : 2 ^ 63 ≤ D) (hM0 : 0 < M) (hc' : c < 2 ^ 31)
    (hj : j < c) (hI : R2dStepsInv s B Z w minv M D X0 c j t) :
    WP isa (.seq st (.block (dblCount sCnt))) t fun t' =>
      R2dStepsInv s B Z w minv M D X0 c (j + 1) t' ∧ ((t'.gpr .x13).toNat ≠ 0 ↔ j + 1 ≠ c) := by
  have hn := hI.g.scr.nowrap
  obtain sl8 : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  obtain hhs : ∀ j, 8 * sCnt + 8 ≤ slot w j := fun j => hdr_lt_slot w j (by decide)
  obtain sNA := slot_sep (w := w) (show aN ≠ aAcc by decide)
  obtain sNX := slot_sep (w := w) (show aN ≠ aR2 by decide)
  obtain sTA := slot_sep (w := w) (show aTmp ≠ aAcc by decide)
  obtain sTX := slot_sep (w := w) (show aTmp ≠ aR2 by decide)
  obtain lN := sl8 aN (by decide)
  obtain lT := sl8 aTmp (by decide)
  refine WP.seq (WP.mono (hst hI.g hZ hw hw' hI.n hI.top hd hI.v (by rw [hI.x]; exact Nat.mod_lt _ hM0))
    fun t₁ ⟨g₁, x₁, a₁, k₁⟩ => ?_)
  obtain hcnt₁ : word t₁.mem B (8 * sCnt) = BitVec.ofNat 64 (c - j) := by
    rw [a₁.word_eq (fun j' hj' => Or.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl <;> exact hhs _)) (by have := hhs 8; omega_arith), hI.cnt]
  obtain arrs : ∀ j' ∈ [aAcc, aR2], ∀ d k, (d + 8 * k ≤ slot w aAcc ∨ slot w aAcc + 8 * (w + 2) ≤ d) →
      (d + 8 * k ≤ slot w aR2 ∨ slot w aR2 + 8 * (w + 2) ≤ d) →
      (d + 8 * k ≤ slot w j' ∨ slot w j' + 8 * (w + 2) ≤ d) := by
    intro j' hj' d k h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · exact h1
    · exact h2
  refine WP.mono (sqCount_ok g₁ hZ (c := c - j) (by omega_arith) (by omega_arith) hcnt₁)
    fun t' ⟨g', c', h13', o', k'⟩ => ⟨?_, by rw [h13', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]; omega_arith⟩
  obtain hN₁ : wv t₁.mem B (slot w aN) w = M := by
    rw [a₁.wv_eq (fun j' hj' => arrs j' hj' _ _ (by omega_arith) (by omega_arith)) (by omega_arith), hI.n]
  obtain hT₁ : word t₁.mem B (slot w aN + 8 * (w - 1)) = word t.mem B (slot w aN + 8 * (w - 1)) :=
    a₁.word_eq (fun j' hj' => arrs j' hj' _ 1 (by omega_arith) (by omega_arith)) (by omega_arith)
  obtain hV₁ : word t₁.mem B (slot w aTmp) = word t.mem B (slot w aTmp) :=
    a₁.word_eq (fun j' hj' => arrs j' hj' _ 1 (by omega_arith) (by omega_arith)) (by omega_arith)
  refine ⟨g', by rw [c', show c - j - 1 = c - (j + 1) by omega_arith], ?_, ?_, ?_, ?_, ?_,
    ((hI.keep.trans k₁).trans k').mono (by decide)⟩
  · rw [o'.wv (by have := hhs aR2; omega_arith) (by have := sl8 aR2 (by decide); omega_arith), x₁, hI.x, Nat.mod_mul_mod,
      Nat.mul_assoc, ← Nat.pow_add, show 64 * j + 64 = 64 * (j + 1) by omega_arith]
  · rw [o'.wv (by have := hhs aN; omega_arith) (by omega_arith), hN₁]
  · rw [o'.word (by have := hhs aN; omega_arith) (by omega_arith), hT₁, hI.top]
  · rw [o'.word (by have := hhs aTmp; omega_arith) (by omega_arith), hV₁, hI.v]
  · exact (hI.frm.trans (Frm.of_arrays a₁ (by simp [r2Ranges]))).trans (Frm.of_outside o' (by simp [r2Ranges]))

theorem stepsIter_ok {s t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D X0 c j : Nat}
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hd : 2 ^ 63 ≤ D) (hM0 : 0 < M) (hc' : c < 2 ^ 31)
    (hj : j < c) (hI : R2dStepsInv s B Z w minv M D X0 c j t) :
    WP isa (.seq step (.block (dblCount sCnt))) t fun t' =>
      R2dStepsInv s B Z w minv M D X0 c (j + 1) t' ∧ ((t'.gpr .x13).toNat ≠ 0 ↔ j + 1 ≠ c) :=
  stepsIterWith_ok step_spec hZ hw hw' hd hM0 hc' hj hI

/-- `steps`' start: the count `c` (in `x13`) into slot `sCnt`. -/
theorem r2dStepsStart_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D c : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (h13 : s.gpr .x13 = BitVec.ofNat 64 c) (hM : wv s.mem B (slot w aN) w = M)
    (hD : (word s.mem B (slot w aN + 8 * (w - 1))).toNat = D)
    (hv : (word s.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv s.mem B (slot w aR2) w < M) :
    WP isa (.block [sth .x13 sCnt]) s (R2dStepsInv s B Z w minv M D (wv s.mem B (slot w aR2) w) c 0) := by
  have hn := hg.scr.nowrap
  obtain sl8 : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  obtain hhs : ∀ j, 8 * sCnt + 8 ≤ slot w j := fun j => hdr_lt_slot w j (by decide)
  refine WP.mono (WP.keep [] (Q := fun t => t.mem = s.mem.writeW (off B (8 * sCnt)) (s.gpr .x13))
    (by brun [hg.x0, hdr_enc (show sCnt < 32 by decide), hg.scr.st (show 8 * sCnt + 8 ≤ Z by have := hhs 8; omega_arith)])
    rfl rfl rfl) fun s₁ ⟨hm₁, k₁⟩ => ?_
  obtain o₁ : Outside B (8 * sCnt) 8 s.mem s₁.mem := by rw [hm₁]; exact writeW_outside _ _ _ (by have := hhs 8; omega_arith)
  exact ⟨⟨hg.scr.congr k₁.wr, (k₁.gpr .x0 (by decide)).trans hg.x0,
      by rw [hm₁]; exact Hdr.store hg.hdr (by decide) (by decide) _⟩,
      by rw [hm₁, word_writeW_self, h13, Nat.sub_zero],
      by rw [o₁.wv (by have := hhs aR2; omega_arith) (by have := sl8 aR2 (by decide); omega_arith), Nat.mul_zero, Nat.pow_zero,
        Nat.mul_one, Nat.mod_eq_of_lt hX],
      by rw [o₁.wv (by have := hhs aN; omega_arith) (by have := sl8 aN (by decide); omega_arith), hM],
      by rw [o₁.word (by have := hhs aN; omega_arith) (by have := sl8 aN (by decide); omega_arith), hD],
      by rw [o₁.word (by have := hhs aTmp; omega_arith) (by have := sl8 aTmp (by decide); omega_arith), hv],
      Frm.of_outside o₁ (by simp [r2Ranges]), k₁.mono (by decide)⟩

/-- What `steps` does (`r2dSteps_ok`): `c ≥ 1` steps (`c` in `x13`),
`x := x 2^(64 c) mod m`. -/
def StepsSpec (sts : Prog isa) : Prop :=
  ∀ {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D c : Nat}, Good s B Z w minv → slot w 8 ≤ Z →
    2 ≤ w → w < 2 ^ 31 → 2 ^ 63 ≤ D → 1 ≤ c → c < 2 ^ 31 → s.gpr .x13 = BitVec.ofNat 64 c →
    wv s.mem B (slot w aN) w = M → (word s.mem B (slot w aN + 8 * (w - 1))).toNat = D →
    (word s.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64 → wv s.mem B (slot w aR2) w < M →
    WP isa sts s (R2dStepsInv s B Z w minv M D (wv s.mem B (slot w aR2) w) c c)

/-- The steps of a step that does what `step` does. -/
theorem r2dStepsWith_ok {st : Prog isa} (hst : StepSpec st) : StepsSpec (stepsOf st) := by
  intro s B Z w minv M D c hg hZ hw hw' hd hc hc' h13 hM hD hv hX
  obtain hM0 : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  unfold stepsOf
  exact WP.seq (WP.mono (r2dStepsStart_ok hg hZ h13 hM hD hv hX) fun s₁ h₀ =>
    count_loop (n := c) (by omega_arith) _ (fun j hj t hI => stepsIterWith_ok hst hZ hw hw' hd hM0 hc' hj hI) h₀)

/-- `steps`: `c ≥ 1` steps (`c` in `x13`), `x := x 2^(64 c) mod m`. -/
theorem r2dSteps_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M D c : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hd : 2 ^ 63 ≤ D) (hc : 1 ≤ c) (hc' : c < 2 ^ 31)
    (h13 : s.gpr .x13 = BitVec.ofNat 64 c) (hM : wv s.mem B (slot w aN) w = M)
    (hD : (word s.mem B (slot w aN + 8 * (w - 1))).toNat = D)
    (hv : (word s.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / D - 2 ^ 64)
    (hX : wv s.mem B (slot w aR2) w < M) :
    WP isa steps s (R2dStepsInv s B Z w minv M D (wv s.mem B (slot w aR2) w) c c) :=
  r2dStepsWith_ok step_spec hg hZ hw hw' hd hc hc' h13 hM hD hv hX

theorem stepsPub_spec : StepsSpec stepsPub := r2dStepsWith_ok stepPub_spec

/-! ## `R² mod m` -/

/-- `(R - m) R ≡ R R (mod m)`. -/
theorem neg_mul_mod {R M : Nat} (h : M ≤ R) : (R - M) * R % M = R * R % M := by
  obtain e : R * R = (R - M) * R + M * R := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  rw [e, Nat.add_mul_mod_self_left]

/-- `fast` with the steps `sts`. -/
def fastOf (sts : Prog isa) : Prog isa := seqs [
  .block [ldh .x11 (sArr aR2), ldh .x9 (sArr aN), ldh .x6 (sArr aTmp), ldh .x12 sW, movi .x7 0],
  neg,
  recip,
  .block [ldh .x13 sW],
  sts]

/-- `fast`'s pieces before its steps: `x := R - m`, `v`, and the count `w`. -/
theorem r2dFastHead_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv s.mem B (slot w aN) w = M) (hodd : M % 2 = 1)
    (hd : 2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat) :
    WP isa (seqs [.block [ldh .x11 (sArr aR2), ldh .x9 (sArr aN), ldh .x6 (sArr aTmp), ldh .x12 sW, movi .x7 0],
        neg, recip, .block [ldh .x13 sW]]) s fun t => Good t B Z w minv ∧ t.gpr .x13 = BitVec.ofNat 64 w ∧
      wv t.mem B (slot w aN) w = M ∧
      word t.mem B (slot w aN + 8 * (w - 1)) = word s.mem B (slot w aN + 8 * (w - 1)) ∧
      (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / (word s.mem B (slot w aN + 8 * (w - 1))).toNat - 2 ^ 64 ∧
      wv t.mem B (slot w aR2) w = 2 ^ (64 * w) - M ∧ 2 ^ (64 * w) - M < M ∧
      Arrays B w [aR2, aTmp] s.mem t.mem ∧ Keep mmRegs s t := by
  have hs := hg.scr
  have hn := hs.nowrap
  obtain sl8 : ∀ j < 8, slot w j + 8 * (w + 2) ≤ Z := fun j hj => Nat.le_trans (slot_le hj) hZ
  obtain hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; have := slot_le (w := w) (show 7 < 8 by decide); omega_arith)
  obtain sXN := slot_sep (w := w) (show aR2 ≠ aN by decide)
  obtain sTN := slot_sep (w := w) (show aTmp ≠ aN by decide)
  obtain sTX := slot_sep (w := w) (show aTmp ≠ aR2 by decide)
  obtain lN := sl8 aN (by decide)
  obtain lX := sl8 aR2 (by decide)
  obtain lT := sl8 aTmp (by decide)
  obtain hhs : ∀ j, 8 * sCnt + 8 ≤ slot w j := fun j => hdr_lt_slot w j (by decide)
  -- `m ≥ 2^(64 w - 1)`, and odd, so `R - m < m`.
  obtain hMB : M < 2 ^ (64 * w) := hM ▸ wv_lt _ _ _ _
  obtain hMw := wv_split1 s.mem B (slot w aN) (show 1 ≤ w by omega_arith)
  rw [hM] at hMw
  obtain hP : 2 ^ (64 * w) = 2 ^ (64 * (w - 1)) * 2 ^ 63 * 2 := by
    rw [Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega_arith
  obtain hlo : 2 ^ (64 * (w - 1)) * 2 ^ 63 ≤ M := by
    rw [hMw, Nat.mul_comm (2 ^ (64 * (w - 1)))]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hd) (Nat.le_add_right _ _)
  obtain hlt : 2 ^ (64 * w) - M < M := by
    obtain h2 : 2 ^ (64 * (w - 1)) * 2 ^ 63 % 2 = 0 := by
      rw [Nat.mul_mod, show 2 ^ 63 % 2 = 0 from rfl, Nat.mul_zero, Nat.zero_mod]
    have : M ≠ 2 ^ (64 * (w - 1)) * 2 ^ 63 := fun h => by rw [h] at hodd; omega_arith
    omega_arith
  simp only [seqs]
  refine WP.seq (WP.mono (WP.keep [.x6, .x7, .x9, .x11, .x12] (Q := fun t =>
    t.gpr .x11 = off B (slot w aR2) ∧ t.gpr .x9 = off B (slot w aN) ∧ t.gpr .x6 = off B (slot w aTmp) ∧
    t.gpr .x12 = BitVec.ofNat 64 w ∧ t.gpr .x7 = 0 ∧ t.mem = s.mem)
    (by brun [hg.x0, hdr_enc (show sArr aN < 32 by decide), hdr_enc (show sArr aR2 < 32 by decide),
        hdr_enc (show sArr aTmp < 32 by decide), hdr_enc (show sW < 32 by decide), hl (sArr aN) (by decide),
        hl (sArr aR2) (by decide), hl (sArr aTmp) (by decide), hl sW (by decide), hg.hdr.harr aN (by decide),
        hg.hdr.harr aR2 (by decide), hg.hdr.harr aTmp (by decide), hg.hdr.hw])
    (by decide) (by decide) (by decide +kernel)) fun t₁ ⟨⟨h11, h9, h6, h12, h7, hm₁⟩, k₁⟩ => ?_)
  obtain hs₁ := hs.congr k₁.wr
  -- `x := R - m`.
  refine WP.seq (WP.mono (r2dNeg_ok hs₁ h11 h9 h12 h7 (by omega_arith) hw' (by omega_arith) (by omega_arith) (by omega_arith))
    fun t₂ ⟨b, hv₂, o₂, k₂⟩ => ?_)
  rw [hm₁, hM] at hv₂
  obtain hb : b = true := by
    cases b
    · simp only [Bool.toNat_false, Nat.mul_zero] at hv₂; omega_arith
    · rfl
  subst hb
  rw [Bool.toNat_true, Nat.mul_one] at hv₂
  obtain hs₂ := hs₁.congr k₂.wr
  obtain N₂ : wv t₂.mem B (slot w aN) w = M := by rw [o₂.wv (by omega_arith) (by omega_arith), hm₁, hM]
  obtain D₂ : word t₂.mem B (slot w aN + 8 * (w - 1)) = word s.mem B (slot w aN + 8 * (w - 1)) := by
    rw [o₂.word (by omega_arith) (by omega_arith), hm₁]
  -- `v`.
  refine WP.seq (WP.mono (r2dRecip_ok hs₂ ((k₂.gpr .x9 (by decide)).trans h9) ((k₂.gpr .x12 (by decide)).trans h12)
    ((k₂.gpr .x6 (by decide)).trans h6) ((k₂.gpr .x7 (by decide)).trans h7) (by omega_arith) hw' (by omega_arith) (by omega_arith)
    (by rw [D₂]; exact hd)) fun t₃ ⟨hv₃, o₃, k₃⟩ => ?_)
  rw [D₂] at hv₃
  obtain a₃ : Arrays B w [aR2, aTmp] s.mem t₃.mem := by
    rw [← hm₁]
    exact (Arrays.of_outside (j := aR2) (by decide) o₂ (Nat.le_refl _) (by omega_arith)).trans
      (Arrays.of_outside (j := aTmp) (by decide) o₃ (Nat.le_refl _) (by omega_arith))
  obtain hs₃ := hs₂.congr k₃.wr
  obtain k13 := (k₁.trans k₂).trans k₃
  refine WP.mono (WP.keep [.x13] (Q := fun t => t.gpr .x13 = BitVec.ofNat 64 w ∧ t.mem = t₃.mem)
    (by brun [(k13.gpr .x0 (by decide)).trans hg.x0, hdr_enc (show sW < 32 by decide),
        hs₃.ld (show 8 * sW + 8 ≤ Z by have := hdr_lt_slot w 8 (show sW < 32 by decide); omega_arith),
        (a₃.hdr hg.hdr).hw]) (by decide) (by decide) (by decide +kernel)) fun t₄ ⟨⟨h13, hm₄⟩, k₄⟩ => ?_
  obtain g₄ : Good t₄ B Z w minv :=
    ⟨hs₃.congr k₄.wr, ((k13.trans k₄).gpr .x0 (by decide)).trans hg.x0, by rw [hm₄]; exact a₃.hdr hg.hdr⟩
  obtain sep : ∀ j ∈ [aR2, aTmp], ∀ d k, (d + 8 * k ≤ slot w aR2 ∨ slot w aR2 + 8 * (w + 2) ≤ d) →
      (d + 8 * k ≤ slot w aTmp ∨ slot w aTmp + 8 * (w + 2) ≤ d) →
      (d + 8 * k ≤ slot w j ∨ slot w j + 8 * (w + 2) ≤ d) := by
    intro j hj d k h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact h1
    · exact h2
  obtain X₃ : wv t₃.mem B (slot w aR2) w = 2 ^ (64 * w) - M := by
    rw [o₃.wv (by omega_arith) (by omega_arith)]; omega_arith
  refine ⟨g₄, h13, by rw [hm₄, a₃.wv_eq (fun j hj => sep j hj _ _ (by omega_arith) (by omega_arith)) (by omega_arith), hM],
    by rw [hm₄, a₃.word_eq (fun j hj => sep j hj _ 1 (by omega_arith) (by omega_arith)) (by omega_arith)],
    by rw [hm₄]; exact hv₃, by rw [hm₄, X₃], hlt, by rw [hm₄]; exact a₃, (k13.trans k₄).mono (by decide)⟩

/-- `fast` with steps that do what `steps` does: `R² mod m` into array `aR2`,
for the odd `m` of `w ≥ 2` words whose top bit is set. -/
theorem r2dFastWith_ok {sts : Prog isa} (hsts : StepsSpec sts) {s : State} {B : Addr} {Z w : Nat}
    {minv : BitVec 64} {M : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv s.mem B (slot w aN) w = M) (hodd : M % 2 = 1)
    (hd : 2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat) :
    WP isa (fastOf sts) s fun t => Good t B Z w minv ∧
      wv t.mem B (slot w aR2) w < M ∧ wv t.mem B (slot w aR2) w % M = 2 ^ (64 * w) * 2 ^ (64 * w) % M ∧
      Frm B (r2Ranges w) s.mem t.mem ∧ Keep mmRegs s t := by
  have hn := hg.scr.nowrap
  obtain hMB : M < 2 ^ (64 * w) := hM ▸ wv_lt _ _ _ _
  refine wp_seqs_append (b := [sts]) (by simp) (by simp)
    (WP.mono (r2dFastHead_ok hg hZ hw hw' hM hodd hd) fun t₄ ⟨g₄, h13, hN, hT, hv, hX, hlt, a₄, k₄⟩ => ?_)
  refine WP.mono (hsts g₄ hZ hw hw' hd (by omega_arith) hw' h13 hN (by rw [hT]) hv
    (by rw [hX]; exact hlt)) fun t hI => ?_
  rw [hX] at hI
  refine ⟨hI.g, by rw [hI.x]; exact Nat.mod_lt _ (by omega_arith), by rw [hI.x, Nat.mod_mod, neg_mul_mod (by omega_arith)], ?_,
    (k₄.trans hI.keep).mono (by decide)⟩
  exact (Frm.of_arrays a₄ (by simp [r2Ranges])).trans hI.frm

/-- `fast`: `R² mod m` into array `aR2`, for the odd `m` of `w ≥ 2` words
whose top bit is set. -/
theorem r2dFast_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv s.mem B (slot w aN) w = M) (hodd : M % 2 = 1)
    (hd : 2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat) :
    WP isa fast s fun t => Good t B Z w minv ∧
      wv t.mem B (slot w aR2) w < M ∧ wv t.mem B (slot w aR2) w % M = 2 ^ (64 * w) * 2 ^ (64 * w) % M ∧
      Frm B (r2Ranges w) s.mem t.mem ∧ Keep mmRegs s t :=
  r2dFastWith_ok (fun {_ _ _ _ _ _ _ _} => r2dSteps_ok) hg hZ hw hw' hM hodd hd

/-- `fastPub`: `R² mod m` into array `aR2`, as `fast`. -/
theorem r2dFastPub_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {M : Nat} (hg : Good s B Z w minv)
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31) (hM : wv s.mem B (slot w aN) w = M) (hodd : M % 2 = 1)
    (hd : 2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat) :
    WP isa fastPub s fun t => Good t B Z w minv ∧
      wv t.mem B (slot w aR2) w < M ∧ wv t.mem B (slot w aR2) w % M = 2 ^ (64 * w) * 2 ^ (64 * w) % M ∧
      Frm B (r2Ranges w) s.mem t.mem ∧ Keep mmRegs s t :=
  r2dFastWith_ok stepsPub_spec hg hZ hw hw' hM hodd hd

/-- `.seq (.block fastTest) (.ite (.zero .x .x3) old f)`: `f` if the top bit of
`m` is set, `old` otherwise; both start from `s`'s memory. -/
theorem r2dChoiceWith_ok {old f : Prog isa} {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {Q : State → Prop}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hold : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      (word s.mem B (slot w aN + 8 * (w - 1))).toNat < 2 ^ 63 → WP isa old t Q)
    (hfast : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat → WP isa f t Q) :
    WP isa (.seq (.block fastTest) (.ite (.zero .x .x3) old f)) s Q := by
  have hs := hg.scr
  have hn := hs.nowrap
  obtain hl : ∀ i < 32, InRegions (s.rd ++ s.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; have := slot_le (w := w) (show 7 < 8 by decide); omega_arith)
  obtain lN := Nat.le_trans (slot_le (w := w) (show aN < 8 by decide)) hZ
  refine WP.seq (WP.mono (WP.keep [.x3, .x9, .x12, .x13] (Q := fun t =>
    t.gpr .x3 = word s.mem B (slot w aN + 8 * (w - 1)) >>> 63 ∧ t.mem = s.mem)
    (by brun [fastTest, hg.x0, hdr_enc (show sArr aN < 32 by decide), hdr_enc (show sW < 32 by decide),
        hl (sArr aN) (by decide), hl sW (by decide), hg.hdr.harr aN (by decide), hg.hdr.hw,
        shl3_sub8 hw (show w < 2 ^ 61 by omega_arith), off_add, hs.ld (show slot w aN + 8 * (w - 1) + 8 ≤ Z by omega_arith)])
    (by decide) (by decide) (by decide +kernel)) fun t₁ ⟨⟨h3, hm₁⟩, k₁⟩ => ?_)
  obtain g₁ : Good t₁ B Z w minv := ⟨hs.congr k₁.wr, (k₁.gpr .x0 (by decide)).trans hg.x0, by rw [hm₁]; exact hg.hdr⟩
  rw [shr63_toNat] at h3
  by_cases h : 2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat
  · refine WP.ite false (by rw [eval_zero, h3, decide_eq_true h]; rfl) (by simp) fun _ => ?_
    exact hfast t₁ g₁ hm₁ (k₁.mono (by decide)) h
  · refine WP.ite true (by rw [eval_zero, h3, decide_eq_false h]; rfl) (fun _ => ?_) (by simp)
    exact hold t₁ g₁ hm₁ (k₁.mono (by decide)) (by omega_arith)

/-- `choice old`: `fast` if the top bit of `m` is set, `old` otherwise; both
start from `s`'s memory. -/
theorem r2dChoice_ok {old : Prog isa} {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {Q : State → Prop}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hold : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      (word s.mem B (slot w aN + 8 * (w - 1))).toNat < 2 ^ 63 → WP isa old t Q)
    (hfast : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat → WP isa fastCall t Q) :
    WP isa (choice old) s Q :=
  r2dChoiceWith_ok hg hZ hw hw' hold hfast

/-- `choicePub old`: `fastPub` if the top bit of `m` is set, `old` otherwise;
both start from `s`'s memory. -/
theorem r2dChoicePub_ok {old : Prog isa} {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    {Q : State → Prop} (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hold : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      (word s.mem B (slot w aN + 8 * (w - 1))).toNat < 2 ^ 63 → WP isa old t Q)
    (hfast : ∀ t, Good t B Z w minv → t.mem = s.mem → Keep mmRegs s t →
      2 ^ 63 ≤ (word s.mem B (slot w aN + 8 * (w - 1))).toNat → WP isa fastPubCall t Q) :
    WP isa (choicePub old) s Q :=
  r2dChoiceWith_ok hg hZ hw hw' hold hfast

end VG.Proof.Bignum.AArch64
