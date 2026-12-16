module

public import VerifiedGarbage.Proof.Ecdh.AArch64.Area
public import VerifiedGarbage.Proof.P384.AArch64.Window
public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! # P-384's table of a point's multiples, on the second half of the working space (AArch64)

What ECDH and ECDSA verification share: `Impl/Ecdh/P384/AArch64.lean`'s `table`,
and numbers copied to and from the area. -/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdh.AArch64.P384.Window

open VG VG.AArch64
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P384Window
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (T M look Kp Kv)
open VG.Proof.P384.AArch64 (sl ev wv sl6 sl_w ev_w Crv Pt Fwd FwdW TOk tOk7 mem_tVW Bd tfwdW_ok tback_ok mult_ok mul_evK evK tfW tfWW lpV stepR blw)
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- A slot's number. -/
theorem look_sl (base : Addr) (s : State) {n : Nat} (hn : n < 48) (h8 : n ≠ 8) : sl (look (base + 4096#64) s) n = wordsVal s.mem base (at_ n) 6 := by
  rw [sl6 _ h8]
  have h (i : Nat) (hi : i < 6) : (look (base + 4096#64) s).w (6 * n + i) = word s.mem base (at_ n + 8 * i) :=
    (look_w base s (by omega)).trans (by rw [at_]; congr 1; omega)
  have h0 : _ = word s.mem base (at_ n) := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [wv, wordsVal, Nat.add_assoc, Nat.reduceAdd, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide), h0, Nat.mul_zero, Nat.add_zero]

/-- A number copied to slot `n`. -/
theorem cp_ok {W : List (Nat × Nat)} {c : Cfg} (h6 : c.n = 6) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 48) (h8 : n ≠ 8) (hi : i < 45) (ht : i ≠ TMP)
    (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 6 (at_ n) (c.sl i))) s fun t => sl (look (base + 4096#64) t) n = sv c base s i ∧ Part W base s t ∧
      ∀ j < 512, (j < 6 * n ∨ 6 * n + 6 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := by
  have h := (sl9 (c := c) (by omega) hi ht).1
  rw [h6] at h
  refine WP.mono (Weierstrass.AArch64.copy_ok 6 hs (o := at_ n) (a := c.sl i) (by simp only [at_, size]; omega) (by simp only [size]; omega) (by simp only [at_]; omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp o.unch fun w hw => ⟨_, hW, ?_⟩, fun j hj h => look_keep o.unch hj fun w hw => ?_⟩
  · rw [look_sl _ _ hn h8, v, sv, h6]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

/-- Slot `n`'s number copied out. -/
theorem out_ok {W : List (Nat × Nat)} {c : Cfg} (h6 : c.n = 6) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 48) (h8 : n ≠ 8) (hi : i ∈ [RX, RY, RZ])
    (hW : (c.sl i, 8 * c.n) ∈ W := by simp [mulW]) :
    WP isa (.block (copy 6 (c.sl i) (at_ n))) s fun t => sv c base t i = sl (look (base + 4096#64) s) n ∧ Part W base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hi' := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
  have h := (sl9 (c := c) (by omega) hi'.1 hi'.2).1
  rw [h6] at h
  refine WP.mono (Weierstrass.AArch64.copy_ok 6 hs (o := c.sl i) (a := at_ n) (by simp only [size]; omega) (by simp only [at_, size]; omega) (sl_mod8 c i) (by simp only [at_]; omega) (.inl (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ => ?_
  have u : Unch base (slW c [i]) s.mem t.mem := o.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; simp [h6]
  refine ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp u fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩, u⟩
  · rw [look_sl _ _ hn h8, ← v, sv, h6]
  · rw [List.mem_singleton.mp hw]
    exact hW

/-! ### Values -/

/-- `R` as an element. -/
abbrev r6 (C : Curve) : Fe C := Fin.ofNat C.p (2 ^ (64 * 6))

theorem r6_inv {C : Curve} (hp : C.p % 2 = 1) : r6 C * rinv C.p (2 ^ (64 * 6)) = 1 := mul_rinv (unitMod_pow_two hp (64 * 6))

theorem fe_toM {C : Curve} (hp : C.p % 2 = 1) (v : Nat) : Fin.ofNat C.p v = toM C.p (2 ^ (64 * 6)) v * r6 C := by
  have := r6_inv hp
  rw [toM]
  generalize rinv C.p (2 ^ (64 * 6)) = r at *
  grind

theorem toM_fe {C : Curve} (hp : C.p % 2 = 1) {v : Nat} {x : Fe C} (h : Fin.ofNat C.p v = x * r6 C) : toM C.p (2 ^ (64 * 6)) v = x := by
  have := r6_inv hp
  rw [toM, h]
  generalize rinv C.p (2 ^ (64 * 6)) = r at *
  grind

theorem rep_scale {C : Curve} (hC : Law C) {X y Z s : Fe C} (hs : s ≠ 0) {Q : Point C} (h : Rep C X y Z Q) : Rep C (X * s) (y * s) (Z * s) Q := by
  cases Q with
  | infinity =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [h1]; grind, hC.mul_ne_zero h2 hs, by rw [h3]; grind⟩
  | affine a b =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hC.mul_ne_zero h1 hs, by rw [h2]; grind, by rw [h3]; grind⟩

/-! ### The multiplication -/

/-- What the table's slots hold, and the point's, in slots that are the same. -/
theorem fwdW_w {w : Nat} {C : Curve} {P : Point C} {f : Fe C} {m m' : M} (h : FwdW w P f m) (k : ∀ n, 13 ≤ n → n < 34 + 2 * w → sl m' n = sl m n) : FwdW w P f m' :=
  ⟨h.bd.w fun n hn _ => k n (by have := mem_tVW.mp hn; omega) (by have := mem_tVW.mp hn; omega), h.nz,
    h.ch.congr fun n h1 h2 => ev_w (k n (by omega) (by omega))⟩

theorem fwd_w {C : Curve} {P : Point C} {f : Fe C} {m m' : M} (h : Fwd P f m) (k : ∀ n, 13 ≤ n → n < 48 → sl m' n = sl m n) : Fwd P f m' :=
  fwdW_w h k

theorem pt_w {C : Curve} {P : Point C} {m m' : M} (h : Pt P m) (k : ∀ n, 13 ≤ n → n < 16 → sl m' n = sl m n) : Pt P m' :=
  ⟨h.bd.w fun n hn _ => k n ((by decide : ∀ n ∈ [13, 14, 15], 13 ≤ n) n hn) ((by decide : ∀ n ∈ [13, 14, 15], n < 16) n hn), by
    rw [ev_w (k 13 (by decide) (by decide))]; exact h.nz, by
    rw [ev_w (k 13 (by decide) (by decide)), ev_w (k 14 (by decide) (by decide)), ev_w (k 15 (by decide) (by decide))]; exact h.e⟩

theorem Part.look {W : List (Nat × Nat)} {base : Addr} {s t : State} (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 4096) {n : Nat} (hn : n < 85) (h8 : n ≠ 8) :
    sl (look (base + 4096#64) t) n = sl (look (base + 4096#64) s) n :=
  sl_w h8 fun i h1 h2 => look_keep u (by omega) fun w hw => .inr (by have := hW w hw; omega)

/-- The table's sums, of entries 0 to `w`, and the inverse of the last one's `Z`. -/
structure TabW (w : Nat) {C : Curve} (P : Point C) (m : M) : Prop where
  pt : Pt P m
  f : ∃ f, FwdW w P f m ∧ ev C.p m 12 * f = 1
  l : sl m 12 ≤ p

/-- Those of eight entries. -/
abbrev Tab {C : Curve} (P : Point C) (m : M) : Prop := TabW 7 P m

theorem tableW_ok {w : Nat} (hT : TOk w) {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (lx : sv c base s PX < c.C.p) (ly : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    P ≠ .infinity ∧ WP isa (tableW w c) s fun t => Part (mulW c) base s t ∧ TabW w P (look (base + 4096#64) t) := by
  have h9 : c.n ≤ 9 := by omega
  have hw15 := hT.le
  have t6 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 6)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h6]
  have fe (t : State) (i : Nat) : Fin.ofNat c.C.p (sv c base t i) = tmv c.C c.n base t (c.sl i) * r6 c.C := (fe_toM hc.p_odd _).trans (congrArg (· * r6 c.C) (t6 t i))
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  have h1p : sv c base s ONEP < c.C.p := lt_of_eq_of_lt F.onep (Nat.mod_lt _ (by have := hc.p_ge; omega))
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hR : r6 c.C ≠ 0 := fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind)
  refine ⟨hP0, ?_⟩
  rw [tableW]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (cp_ok (W := mulW c) h6 hs (n := 13) (i := ONEP) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨v1, k1, w1⟩ =>
    WP.mono (cp_ok (W := mulW c) h6 (k1.scr hs) (n := 14) (i := PX) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_)))
  refine WP.mono (cp_ok (W := mulW c) h6 ((k1.trans k2).scr hs) (n := 15) (i := PY) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨v3, k3, w3⟩ => ?_
  have q3 := (k1.trans k2).trans k3
  rw [(k1.trans k2).sv hc h9 hs (by decide) (by decide)] at v3
  rw [k1.sv hc h9 hs (by decide) (by decide)] at v2
  have v2 := (sl_w (n := 14) (by decide) fun i h1 h2 => w3 i (by omega) (by omega)).trans v2
  have v1 := (sl_w (n := 13) (by decide) fun i h1 h2 => (w3 i (by omega) (by omega)).trans (w2 i (by omega) (by omega))).trans v1
  -- `s3`'s slots.
  have b3 : Bd [13, 14, 15] (look (base + 4096#64) s3) := fun n hn _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rw [← H.p]
    rcases hn with rfl | rfl | rfl
    · rw [v1]; exact Nat.le_of_lt h1p
    · rw [v2]; exact Nat.le_of_lt lx
    · rw [v3]; exact Nat.le_of_lt ly
  have e13 : ev c.C.p (look (base + 4096#64) s3) 13 = r6 c.C := (congrArg (Fin.ofNat c.C.p) v1).trans ((fe s ONEP).trans (by rw [hone]; grind))
  have P3 : Pt P (look (base + 4096#64) s3) := ⟨b3, by rw [e13]; exact hR, by
    cases P with
    | infinity => exact absurd rfl hP0
    | affine x y =>
      refine ⟨x, y, rfl, ?_, ?_⟩
      · rw [e13]; exact (congrArg (Fin.ofNat c.C.p) v2).trans ((fe s PX).trans (by rw [hrep.2.1]; grind))
      · rw [e13]; exact (congrArg (Fin.ofNat c.C.p) v3).trans ((fe s PY).trans (by rw [hrep.2.2]; grind))⟩
  refine WP.seq (WP.mono (near_st (W := mulW c) (V := [.v31]) (Q := fun m => Pt P m ∧ ∃ f, FwdW w P f m ∧ sl m 12 < p ∧ ev c.C.p m 12 = f * r6 c.C * r6 c.C) (q3.scr hs) fun m hx hm _ => ?_)
    fun s4 ⟨⟨m, ⟨p4, f, f4, l4, e4⟩, g4⟩, k4⟩ => ?_)
  · have sm (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m n = sl (look (base + 4096#64) s3) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    have pm := pt_w P3 fun n h1 h2 => sm n (by omega) (by omega)
    refine T.mono (tfwdW_ok H hT hP hP0 hx pm) fun m' ⟨f, a1, a2, a3, a4⟩ => ⟨⟨?_, f, a1, a2, ?_⟩, ?_, ?_⟩
    · exact pt_w pm fun n h1 h2 => sl_w (by omega) fun i h3 h4 => a4.w i (by simp only [tfWW]; omega)
    · rw [a3, ev_w (sm 13 (by decide) (by decide)), e13]
    · rw [M.ln, M.ln, a4.v _ (by decide)]
    · exact (Kv.refl _ _ _ _).trans a4 (by decide) (fun _ h => h) fun j hj => by simp only [tfWW] at hj; omega
  have m4 (n : Nat) (h : n < 34 + 2 * w) (h8 : n ≠ 8) : sl (look (base + 4096#64) s4) n = sl m n := sl_w h8 fun i h1 h2 => g4 i (by omega)
  have q4 := q3.trans k4
  -- Its inversion.
  refine WP.seq (WP.mono (out_ok (W := mulW c) h6 (q4.scr hs) (n := 12) (i := RZ) (by decide) (by decide) (by simp)) fun s5 ⟨v5, k5, u5⟩ => ?_)
  have l5 : sv c base s5 RZ < c.C.p := by rw [v5, m4 12 (by omega) (by decide), H.p]; exact l4
  have t5 : tmv c.C c.n base s5 (c.sl RZ) = f * r6 c.C := by
    rw [← t6]
    exact toM_fe hc.p_odd ((congrArg (Fin.ofNat c.C.p) (v5.trans (m4 12 (by omega) (by decide)))).trans e4)
  have q5 := q4.trans k5
  have F5 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q5.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q5.scr hs) (modP_of hc.toBaseCfgOk F5.mp) l5) fun s6 ⟨K6, U6, l6, v6⟩ => ?_)
  have q6 := q5.trans (Part.of K6.gpr (by rw [h6]; decide) K6.rd K6.wr K6.sp U6 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have hi : tmv c.C c.n base s6 (c.sl ACC) * (f * r6 c.C) = 1 := by
    rw [← t5]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s5 (c.sl RZ) ≠ 0 from t5 ▸ H.law.mul_ne_zero f4.nz hR)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v6).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  refine WP.mono (cp_ok (W := mulW c) h6 (q6.scr hs) (n := 12) (i := ACC) (by decide) (by decide) (by decide) (by decide)) fun s7 ⟨v7, k7, w7⟩ => ⟨q6.trans k7, ?_⟩
  have m7 (n : Nat) (h1 : 13 ≤ n) (h : n < 34 + 2 * w) : sl (look (base + 4096#64) s7) n = sl m n :=
    ((sl_w (by omega) fun i h1 h2 => w7 i (by omega) (by omega)).trans ((Part.look U6 hw (by omega) (by omega)).trans (Part.look u5 (fun w hw => by
      rw [List.mem_singleton.mp hw]
      have := (sl9 h9 (i := RZ) (by decide) (by decide)).1
      dsimp only; omega) (by omega) (by omega)))).trans (m4 n h (by omega))
  refine ⟨pt_w p4 fun n h1 h2 => m7 n h1 (by omega), ⟨f, fwdW_w f4 m7, ?_⟩, ?_⟩
  · have e : ev c.C.p (look (base + 4096#64) s7) 12 = _ := (congrArg (Fin.ofNat c.C.p) v7).trans (fe s6 ACC)
    rw [e]
    grind
  · rw [v7, ← H.p]; exact Nat.le_of_lt l6

theorem table_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (lx : sv c base s PX < c.C.p) (ly : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    P ≠ .infinity ∧ WP isa (table c) s fun t => Part (mulW c) base s t ∧ Tab P (look (base + 4096#64) t) :=
  tableW_ok tOk7 hc h6 hw H hs F hP lx ly hrep

/-- The curve meets what the multiplication's proofs need. -/
theorem crv (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (h3 : Weierstrass.AM3 Spec.P384.curve) : Proof.P384.AArch64.Crv Spec.P384.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end VG.Proof.Ecdh.AArch64.P384.Window
