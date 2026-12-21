module
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase

import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowTable
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowEntry
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowQuad
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop

/-!
# The window method on AArch64

The table `[1 … 8]P` (`build_ok`: `P`, then `[m + 1]P = [m]P + P` by the
complete addition), then, from `R = O`, iterations (`winStep_ok`) that multiply
`R` by 16 (`quad_ok`: four doublings in Jacobian coordinates, `jac_ok`, and
`Y = 1` where the result is `O`, `ySel_ok`) and add the entry of the digit (`winEntry_ok`: selected in
constant time, its `y` negated for a negative digit), so that `R`, which
represented `[winE k J (j+1)]P`, represents `[winE k J j]P` (`win_add`). After
all `J` digits `R` represents `[k - 8 Σ_{i<J} 16^i]P` (`window_ok`), for
`k < 16^J` whose bits are the table at `K.bits`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- An iteration. -/
theorem winStep_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s₀ : State} (hF : WinFixed K C base s₀ P k)
    (hk8 : 8 * geom K.J ≤ k) {j : Nat} {s : State} (hj : 1 ≤ j) (hjn : j ≤ K.J)
    (hI : WinInv K C base size k P s₀ s j) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s₀.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa) :
    WP isa (WinCfg.step K pa) s fun s' =>
      WinInv K C base size k P s₀ s' (j - 1) ∧ s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have hJ := hL.J
  rw [WinCfg.step]
  refine WP.seq (WP.mono (decCounter_ok s hj (by omega_using [hjn, hJ]) hI.x19) fun s₁ ⟨b₁, k₁⟩ => ?_)
  obtain hS₁ : WinSt K C base size P s₀ s₁ := hI.st.next hL (hI.st.scr.of_keeps k₁ (by decide))
    ((Keeps.regs k₁).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [combClob]))
    (by rw [k₁.mem]; exact Unch.refl _ _ _)
  obtain lt₁ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₁.mem base x K.M.n < C.p := by
    rw [k₁.mem]; exact hI.lt
  obtain rep₁ : Rep C (tmv C K.M.n base s₁ K.R.x) (tmv C K.M.n base s₁ K.R.y)
      (tmv C K.M.n base s₁ K.R.z) (mul (winE k K.J j) P) := by
    obtain e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [k₁.mem]
    rw [e, e, e]; exact hI.rep
  refine WP.seq (WP.mono (quad_ok hL hA hp hC hM3 hP hpn hone_lt hone hF hS₁ (by omega_using [hjn, hJ]) b₁ lt₁ rep₁)
    fun s₅ ⟨S₅, x₅, l₅, r₅⟩ => ?_)
  obtain hx₅ : s₅.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [x₅, b₁]
  obtain ⟨-, -, -, hz₅⟩ := S₅.ro_tmv hL hF
  obtain hbits₅ : ∀ t < 4 * K.J, s₅.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      have := hL.bits
      rw [S₅.unch.byte (fun w hw => by have := hL.bits_w w hw; omega_using [ht, this]) (by have := S₅.scr.nowrap; omega_arith)]
      exact hF.bits t ht
  refine WP.seq (WP.mono (winEntry_ok hL hA hC (P := P) hpn hone_lt hone S₅.scr S₅.mod
    (i := j - 1) (by omega_using [hjn, hJ]) hx₅ hbits₅ hz₅ S₅.tbl) fun s₆ E₆ => ?_)
  have hn := S₅.scr.nowrap
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ loopW K := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inr rfl
  obtain S₆ := S₅.next hL E₆.scr E₆.keep (E₆.unch.mono hEW)
  -- `R` is apart from what the entry writes.
  obtain ⟨-, -, -, hRo, -⟩ := hL.other_ne
  obtain eR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₆.mem base x K.M.n = wordsVal s₅.mem base x K.M.n := by
    intro x hx
    obtain hxw : x ∈ winWs K := winOther_ws K x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> win_in)
    refine E₆.unch.wordsVal (fun w hw => ?_) (by
      have := hL.lay.le x (winWs_slots K x hxw); omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hne : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ≠ y := fun y hy e => hRo x hx (by
      rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp)
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.lay.tmp x (winWs_slots K x hxw)
  obtain lt₆ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₆.mem base x K.M.n < C.p := fun x hx => by
    rw [eR x hx]; exact l₅ x hx
  obtain rep₆ : Rep C (tmv C K.M.n base s₆ K.R.x) (tmv C K.M.n base s₆ K.R.y)
      (tmv C K.M.n base s₆ K.R.z) (mul (16 * winE k K.J j) P) := by
    obtain e : ∀ x ∈ [K.R.x, K.R.y, K.R.z], tmv C K.M.n base s₆ x = tmv C K.M.n base s₅ x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [eR x hx]
    rw [e _ (by simp), e _ (by simp), e _ (by simp)]; exact r₅
  refine WP.mono (sumStep_ok hL hA hp hC hM3 hF S₆ (hC.onCurve_mul hP _)
    (onCurve_winPt hC hP k (j - 1)) lt₆ E₆.lt rep₆ E₆.rep hpa hr hfar) fun s₇ ⟨S₇, x₇, l₇, r₇⟩ => ?_
  obtain hadd := win_add hC hP (k := k) (J := K.J) (j := j - 1) hk8 (by omega_using [hjn, hJ])
  rw [Nat.sub_add_cancel hj] at hadd
  rw [hadd] at r₇
  obtain hx₇ : s₇.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [x₇, E₆.x19, hx₅]
  exact ⟨⟨S₇, hx₇, l₇, r₇⟩, hx₇⟩

/-- A window implementation satisfying the usual window pre- and postconditions. -/
def WindowOk (K : WinCfg) (pa : Option AddFn) (code : Prog isa) : Prop :=
  ∀ {C : Curve} {base : Addr} {size k : Nat}, WinLay K size → WinA K →
    UnitMod C.p (2 ^ (64 * K.M.n)) → Law C → AM3 C → ∀ {P : Point C},
    onCurve C P = true → C.p < 2 ^ (64 * K.M.n) → K.one < C.p →
    toM C.p (2 ^ (64 * K.M.n)) K.one = 1 → ∀ {s : State}, Scr s base size →
    ModOkA K.M size C.p s.mem base → WinFixed K C base s P k → k < 16 ^ K.J →
    8 * geom K.J ≤ k → AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa →
    AddReady base K.M s.mem K.S pa → AddFar K.M K.S (winW K) pa →
    WP isa code s fun t => KeepRegs (combClob K.M.n) s t ∧
      Unch base (winW K) s.mem t.mem ∧ ModOkA K.M size C.p t.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t K.R.x) (tmv C K.M.n base t K.R.y) (tmv C K.M.n base t K.R.z)
        (mul (k - 8 * geom K.J) P)

/-- `[k - 8 Σ_{i<J} 16^i]P` into `R`, for `8 Σ_{i<J} 16^i ≤ k < 16^J` whose bits
are the table at `K.bits`; only `combClob` and `winW` change. -/
theorem window_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hF : WinFixed K C base s P k) (hk : k < 16 ^ K.J)
    (hk8 : 8 * geom K.J ≤ k) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa) :
    WP isa (WinCfg.window K pa) s fun s' => KeepRegs (combClob K.M.n) s s' ∧
      Unch base (winW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (k - 8 * geom K.J) P) := by
  have hn := hs.nowrap
  have hJ := hL.J
  rw [WinCfg.window]
  refine WP.seq (WP.mono (build_ok hL hA hp hC hM3 hP hs hM hF hpa hr hfar (ca := none) (fun _ h => by cases h)) fun s₁ B => ?_)
  obtain S₁ : WinSt K C base size P s s₁ :=
    ⟨B.scr, B.keep.mono fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [combClob]
      · exact clob_combClob r hr, B.unch, B.mod, B.tbl⟩
  obtain ⟨rxy, rxz, ryz, -⟩ := hL.other_ne
  obtain wR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain le : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ size := fun x hx =>
    hL.lay.le x (winOther_mem (wR x hx))
  obtain al : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x % 8 = 0 := fun x hx => hA.sl x (winOther_mem (wR x hx))
  obtain ap := fun {x y} (hx : x ∈ [K.R.x, K.R.y, K.R.z]) (hy : y ∈ [K.R.x, K.R.y, K.R.z]) (h : x ≠ y) =>
    hL.apart₂ (winOther_ws K x (wR x hx)) (winOther_ws K y (wR y hy)) h
  obtain axy := ap (x := K.R.x) (y := K.R.y) (by simp) (by simp) rxy
  obtain axz := ap (x := K.R.x) (y := K.R.z) (by simp) (by simp) rxz
  obtain ayz := ap (x := K.R.y) (y := K.R.z) (by simp) (by simp) ryz
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  refine WP.seq ?_
  rw [WinCfg.init, List.append_assoc, List.append_assoc, WP.block_append_iff]
  obtain W1 := setConst_ok S₁.scr (n := K.M.n) (o := K.R.x) (x := 0) (le _ (by simp)) (al _ (by simp))
    (Nat.two_pow_pos _)
  refine WP.mono W1 fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := S₁.scr.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  obtain W2 := setConst_ok hs₂ (n := K.M.n) (o := K.R.y) (x := K.one) (le _ (by simp)) (al _ (by simp))
    (Nat.lt_trans hone_lt hpn)
  refine WP.mono W2 fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  obtain W3 := setConst_ok hs₃ (n := K.M.n) (o := K.R.z) (x := 0) (le _ (by simp)) (al _ (by simp))
    (Nat.two_pow_pos _)
  refine WP.mono W3 fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  refine WP.mono (setCounter_ok s₄ (j := K.J) (by omega_using [hJ])) fun s₅ ⟨b₅, k₅⟩ => ?_
  obtain hU : Unch base (loopW K) s₁.mem s₅.mem := by
    rw [k₅.mem]
    refine (O₂.unch.trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    refine Or.inl ⟨w.1, ?_, ?_⟩
    · rcases hw with rfl | rfl | rfl
      · exact wR _ (by simp)
      · exact wR _ (by simp)
      · exact wR _ (by simp)
    · rcases hw with rfl | rfl | rfl <;> rfl
  obtain c1 : ∀ r ∈ [Reg.x1], r ∈ combClob K.M.n := fun r hr =>
    combClob_mem (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hr)))
  obtain S₅ : WinSt K C base size P s s₅ := S₁.next hL (hs₄.of_keeps k₅ (by decide))
    ((((k₂.mono c1).trans (k₃.mono c1)).trans (k₄.mono c1)).trans
      ((Keeps.regs k₅).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                                simp [combClob]))) hU
  obtain b64 : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := le x hx; omega_using [hn, this]
  obtain vx : wordsVal s₅.mem base K.R.x K.M.n = 0 := by
    rw [k₅.mem, O₄.wordsVal axz (b64 _ (by simp)), O₃.wordsVal axy (b64 _ (by simp)), e₂]
  obtain vy : wordsVal s₅.mem base K.R.y K.M.n = K.one := by
    rw [k₅.mem, O₄.wordsVal ayz (b64 _ (by simp)), e₃]
  obtain vz : wordsVal s₅.mem base K.R.z K.M.n = 0 := by rw [k₅.mem, e₄]
  obtain I₅ : WinInv K C base size k P s s₅ K.J := by
    refine ⟨S₅, b₅, fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [vx]; exact hp0
      · rw [vy]; exact hone_lt
      · rw [vz]; exact hp0
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [vx, vy, vz, toM_zero, hone, winE_top hk, mul_zero_pt']
      exact rep_infinity' hC
  exact countLoop_ok (Inv := fun j s' => WinInv K C base size k P s s' j) (n := K.J) (by omega_using [hJ])
    (fun j s' h1 h2 hi => winStep_ok hL hA hp hC hM3 hP hpn hone_lt hone hF hk8 h1 h2 hi hpa hr hfar)
    (fun s' hi => ⟨hi.st.keep, hi.st.unch, hi.st.mod, hi.lt, by rw [← winE_zero]; exact hi.rep⟩)
    hJ.1 I₅

/-- The original inline window satisfies the interface. -/
theorem windowCode_ok (K : WinCfg) (pa : Option AddFn) : WindowOk K pa (WinCfg.window K pa) := by
  intro C base size k hL hA hp hC hM3 P hP hpn hone_lt hone s hs hM hF hk hk8 hpa hr hfar
  exact window_ok hL hA hp hC hM3 hP hpn hone_lt hone hs hM hF hk hk8 hpa hr hfar

end VG.Proof.Weierstrass.AArch64
