module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Cache
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.TableCoZ
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Table
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.AArch64.BytesLen
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop

/-!
# Building the cache

Entry `a`'s `z` into `t2`, its square into `t0` and cube into `t1` (on the
co-Z programs' slots, `coZσ`: `2`, `3` and `4`), and both into the cache
(`cacheStep_ok`); the eight entries in turn (`cache_ok`), keeping the table.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.PubNaf

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64.PubNaf
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- The square and cube on numbered slots: `2 = 4²`, `3 = 4 · 2`. -/
def cubeN : List FOp := [.mul 2 4 4, .mul 3 4 2]

theorem cubeN_out : ∀ op ∈ cubeN, op.out < 11 := by decide
theorem cubeN_reads : readsOk cubeN [4] = true := by decide

theorem cubeN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    runOps cubeN e 2 = e 4 * e 4 ∧ runOps cubeN e 3 = e 4 * (e 4 * e 4) := ⟨rfl, rfl⟩

theorem cube_eq (K : WinCfg) :
    [FOp.mul K.S.t0 K.S.t2 K.S.t2, .mul K.S.t1 K.S.t2 K.S.t0] = cubeN.map (CoZ.rename (coZσ K)) := rfl

/-- Words of the table survive changes away from it. -/
theorem tbl_away {K : WinCfg} {size m : Nat} (hL : WinLay K size) (hC : CacheLay K size)
    {base : Addr} {mm mm' : Mem} {W : List (Nat × Nat)} (hU : Unch base W mm mm') (hW : Away K m W)
    (hn : base.toNat + size ≤ 2 ^ 64) {i : Nat} (hi : i < 24) :
    wordsVal mm' base (K.tbl + 8 * K.M.n * i) K.M.n = wordsVal mm base (K.tbl + 8 * K.M.n * i) K.M.n := by
  have hs : K.tbl + 8 * K.M.n * i ∈ winSlots K := by
    simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K hi)
  refine hU.wordsVal (fun w hw => ?_) (by have := hL.lay.le _ hs; omega_using [hn, this])
  rcases hW w hw with ⟨-, ht⟩ | hw1
  · exact ht i hi
  · left
    have := hC.slots _ hs
    have : cacheAt K 1 ≤ cacheAt K (m + 1) := by rw [cacheAt_eq K (m + 1)]; omega_arith
    omega_arith

theorem OddTbl.away {K : WinCfg} {C : Curve} {base : Addr} {size m : Nat} (hL : WinLay K size)
    (hC : CacheLay K size) {P : Point C} {s s' : State} (hT : OddTbl K C base P 8 s)
    {W : List (Nat × Nat)} (hU : Unch base W s.mem s'.mem) (hW : Away K m W)
    (hn : base.toNat + size ≤ 2 ^ 64) : OddTbl K C base P 8 s' := by
  intro j h1 h8
  have T := hT j h1 h8
  have e : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
      wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K h1 h8 x hx
    exact tbl_away hL hC hU hW hn hi
  refine ⟨fun x hx => by rw [e x hx]; exact T.1 x hx, ?_⟩
  have ex : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
      tmv C K.M.n base s' x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [e x hx]
  rw [ex _ (by simp), ex _ (by simp), ex _ (by simp)]
  exact T.2

/-- Entry `a`'s `z` into `t2`. -/
theorem cacheLoad_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : NafLay K size)
    {V : List Nat} {E : Nat → Fe C} {u : State} (hI : Inv K.M base size C.p (· ∈ winSlots K) V E u)
    {a : Nat} (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hV : (K.tblPt a).z ∈ V)
    (h19 : u.gpr .x19 = BitVec.ofNat 64 (9 - a)) :
    WP isa (.block (cacheLoad K)) u fun t => OpKeep K.M base K.S.t2 u t ∧
      Inv K.M base size C.p (· ∈ winSlots K) (K.S.t2 :: V) (Fun.update E K.S.t2 (E (K.tblPt a).z)) t := by
  have hW := hL.win
  have h6 := hL.n6
  have hs := hI.scr
  have t2s : K.S.t2 ∈ winOther K := by simp [winOther, rcbW]
  have hz : (K.tblPt a).z ∈ winSlots K := hI.sl _ hV
  have ez : (K.tblPt a).z = stride K * (a - 1) + (K.tbl + 16 * K.M.n) := by
    simp only [WinCfg.tblPt, stride]; omega_arith
  have lz := hW.lay.le _ hz
  have hne : K.S.t2 ≠ (K.tblPt a).z := fun he => by
    obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K ha1 ha8 (K.tblPt a).z (by simp)
    have := hW.tbl_apart (List.mem_append_right _ t2s) hi
    have n0 := hW.n0
    rw [← e, ← he] at this
    omega_arith
  have hap := hW.lay.apart _ _ (winOther_mem t2s) hz hne
  have tb8 := tbl8 hL.al
  unfold cacheLoad
  rw [show ([.movz .x .x2 8 0, .sub .x .x2 .x2 .x19, .movz .x .x17 (BitVec.ofNat 16 (stride K)) 0,
      .mul .x .x2 .x2 .x17, .add .x .x16 .x0 .x2] : List Instr) =
    ([.movz .x .x2 8 0, .sub .x .x2 .x2 .x19] : List Instr) ++ [.movz .x .x17 (BitVec.ofNat 16 (stride K)) 0,
      .mul .x .x2 .x2 .x17, .add .x .x16 .x0 .x2] from rfl, List.append_assoc, WP.block_append_iff]
  refine WP.mono (cacheIndex_ok hs.x0 h19 ha1 ha8) fun s₁ ⟨x0₁, x2₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (entryAddr2_ok K x0₁ x2₁ (by simp only [stride]; omega_arith)) fun s₂ ⟨x16₂, k₂⟩ => ?_
  have hs₂ := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
  have m₂ : s₂.mem = u.mem := k₂.mem.trans k₁.mem
  rw [ez] at lz hap
  refine WP.mono (ldOff_ok (by decide) hs₂ x16₂ (dst := K.S.t2) (n := K.M.n) (hW.lay.le _ (winOther_mem t2s))
    (hL.al.sl _ (winOther_mem t2s)) (o := K.tbl + 16 * K.M.n) (by omega_arith) (by omega_arith)
    (by omega_arith) K.M.n (Nat.le_refl _)) fun t ⟨e, k₃, O⟩ => ?_
  have ev : wordsVal t.mem base K.S.t2 K.M.n = wordsVal u.mem base (K.tblPt a).z K.M.n := by
    rw [← m₂, ez]
    exact wordsVal_of_words₂ _ _ _ fun i hi => e i hi
  have hk : OpKeep K.M base K.S.t2 u t :=
    ⟨fun r hr => by
      have nr : ∀ q ∈ [Reg.x2, .x4, .x16, .x17], r ≠ q := fun q hq he => hr (by
        subst he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp [clob])
      rw [k₃.gpr r (by simpa using nr .x4 (by simp)),
        k₂.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨nr _ (by simp), nr _ (by simp), nr _ (by simp)⟩),
        k₁.gpr r (by simpa using nr .x2 (by simp))],
      k₃.rd.trans (k₂.rd.trans k₁.rd), k₃.wr.trans (k₂.wr.trans k₁.wr), k₃.sp.trans (k₂.sp.trans k₁.sp),
      fun x hx _ => by rw [O x hx, m₂]⟩
  refine ⟨hk, hI.update hW.lay (winOther_mem t2s) hk ?_ ?_⟩
  · rw [ev]; exact hI.lt _ hV
  · rw [ev]; exact hI.val _ hV

/-- Entry `a`'s `Z²` and `Z³` into the cache. -/
theorem cacheStep_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : NafLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {P : Point C} {u : State}
    (hs : Scr u base size) (hM : ModOkA K.M size C.p u.mem base) (hT : OddTbl K C base P 8 u)
    {a : Nat} (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (h19 : u.gpr .x19 = BitVec.ofNat 64 (9 - a))
    (h20 : u.gpr .x20 = off base (16 * K.M.n * (a - 1))) :
    WP isa (cacheStep K) u fun v =>
      Scr v base size ∧ KeepRegs (nafClob K.M.n) u v ∧
      Unch base ([(cacheAt K a, 16 * K.M.n)] ++ loopW K) u.mem v.mem ∧
      ModOkA K.M size C.p v.mem base ∧
      wordsVal v.mem base (cacheAt K a) K.M.n < C.p ∧
      wordsVal v.mem base (cacheAt K a + 8 * K.M.n) K.M.n < C.p ∧
      tmv C K.M.n base v (cacheAt K a) =
        tmv C K.M.n base u (K.tblPt a).z * tmv C K.M.n base u (K.tblPt a).z ∧
      tmv C K.M.n base v (cacheAt K a + 8 * K.M.n) =
        tmv C K.M.n base u (K.tblPt a).z *
          (tmv C K.M.n base u (K.tblPt a).z * tmv C K.M.n base u (K.tblPt a).z) ∧
      v.gpr .x19 = BitVec.ofNat 64 (8 - a) ∧ v.gpr .x20 = off base (16 * K.M.n * a) := by
  have hW := hL.win
  have hC := hL.cache
  have hn := hs.nowrap
  have hn0 := hW.n0
  have h10 : K.M.n < 10 := by have := hL.n6; omega_arith
  have hz : (K.tblPt a).z ∈ winSlots K := tbl_slot ha1 ha8 _ (by simp)
  have t2s : K.S.t2 ∈ winOther K := by simp [winOther, rcbW]
  have t0s : K.S.t0 ∈ winOther K := by simp [winOther, rcbW]
  have t1s : K.S.t1 ∈ winOther K := by simp [winOther, rcbW]
  -- `t2 = z`.
  rw [cacheStep]
  refine WP.seq (WP.mono (cacheLoad_ok hL
    (inv_of hs hM (V := [(K.tblPt a).z]) (fun x hx => by simp at hx; subst hx; exact hz)
      (fun x hx => by simp at hx; subst hx; exact (hT a ha1 ha8).1 _ (by simp)))
    ha1 ha8 (List.mem_singleton_self _) h19) fun u₁ ⟨k₁, I₁⟩ => ?_)
  -- `t0 = z²`, `t1 = z³`.
  rw [cube_eq]
  refine WP.seq (WP.mono (coZ_ok hL hp (coZσ_ren hW) cubeN_out cubeN_reads (F := none) (fun _ h => by cases h) I₁
    (by intro i hi; simp at hi; subst hi; exact List.mem_cons_self ..)) fun u₂ ⟨k₂, U₂, I₂, e₂⟩ => ?_)
  have ve : ∀ i ∈ [2, 3], coZσ K i ∈ (cubeN.map (FOp.rename (coZσ K))).map FOp.out := by
    intro i hi
    exact out_mem (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl <;> decide)
  obtain ⟨v0, l0⟩ := written_val I₂ (ve 2 (by simp))
  obtain ⟨v1, l1⟩ := written_val I₂ (ve 3 (by simp))
  rw [e₂ 2] at v0
  rw [e₂ 3] at v1
  obtain ⟨r0, r1⟩ := cubeN_run (fun j => Fun.update (tmv C K.M.n base u) K.S.t2
    (tmv C K.M.n base u (K.tblPt a).z) (coZσ K j))
  have c4 : coZσ K 4 = K.S.t2 := rfl
  simp only [c4, Fun.update_self] at r0 r1
  rw [r0] at v0
  rw [r1] at v1
  change tmv C K.M.n base u₂ K.S.t0 = _ at v0
  change tmv C K.M.n base u₂ K.S.t1 = _ at v1
  change wordsVal u₂.mem base K.S.t0 K.M.n < C.p at l0
  change wordsVal u₂.mem base K.S.t1 K.M.n < C.p at l1
  -- The copies into the cache.
  have hca := cacheAt_eq K a
  have ht := hC.top
  have hm8 := Nat.mul_le_mul_left (16 * K.M.n) (show a - 1 + 1 ≤ 8 by omega_arith)
  rw [Nat.mul_add, Nat.mul_one] at hm8
  have lo0 := hC.slots _ (winOther_mem t0s)
  have lo1 := hC.slots _ (winOther_mem t1s)
  have le0 := hW.lay.le _ (winOther_mem t0s)
  have le1 := hW.lay.le _ (winOther_mem t1s)
  have al0 := hL.al.sl _ (winOther_mem t0s)
  have al1 := hL.al.sl _ (winOther_mem t1s)
  have alc : cacheAt K a % 8 = 0 := by
    have e16 : 16 * K.M.n * (a - 1) = 8 * (2 * K.M.n * (a - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hca, e16]; have := hC.al; omega_arith
  have sc₂ : Scr u₂ base size := I₂.scr
  have x19₂ : u₂.gpr .x19 = BitVec.ofNat 64 (9 - a) :=
    (k₂.gpr _ (x19_not_clob _)).trans ((k₁.gpr _ (x19_not_clob _)).trans h19)
  have x20₂ : u₂.gpr .x20 = off base (16 * K.M.n * (a - 1)) :=
    (k₂.gpr _ (x20_not_clob' h10)).trans ((k₁.gpr _ (x20_not_clob' h10)).trans h20)
  have pa : 16 * K.M.n * (a - 1) + cacheAt K 1 = cacheAt K a := by rw [hca]; omega_arith
  have pb : 16 * K.M.n * (a - 1) + (cacheAt K 1 + 8 * K.M.n) = cacheAt K a + 8 * K.M.n := by rw [hca]; omega_arith
  have cal := hC.al
  unfold cacheStore
  rw [WP.block_append_iff]
  refine WP.mono (stOff_ok (by decide) sc₂ x20₂ (o := cacheAt K 1) (src := K.S.t0) (n := K.M.n) cal
    (by omega_arith) le0 al0 (by omega_arith) K.M.n (Nat.le_refl _)) fun u₃ ⟨f₃, k₃, O₃⟩ => ?_
  rw [pa] at O₃
  have w₃ : wordsVal u₃.mem base (cacheAt K a) K.M.n = wordsVal u₂.mem base K.S.t0 K.M.n :=
    wordsVal_of_words₂ _ _ _ fun i hi => by rw [← pa]; exact f₃ i hi
  have sc₃ := sc₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (stOff_ok (by decide) sc₃ ((k₃.gpr _ (by decide)).trans x20₂) (o := cacheAt K 1 + 8 * K.M.n)
    (src := K.S.t1) (n := K.M.n) (by omega_arith)
    (by omega_arith) le1 al1 (by omega_arith) K.M.n (Nat.le_refl _)) fun u₄ ⟨f₄, k₄, O₄⟩ => ?_
  rw [pb] at O₄
  have w₄' : wordsVal u₄.mem base (cacheAt K a + 8 * K.M.n) K.M.n = wordsVal u₃.mem base K.S.t1 K.M.n :=
    wordsVal_of_words₂ _ _ _ fun i hi => by rw [← pb]; exact f₄ i hi
  have sc₄' := sc₃.of_keepRegs k₄ (by decide)
  rw [show ([.addImm .x .x20 .x20 (16 * K.M.n), decCounter] : List Instr) =
    [.addImm .x .x20 .x20 (16 * K.M.n)] ++ [decCounter] from rfl, WP.block_append_iff]
  refine WP.mono (addImm_ok u₄ (d := .x20) (n := .x20) (imm := 16 * K.M.n) (by omega_arith)) fun u₅ ⟨a₅, k₅⟩ => ?_
  have x19₅ : u₅.gpr .x19 = BitVec.ofNat 64 (9 - a) := by
    rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), x19₂]
  refine WP.mono (decCounter_ok u₅ (by omega_arith) (by omega_arith) x19₅) fun v ⟨x19v, k₆⟩ => ?_
  have sc₄ := (sc₄'.of_keeps k₅ (by decide)).of_keeps k₆ (by decide)
  have m₆ : v.mem = u₄.mem := k₆.mem.trans k₅.mem
  have w₄ : wordsVal v.mem base (cacheAt K a + 8 * K.M.n) K.M.n = wordsVal u₃.mem base K.S.t1 K.M.n := by
    rw [m₆]; exact w₄'
  rw [← m₆] at O₄
  have U₃ := O₃.unch
  have U₄ := O₄.unch
  have t1₃ : wordsVal u₃.mem base K.S.t1 K.M.n = wordsVal u₂.mem base K.S.t1 K.M.n :=
    U₃.wordsVal (fun w hw => by simp at hw; subst hw; omega_arith) (by omega_arith)
  have c0₄ : wordsVal v.mem base (cacheAt K a) K.M.n = wordsVal u₃.mem base (cacheAt K a) K.M.n :=
    U₄.wordsVal (fun w hw => by simp at hw; subst hw; omega_arith) (by omega_arith)
  -- The frame.
  have Uall : Unch base ([(cacheAt K a, 16 * K.M.n)] ++ loopW K) u.mem v.mem := by
    have h12 : Unch base (loopW K) u.mem u₂.mem := by
      refine ((progKeep_of_op k₁ (List.mem_singleton_self _)).unch.trans U₂).mono fun w hw => ?_
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        simp only [VG.Proof.Weierstrass.AArch64.loopW, List.mem_append, List.mem_map, List.mem_singleton]
        rcases hw with rfl | rfl
        · exact Or.inl ⟨_, t2s, rfl⟩
        · exact Or.inr rfl
      · exact hw
    refine (h12.trans (U₃.trans U₄)).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · refine ⟨(cacheAt K a, 16 * K.M.n), List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp only <;> omega_arith
  have hk : KeepRegs (nafClob K.M.n) u v := by
    have kc : ∀ r ∈ [Reg.x4], r ∈ nafClob K.M.n := fun r hr => nafClob_mem (by
      simp only [List.mem_singleton] at hr; subst hr; simp)
    have kd : ∀ r ∈ [Reg.x20], r ∈ nafClob K.M.n := fun r hr => nafClob_mem (by
      simp only [List.mem_singleton] at hr; subst hr; simp)
    have ke : ∀ r ∈ [Reg.x19], r ∈ nafClob K.M.n := fun r hr => nafClob_mem (by
      simp only [List.mem_singleton] at hr; subst hr; simp)
    exact (((⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : KeepRegs (clob K.M.n) u u₁).mono clob_nafClob).trans
      ((k₂.mono clob_nafClob).trans ((k₃.mono kc).trans ((k₄.mono kc).trans
        (((Keeps.regs k₅).mono kd).trans ((Keeps.regs k₆).mono ke))))))
  have hM₄ : ModOkA K.M size C.p v.mem base := hM.unch Uall (fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · simp at hw; subst hw; have := hC.mo; exact Or.inl (by simp only; omega_arith)
    · exact winW_mo hW hM w (loopW_sub K w hw)) hn
  refine ⟨sc₄, hk, Uall, hM₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c0₄, w₃]; exact l0
  · rw [w₄, t1₃]; exact l1
  · show toM _ _ _ = _; rw [c0₄, w₃]; exact v0
  · show toM _ _ _ = _; rw [w₄, t1₃]; exact v1
  · rw [x19v]; congr 1; omega_arith
  · rw [k₆.gpr _ (by decide), a₅, k₄.gpr _ (by decide), k₃.gpr _ (by decide), x20₂]
    simp only [off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [← Nat.mul_succ, show (a - 1).succ = a by omega_arith]

/-- What the cache's construction keeps, with entries `1 … m` cached. -/
def CacheInv (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s : State) (m : Nat) (t : State) : Prop :=
  Scr t base size ∧ KeepRegs (nafClob K.M.n) s t ∧ Unch base (cacheW K ++ loopW K) s.mem t.mem ∧
    ModOkA K.M size C.p t.mem base ∧ OddTbl K C base P 8 t ∧ CacheUpTo K C base m t

/-- One more entry into the cache, keeping the table. -/
theorem cacheNext_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : NafLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {P : Point C} {s t : State} (hs : Scr s base size)
    {m : Nat} (hm : m + 1 ≤ 8) (hI : CacheInv K C base size P s m t)
    (h19 : t.gpr .x19 = BitVec.ofNat 64 (8 - m)) (h20 : t.gpr .x20 = off base (16 * K.M.n * m)) :
    WP isa (cacheStep K) t fun v => CacheInv K C base size P s (m + 1) v ∧
      v.gpr .x19 = BitVec.ofNat 64 (8 - (m + 1)) ∧ v.gpr .x20 = off base (16 * K.M.n * (m + 1)) := by
  have hW := hL.win
  have hC := hL.cache
  have hn := hs.nowrap
  obtain ⟨st, kt, Ut, Mt, Tt, Ct⟩ := hI
  refine WP.mono (cacheStep_ok hL hp st Mt Tt (a := m + 1) (by omega_arith) hm
    (by rw [h19]; congr 1; omega_arith) (by rw [h20]; rfl))
    fun v ⟨sv, kv, Uv, Mv, l0, l1, e0, e1, v19, v20⟩ => ?_
  have hA : Away K m ([(cacheAt K (m + 1), 16 * K.M.n)] ++ loopW K) :=
    away_append (fun w hw => by simp at hw; subst hw; exact Or.inr (Nat.le_refl _))
      (away_loopW hW hC m)
  have Tv := OddTbl.away hW hC Tt Uv hA hn
  have tz : tmv C K.M.n base v (K.tblPt (m + 1)).z = tmv C K.M.n base t (K.tblPt (m + 1)).z := by
    obtain ⟨i, hi, ez, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_arith) hm (K.tblPt (m + 1)).z (by simp)
    show toM _ _ _ = toM _ _ _; rw [ez, tbl_away hW hC Uv hA hn hi]
  refine ⟨⟨sv, kt.trans kv, ?_, Mv, Tv, fun a h1 ha => ?_⟩, v19, v20⟩
  · refine (Ut.trans Uv).cover fun w hw => ?_
    have hca := cacheAt_eq K (m + 1)
    have hm8 := Nat.mul_le_mul_left (16 * K.M.n) (show m + 1 - 1 + 1 ≤ 8 by omega_arith)
    rw [Nat.mul_add, Nat.mul_one] at hm8
    have hc : (cacheAt K 1, 128 * K.M.n) ∈ cacheW K ++ loopW K :=
      List.mem_append_left _ (List.mem_singleton_self _)
    simp only [cacheW, List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | hw) | rfl | hw
    · exact ⟨_, hc, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · refine ⟨_, hc, ?_⟩
      simp only; omega_arith
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
  · rcases Nat.lt_or_ge a (m + 1) with ha' | ha'
    · exact CacheUpTo.unch hW hC (by omega_arith) Ct Uv hA hn a h1 (by omega_arith)
    · obtain rfl : a = m + 1 := by omega_arith
      exact ⟨l0, l1, by rw [tz]; exact e0, by rw [tz]; exact e1⟩

/-- The eight entries into the cache, keeping the table. -/
theorem cache_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : NafLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {P : Point C} {s : State}
    (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base) (hT : OddTbl K C base P 8 s) :
    WP isa (cache K) s fun t =>
      Scr t base size ∧ KeepRegs (nafClob K.M.n) s t ∧ Unch base (cacheW K ++ loopW K) s.mem t.mem ∧
      ModOkA K.M size C.p t.mem base ∧ OddTbl K C base P 8 t ∧ CacheUpTo K C base 8 t := by
  rw [cache]
  rw [show ([.addImm .x .x20 .x0 0, .movz .x .x19 8 0] : List Instr) =
    [.addImm .x .x20 .x0 0] ++ [.movz .x .x19 (BitVec.ofNat 16 8) 0] from rfl]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (addImm_ok s (d := .x20) (n := .x0) (imm := 0) (by decide)) fun s₁ ⟨a₁, k₁⟩ => ?_
  refine WP.mono (setCounter_ok s₁ (j := 8) (by decide)) fun s₂ ⟨b₂, k₂⟩ => ?_
  have sc := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
  have m₂ : s₂.mem = s.mem := k₂.mem.trans k₁.mem
  have kk : KeepRegs (nafClob K.M.n) s s₂ :=
    ((Keeps.regs k₁).mono fun r hr => nafClob_mem (by simp only [List.mem_singleton] at hr; subst hr; simp)).trans
      ((Keeps.regs k₂).mono fun r hr => nafClob_mem (by simp only [List.mem_singleton] at hr; subst hr; simp))
  have x20 : s₂.gpr .x20 = off base (16 * K.M.n * (8 - 8)) := by
    rw [k₂.gpr _ (by decide), a₁, hs.x0]; simp [off]
  refine countLoop_ok (n := 8) (Inv := fun j t => CacheInv K C base size P s (8 - j) t ∧
      t.gpr .x19 = BitVec.ofNat 64 j ∧ t.gpr .x20 = off base (16 * K.M.n * (8 - j))) (by decide)
    (fun j t h1 h8 ⟨hI, t19, t20⟩ => ?_) (fun t hI => hI.1) (by decide)
    ⟨⟨sc, kk, m₂ ▸ Unch.refl _ _ _, m₂ ▸ hM, fun i h1 h8 => ?_, fun a h1 h0 => by omega_arith⟩, b₂, x20⟩
  · refine WP.mono (cacheNext_ok hL hp hs (m := 8 - j) (by omega_arith) hI
      (by rw [t19]; congr 1; omega_arith) t20) fun v ⟨I, v19, v20⟩ => ?_
    have e : 8 - j + 1 = 8 - (j - 1) := by omega_arith
    have e' : 8 - (8 - j + 1) = j - 1 := by omega_arith
    rw [e] at I v20
    rw [e'] at v19
    exact ⟨⟨I, v19, v20⟩, v19⟩
  · have T := hT i h1 h8
    simp only [tmv, m₂] at T ⊢
    exact T

end VG.Proof.Weierstrass.AArch64.PubNaf
