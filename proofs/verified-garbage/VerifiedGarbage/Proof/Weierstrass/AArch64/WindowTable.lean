module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.WinSelect

/-!
# The window method on AArch64: the table

The table `[1 … 8]P`: `P`, then `[m + 1]P = [m]P + P` by the complete addition (`build_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- The table's invariant: entries `[1 … m]P` built. -/
structure BuildInv (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  scr : Scr s base size
  keep : KeepRegs (.x19 :: clob K.M.n) s₀ s
  unch : Unch base (winW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  tbl : TblOk K C base P m s

theorem tblPt_slots (K : WinCfg) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], x ∈ winSlots K ∧ x ∈ winWs K := by
  intro x hx
  obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K h1 h8 x hx
  refine ⟨?_, winTbl_ws K hi⟩
  simp only [winSlots, List.mem_append]
  exact Or.inr (winTbl_mem K hi)

/-- The table's entries `[1 … m]P`, `E = [m]P`, and `x19 = 8 - m`: what holds
between the additions that build the table. -/
structure BuildInvE (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  inv : BuildInv K C base size P s₀ m s
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) (mul m P)
  x19 : s.gpr .x19 = BitVec.ofNat 64 (8 - m)

/-- `x2 = x19 - i`. -/
theorem subCounter_ok (s : State) {j i : Nat} (hi : i < 4096) (hj : j < 2 ^ 63)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block [.subImm .x .x2 .x19 i]) s fun t =>
      isa.eval (.zero .x .x2) t = some (decide (j = i)) ∧ Keeps [.x2] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hi, ite_true,
    Option.some.injEq, exists_eq_left', h19]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · show some (_ == 0) = _
    congr 1
    simp only [read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq, Size.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega_using [hi]),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega_using [hj])]
    change _ = 0 ↔ _
    omega_using [hi, hj]
  · simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr

/-- The table's slots of entry `j`, apart from what a store into entry `m`,
`m ≠ j`, writes. -/
theorem tbl_apart_entry {K : WinCfg} {j m : Nat} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (hjm : j ≠ m) : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
      ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z],
        x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
  intro x hx y hy
  obtain ⟨i, hi, rfl, hi₁, hi₂⟩ := tblPt_mem K hj1 hj8 x hx
  obtain ⟨i', hi', rfl, hi'₁, hi'₂⟩ := tblPt_mem K hm1 hm8 y hy
  exact winTbl_apart K (by omega_using [hjm, hi₁, hi₂, hi'₁, hi'₂])

/-- The facts a copy from `D` into entry `m` of the table needs. -/
theorem copyD_tbl {K : WinCfg} {size : Nat} (hL : WinLay K size) (hA : WinA K) {m : Nat} (hm1 : 1 ≤ m)
    (hm8 : m ≤ 8) :
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x + 8 * K.M.n ≤ size) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x % 8 = 0) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z],
      ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x ≠ y →
        x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], x ∉ [K.D.x, K.D.y, K.D.z]) ∧
    ((K.tblPt m).x ≠ (K.tblPt m).y ∧ (K.tblPt m).x ≠ (K.tblPt m).z ∧ (K.tblPt m).y ≠ (K.tblPt m).z) := by
  obtain st := tblPt_slots K hm1 hm8
  obtain dO : ∀ y ∈ [K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain sl : ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z] ++
      [K.D.x, K.D.y, K.D.z] from hx) with h | h
    · exact (st x h).1
    · exact winOther_mem (dO x h)
  obtain td : ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], ∀ y ∈ [K.D.x, K.D.y, K.D.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K hm1 hm8 x hx
    exact (hL.tbl_apart (List.mem_append_right _ (dO y hy)) hi).symm
  obtain ne : (K.tblPt m).x ≠ (K.tblPt m).y ∧ (K.tblPt m).x ≠ (K.tblPt m).z ∧ (K.tblPt m).y ≠ (K.tblPt m).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using [])⟩
  refine ⟨fun x hx => hL.lay.le x (sl x hx), fun x hx => hA.sl x (sl x hx), fun x hx y hy hxy => ?_,
    fun x hx hy => ?_, ne⟩
  · rcases List.mem_append.mp (show y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z] ++
      [K.D.x, K.D.y, K.D.z] from hy) with h | h
    · exact hL.apart₂ (st x hx).2 (st y h).2 hxy
    · exact td x hx y h
  · have := td x hx x hy
    have := hL.n0
    omega_arith

/-- The entry's address. -/
theorem entryPtr_ok {K : WinCfg} {s : State} {base : Addr} (h0 : s.gpr .x0 = base) {i : Nat} (hi : i ≤ 6)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 i) (hx : (K.tblPt 8).x < 65536) :
    WP isa (.block (WinCfg.entryPtr K)) s fun t => t.gpr .x1 = off base (K.tblPt (8 - i)).x ∧ Keeps [.x1, .x2] s t := by
  have hp : (K.tblPt 8).x = (K.tblPt (8 - i)).x + 24 * K.M.n * i := by
    show K.tbl + 24 * K.M.n * 7 = K.tbl + 24 * K.M.n * (8 - i - 1) + 24 * K.M.n * i
    rw [Nat.add_assoc, ← Nat.mul_add, show 8 - i - 1 + i = 7 by omega_using [hi]]
  have hn : 24 * K.M.n < 65536 := by
    have : K.tbl + 24 * K.M.n * 7 < 65536 := hx
    generalize 24 * K.M.n = m at *
    omega_using [this]
  apply WP.of_runBlock
  simp only [WinCfg.entryPtr, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, RegUpd.gpr_write,
    BitVec.setWidth_eq, Size.bits, show 16 * 0 < 64 from by decide,
    ite_true, ite_false, reduceCtorEq, h0, h19, Option.some.injEq, exists_eq_left']
  have v : ∀ x, x < 65536 → BitVec.setWidth 64 (BitVec.ofNat 16 x) = BitVec.ofNat 64 x := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hx]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [Nat.mul_zero, BitVec.shiftLeft_zero, v _ hx, v _ hn, off]
    rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm i, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `D` into entry `8 - i` of the table, for `x19 = i ≤ 6`. -/
theorem storeEntry_ok {K : WinCfg} {size : Nat} (hL : WinLay K size) (hA : WinA K) {base : Addr} {i : Nat}
    {s : State} (hi : i ≤ 6) (hs : Scr s base size) (h19 : s.gpr .x19 = BitVec.ofNat 64 i) :
      WP isa (WinCfg.storeEntry K) s fun t =>
        wordsVal t.mem base (K.tblPt (8 - i)).x K.M.n = wordsVal s.mem base K.D.x K.M.n ∧
        wordsVal t.mem base (K.tblPt (8 - i)).y K.M.n = wordsVal s.mem base K.D.y K.M.n ∧
        wordsVal t.mem base (K.tblPt (8 - i)).z K.M.n = wordsVal s.mem base K.D.z K.M.n ∧
        KeepRegs [.x1, .x2, .x4] s t ∧
        Unch base [((K.tblPt (8 - i)).x, 8 * K.M.n), ((K.tblPt (8 - i)).y, 8 * K.M.n),
          ((K.tblPt (8 - i)).z, 8 * K.M.n)] s.mem t.mem := by
  obtain ⟨le, m8, ap, nd, -⟩ := copyD_tbl hL hA (m := 8 - i) (by omega_using [hi]) (by omega_using [])
  obtain ⟨le8, -⟩ := copyD_tbl hL hA (m := 8) (by decide) (Nat.le_refl _)
  have hn := hs.nowrap
  have henc := hs.enc
  have h8 := le8 (K.tblPt 8).x (by simp)
  have ey : (K.tblPt (8 - i)).y = (K.tblPt (8 - i)).x + 8 * K.M.n := rfl
  have ez : (K.tblPt (8 - i)).z = (K.tblPt (8 - i)).x + 16 * K.M.n := rfl
  have lx := le (K.tblPt (8 - i)).x (by simp)
  have ly : (K.tblPt (8 - i)).x + 8 * K.M.n + 8 * K.M.n ≤ size := le (K.tblPt (8 - i)).y (by simp)
  have lz : (K.tblPt (8 - i)).x + 16 * K.M.n + 8 * K.M.n ≤ size := le (K.tblPt (8 - i)).z (by simp)
  have apD : ∀ x ∈ [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z], ∀ y ∈ [K.D.x, K.D.y, K.D.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun x hx y hy =>
    ap x hx y (List.mem_append_right [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z] hy) fun e => nd x hx (e ▸ hy)
  have lD : ∀ y ∈ [K.D.x, K.D.y, K.D.z], y + 8 * K.M.n ≤ size ∧ y % 8 = 0 := fun y hy =>
    have h := List.mem_append_right [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z] hy
    ⟨le y h, m8 y h⟩
  generalize hX : (K.tblPt (8 - i)).x = X at *
  rw [ey, ez] at apD ⊢
  unfold WinCfg.storeEntry WinCfg.storeWords
  rw [WP.block_append_iff]
  refine WP.mono (entryPtr_ok hs.x0 hi h19 (by omega_using [h8, henc])) fun s₁ ⟨p₁, k₁⟩ => ?_
  rw [hX] at p₁
  have hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  rw [WP.block_append_iff]
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₁ p₁ (o := 0) (src := K.D.x) (n := K.M.n) rfl
    (by omega_using [lx]) (lD K.D.x (by simp)).1 (lD K.D.x (by simp)).2 (by have := apD X (by simp) K.D.x (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₂ ⟨w₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have p₂ : s₂.gpr .x1 = off base X := (k₂.gpr _ (by decide)).trans p₁
  rw [WP.block_append_iff]
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₂ p₂ (o := 8 * K.M.n) (src := K.D.y) (n := K.M.n) (by omega_using [])
    (by omega_using [ly]) (lD K.D.y (by simp)).1 (lD K.D.y (by simp)).2 (by have := apD (X + 8 * K.M.n) (by simp) K.D.y (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₃ ⟨w₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  have p₃ : s₃.gpr .x1 = off base X := (k₃.gpr _ (by decide)).trans p₂
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₃ p₃ (o := 16 * K.M.n) (src := K.D.z) (n := K.M.n) (by omega_using [])
    (by omega_using [lz]) (lD K.D.z (by simp)).1 (lD K.D.z (by simp)).2 (by have := apD (X + 16 * K.M.n) (by simp) K.D.z (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₄ ⟨w₄, k₄, O₄⟩ => ?_
  simp only [Nat.add_zero] at w₂ O₂
  have d2y : wordsVal s₂.mem base K.D.y K.M.n = wordsVal s.mem base K.D.y K.M.n := by
    rw [O₂.wordsVal (by have := apD X (by simp) K.D.y (by simp); omega_using [this]) (by have := (lD K.D.y (by simp)).1; omega_using [this, hn]), m₁]
  have d3z : wordsVal s₃.mem base K.D.z K.M.n = wordsVal s.mem base K.D.z K.M.n := by
    rw [O₃.wordsVal (by have := apD (X + 8 * K.M.n) (by simp) K.D.z (by simp); omega_using [this]) (by have := (lD K.D.z (by simp)).1; omega_using [this, hn]),
      O₂.wordsVal (by have := apD X (by simp) K.D.z (by simp); omega_using [this]) (by have := (lD K.D.z (by simp)).1; omega_using [this, hn]), m₁]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [O₄.wordsVal (by omega_using []) (by omega_using [lx, hn]), O₃.wordsVal (by omega_using []) (by omega_using [lx, hn]),
      ← m₁]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₂ j hj
  · rw [O₄.wordsVal (by omega_using []) (by omega_using [ly, hn]), ← d2y]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₃ j hj
  · rw [← d3z]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₄ j hj
  · exact ((Keeps.regs k₁).mono (by decide)).trans ((k₂.mono (by decide)).trans ((k₃.mono (by decide)).trans (k₄.mono (by decide))))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    rw [O₄ x hx.2.2, O₃ x hx.2.1, O₂ x hx.1, m₁]

/-- An entry of the table: `D = E + P` (`[m + 1]P`), `E = D`, and `D` into
entry `m + 1`. -/
theorem buildStep_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s₀ : State} (hF : WinFixed K C base s₀ P k) {m : Nat} (h1 : 1 ≤ m)
    (h7 : m ≤ 7) {s : State} (hI : BuildInvE K C base size P s₀ m s) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s₀.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa)
    {ca : Option (Prog isa)}
    (hca : ∀ a, ca = some a → ∀ t, AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) :
    WP isa (WinCfg.buildStep K pa ca) s fun s' =>
      BuildInvE K C base size P s₀ (m + 1) s' ∧ s'.gpr .x19 = BitVec.ofNat 64 (8 - (m + 1)) := by
  have hn := hI.inv.scr.nowrap
  rw [WinCfg.buildStep]
  refine WP.seq (WP.mono (decCounter_ok s (j := 8 - m) (by omega_using [h7]) (by omega_using []) hI.x19) fun s₁ ⟨x₁, k₁⟩ => ?_)
  obtain hs₁ := hI.inv.scr.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain tb : tmv C K.M.n base s₁ K.S.b3 = Fin.ofNat C.p C.b := by
    show toM _ _ _ = _; rw [m₁, hL.ro_val hI.inv.unch hn (by simp [winRo])]; exact hF.b
  obtain ro_lt : ∀ x ∈ winRo K, wordsVal s₁.mem base x K.M.n < C.p := fun x hx => by
    rw [m₁, hL.ro_val hI.inv.unch hn hx]; exact hF.ro_lt x hx
  obtain tP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], tmv C K.M.n base s₁ x = tmv C K.M.n base s₀ x := by
    intro x hx; show toM _ _ _ = toM _ _ _; rw [m₁, hL.ro_val hI.inv.unch hn (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [winRo])]
  obtain hLo : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.E K.P, x ∈ winRo K ++ winOther K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winRo, winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain hO : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.E K.P, x ∈ winSlots K := fun x hx =>
    List.mem_append_left _ (hLo x hx)
  obtain hlt : ∀ x ∈ rcbR K.S K.E K.P, wordsVal s₁.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
    · rw [m₁]; exact hI.lt _ (by simp)
    · rw [m₁]; exact hI.lt _ (by simp)
    · rw [m₁]; exact hI.lt _ (by simp)
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
  obtain hI₁ : Inv K.M base size C.p (· ∈ winSlots K) (rcbR K.S K.E K.P) (tmv C K.M.n base s₁) s₁ :=
    ⟨hs₁, by rw [m₁]; exact hI.inv.mod, fun x hx => hO x (List.mem_append_right _ hx), hlt,
      fun _ _ => rfl⟩
  obtain W : WP isa (WinCfg.addEP K pa ca) s₁ fun s₂ =>
      ProgKeep K.M base ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D) s₁ s₂ ∧
      (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p) ∧
      (tmv C K.M.n base s₂ K.D.x, tmv C K.M.n base s₂ K.D.y, tmv C K.M.n base s₂ K.D.z) =
        VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s₁ K.S.b3)
          (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
          (tmv C K.M.n base s₁ K.P.x) (tmv C K.M.n base s₁ K.P.y) (tmv C K.M.n base s₁ K.P.z) := by
    obtain hD : ∀ (V : List Nat), ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ V :=
      fun _ x hx => List.mem_append_left _ hx
    obtain hr₁ : AddReady base K.M s₁.mem K.S pa := by
      rw [m₁]; exact hr.unch hpa (by simp [winSlots, winRo]) (by omega_using [hn]) hI.inv.unch hfar
    obtain W' : ∀ a : Prog isa, (∀ t : State, Unch base (winW K) s₁.mem t.mem →
        AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) →
        WP isa (.seq (.block (copyPt K.M.n K.R K.P)) a) s₁ fun s₂ =>
          ProgKeep K.M base ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D) s₁ s₂ ∧
          (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p) ∧
          (tmv C K.M.n base s₂ K.D.x, tmv C K.M.n base s₂ K.D.y, tmv C K.M.n base s₂ K.D.z) =
            VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s₁ K.S.b3)
              (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
              (tmv C K.M.n base s₁ K.P.x) (tmv C K.M.n base s₁ K.P.y) (tmv C K.M.n base s₁ K.P.z) := by
      intro a ha
      obtain ⟨rxy, rxz, ryz, hR, -⟩ := hL.other_ne
      obtain hRo : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      obtain hrV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∉ rcbR K.S K.E K.P := by
        intro x hx hxr
        simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hxr
        rcases hxr with rfl | rfl | h | h | h | rfl | rfl | rfl
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hR _ hx (by rw [h]; simp)
        · exact hR _ hx (by rw [h]; simp)
        · exact hR _ hx (by rw [h]; simp)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
      refine WP.mono (copyAddWith_ok hL.lay hA.al hI₁
        (fun x hx => List.mem_append_left _ (List.mem_append_right _ (hRo x hx)))
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp [rcbR])
        hrV ⟨rxy, rxz, ryz⟩ (fun x hx => by
          simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rcbR]) fun t U => ha t (U.mono fun w hw =>
          loopW_sub K w (List.mem_append_left _ (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> exact List.mem_map_of_mem (hRo _ (by simp))))))
        fun s₂ ⟨k₂, I₂, v₂⟩ => ⟨k₂, fun x hx => I₂.lt x (hD _ x hx), ?_⟩
      obtain er := rext_r (tmv C K.M.n base s₁) K.P ⟨rxy, rxz, ryz⟩
      obtain eo : ∀ x ∈ rcbR K.S K.E K.P, rext (tmv C K.M.n base s₁) K.R K.P x = tmv C K.M.n base s₁ x :=
        fun x hx => rext_of fun h => hrV x h hx
      rw [eo K.S.b3 (by simp [rcbR]), eo K.E.x (by simp [rcbR]), eo K.E.y (by simp [rcbR]),
        eo K.E.z (by simp [rcbR]), er.1, er.2.1, er.2.2, rcbAdd3_comm] at v₂
      rw [← v₂]
      show (toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp))]
    match ca, hca with
    | some a, hca => exact W' a fun t _ => hca a rfl t
    | none, _ =>
      match pa, hpa, hr₁, hfar with
      | none, _, _, _ =>
        refine WP.mono (rcb3_ok (share := false) hL.lay hA.al hp hL.rcbApart_EP hO (hA.low hLo) hI₁ (fun x hx => hx))
          fun s₂ ⟨k₂, I₂, v₂⟩ => ⟨k₂.mono fun w hw => List.mem_append_right _ hw,
            fun x hx => I₂.lt x (hD _ x hx), ?_⟩
        rw [← v₂]
        show (toM _ _ _, toM _ _ _, toM _ _ _) = _
        rw [I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp))]
      | some f, hc, hr₁, hfar => exact W' _ fun t U => addP_at hL hA hp hc (hr₁.unch hc (by simp [winSlots, winRo]) (by omega_using [hn]) U hfar)
  refine WP.seq (WP.mono W fun s₂ ⟨k₂, dlt, hS₀⟩ => ?_)
  -- `D` is `[m + 1]P`.
  obtain dRep : Rep C (tmv C K.M.n base s₂ K.D.x) (tmv C K.M.n base s₂ K.D.y) (tmv C K.M.n base s₂ K.D.z)
      (mul (m + 1) P) := by
    have hS := hS₀
    rw [tb, tP K.P.x (by simp), tP K.P.y (by simp), tP K.P.z (by simp)] at hS
    obtain hE : Rep C (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
        (mul m P) := by
      show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m₁]; exact hI.rep
    obtain hPr : Rep C (tmv C K.M.n base s₀ K.P.x) (tmv C K.M.n base s₀ K.P.y)
        (tmv C K.M.n base s₀ K.P.z) (mul 1 P) := by rw [mul_one_pt]; exact hF.pt
    obtain hR := hC.add3 hM3 (hC.onCurve_mul hP m) (hC.onCurve_mul hP 1) hE hPr hS.symm
    rw [hC.add_mul_mul hP] at hR
    exact hR
  obtain hs₂ := k₂.scr hs₁
  have U₂ := k₂.unch
  -- `E = D`.
  obtain eO : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨-, -, -, -, exy, exz, eyz, hED, -, -⟩ := hL.other_ne
  obtain hEd : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∉ [K.D.x, K.D.y, K.D.z] := by
    intro x hx hd
    refine hED x hx (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [rcbW]
  refine WP.seq (WP.mono (copyPt_ok hs₂ (o := K.E) (a := K.D) (n := K.M.n)
    (fun x hx => hL.lay.le x (winOther_mem (eO x hx))) (fun x hx => hA.sl x (winOther_mem (eO x hx)))
    (fun x hx y hy hxy => hL.apart₂ (winOther_ws K x (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx)))
      (winOther_ws K y (eO y hy)) hxy) hEd ⟨exy, exz, eyz⟩) fun s₃ ⟨e1, e2, e3, k₃, U₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain x₃ : s₃.gpr .x19 = BitVec.ofNat 64 (7 - m) := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (x19_not_clob _), x₁]; congr 1; omega_using []
  -- `D` into entry `m + 1`.
  refine WP.mono (storeEntry_ok hL hA (i := 7 - m) (by omega_using [h1]) hs₃ x₃)
    fun s₄ ⟨f1, f2, f3, k₄, U₄⟩ => ?_
  rw [show 8 - (7 - m) = m + 1 by omega_using [h7]] at f1 f2 f3 U₄
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  obtain sT := tblPt_slots K (m := m + 1) (by omega_using []) (by omega_using [h7])
  -- `D` is kept by the copy into `E`, and `E` by the store.
  obtain dE : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    refine U₃.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxE : ∀ y ∈ [K.E.x, K.E.y, K.E.z], x ≠ y := fun y hy hxy => hEd y hy (hxy ▸ hx)
    rcases hw with rfl | rfl | rfl <;> dsimp only <;>
      exact hL.apart₂ (winOther_ws K x (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx)))
        (winOther_ws K _ (eO _ (by simp))) (hxE _ (by simp))
  obtain tE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := by
    intro x hx
    refine U₄.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxo : x ∈ winRo K ++ winOther K := List.mem_append_right _ (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))
    rcases hw with rfl | rfl | rfl <;> dsimp only
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).x ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).y ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).z ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
  obtain vEx : wordsVal s₄.mem base K.E.x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [tE _ (by simp), e1]
  obtain vEy : wordsVal s₄.mem base K.E.y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [tE _ (by simp), e2]
  obtain vEz : wordsVal s₄.mem base K.E.z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [tE _ (by simp), e3]
  obtain vTx : wordsVal s₄.mem base (K.tblPt (m + 1)).x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [f1, dE _ (by simp)]
  obtain vTy : wordsVal s₄.mem base (K.tblPt (m + 1)).y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [f2, dE _ (by simp)]
  obtain vTz : wordsVal s₄.mem base (K.tblPt (m + 1)).z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [f3, dE _ (by simp)]
  -- What the step writes: the addition's slots and temporary area, `E` and the entry.
  obtain UU := U₂.trans (U₃.trans U₄)
  obtain L2 : ∀ w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w = (K.M.tmp, 8 * K.M.n) ∨ ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      refine Or.inr ⟨y, ?_, rfl⟩
      rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      · exact List.mem_append_right _ hy
    · exact Or.inl (List.mem_singleton.mp h)
  obtain L3 : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
  obtain L4 : ∀ w ∈ [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
      ((K.tblPt (m + 1)).z, 8 * K.M.n)], ∃ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y,
        (K.tblPt (m + 1)).z], w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
  obtain split : ∀ {Q : Nat × Nat → Prop}, (w : Nat × Nat) →
      w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)] ++
        ([(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] ++
          [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
            ((K.tblPt (m + 1)).z, 8 * K.M.n)]) →
      Q (K.M.tmp, 8 * K.M.n) → (∀ y ∈ winOther K, Q (y, 8 * K.M.n)) →
      (∀ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y, (K.tblPt (m + 1)).z], Q (y, 8 * K.M.n)) → Q w := by
    intro Q w hw qt qo qT
    rcases List.mem_append.mp hw with h | h
    · rcases L2 w h with rfl | ⟨y, hy, rfl⟩
      · exact qt
      · exact qo y hy
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := L3 w h; exact qo y hy
      · obtain ⟨y, hy, rfl⟩ := L4 w h; exact qT y hy
  obtain U : Unch base (winW K) s.mem s₄.mem := by
    rw [← m₁]
    refine UU.mono fun w hw => split w hw (by simp [winW])
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, winOther_ws K y hy, rfl⟩)
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, (sT y hy).2, rfl⟩)
  obtain keep : KeepRegs (.x19 :: clob K.M.n) s s₄ := by
    obtain c1 : ∀ r ∈ [Reg.x1], r ∈ Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
    obtain c2 : ∀ r ∈ [Reg.x1, Reg.x2, Reg.x4], r ∈ Reg.x19 :: clob K.M.n := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [clob]
    exact (((Keeps.regs k₁).mono fun r hr => by simp at hr; simp [hr]).trans
      ((⟨fun r hr => k₂.gpr r fun h => hr (List.mem_cons_of_mem _ h), k₂.rd, k₂.wr, k₂.sp⟩ :
        KeepRegs (.x19 :: clob K.M.n) s₁ s₂).trans ((k₃.mono c1).trans (k₄.mono c2))))
  refine ⟨⟨⟨hs₃.of_keepRegs k₄ (by decide), hI.inv.keep.trans keep,
    (hI.inv.unch.trans U).mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h,
    hI.inv.mod.unch U (winW_mo hL hI.inv.mod) hn, fun j hj1 hjm => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · -- An entry built before keeps its numbers.
      obtain Tj := hI.inv.tbl j hj1 (by omega_using [hj])
      obtain sj := tblPt_slots K (m := j) hj1 (by omega_using [h7, hj])
      obtain e : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          wordsVal s₄.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
        intro x hx
        rw [← m₁]
        obtain ⟨i, hi, hxi, -, -⟩ := tblPt_mem K hj1 (by omega_using [h7, hj]) x hx
        refine UU.wordsVal (fun w hw => split (Q := fun w =>
            x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) w hw
          (by rw [hxi]; exact hL.lay.tmp _ (by
            simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K hi)))
          (fun y hy => by rw [hxi]; exact (hL.tbl_apart (List.mem_append_right _ hy) hi).symm)
          (fun y hy => tbl_apart_entry (K := K) hj1 (by omega_using [h7, hj]) (by omega_using []) (by omega_using [h7]) (by omega_using [hj]) x hx
            y hy)) (b64 _ (sj _ hx).1)
      refine ⟨fun x hx => by rw [e x hx]; exact Tj.1 x hx, ?_⟩
      obtain ex : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          tmv C K.M.n base s₄ x = tmv C K.M.n base s x := fun x hx => by
        show toM _ _ _ = toM _ _ _; rw [e x hx]
      rw [ex _ (by simp), ex _ (by simp), ex _ (by simp)]
      exact Tj.2
    · obtain rfl : j = m + 1 := by omega_using [hjm, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [vTx]; exact dlt _ (by simp)
        · rw [vTy]; exact dlt _ (by simp)
        · rw [vTz]; exact dlt _ (by simp)
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [vTx, vTy, vTz]; exact dRep
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vEx]; exact dlt _ (by simp)
    · rw [vEy]; exact dlt _ (by simp)
    · rw [vEz]; exact dlt _ (by simp)
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [vEx, vEy, vEz]; exact dRep
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []

/-- The table `[1 … 8]P`. -/
theorem build_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : WinFixed K C base s P k) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa)
    {ca : Option (Prog isa)}
    (hca : ∀ a, ca = some a → ∀ t, AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) :
    WP isa (WinCfg.build K pa ca) s (BuildInv K C base size P s 8) := by
  have hn := hs.nowrap
  obtain s1 := tblPt_slots K (m := 1) (Nat.le_refl _) (by omega_using [])
  obtain pRo : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  obtain eO : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  -- `[1]P = P`.
  obtain tP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z], ∀ y ∈ [K.P.x, K.P.y, K.P.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    exact (hL.tbl_apart (List.mem_append_left _ (pRo y hy)) hi).symm
  obtain ne1 : (K.tblPt 1).x ≠ (K.tblPt 1).y ∧ (K.tblPt 1).x ≠ (K.tblPt 1).z ∧
      (K.tblPt 1).y ≠ (K.tblPt 1).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using [])⟩
  obtain slP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
      [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact (s1 x h).1
    · exact winRo_slots K x (pRo x h)
  rw [WinCfg.build]
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyPt_ok hs (o := K.tblPt 1) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slP x hx)) (fun x hx => hA.sl x (slP x hx))
    (fun x hx y hy hxy => by
      rcases List.mem_append.mp (show y ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
        [K.P.x, K.P.y, K.P.z] from hy) with h | h
      · exact hL.apart₂ (s1 x hx).2 (s1 y h).2 hxy
      · exact tP x hx y h)
    (fun x hx h => by have := tP x hx x h; have := hL.n0; omega_arith) ne1) fun s₁ ⟨a1, a2, a3, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- `E = P`.
  obtain ⟨-, -, -, -, exy, exz, eyz, -⟩ := hL.other_ne
  obtain eP : ∀ x ∈ [K.E.x, K.E.y, K.E.z], ∀ y ∈ [K.P.x, K.P.y, K.P.z], x ≠ y := fun x hx y hy h =>
    hL.ro y (pRo y hy) (h ▸ eO x hx)
  obtain slE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.E.x, K.E.y, K.E.z] ++ [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact winOther_mem (eO x h)
    · exact winRo_slots K x (pRo x h)
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₁ (o := K.E) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slE x hx)) (fun x hx => hA.sl x (slE x hx))
    (fun x hx y hy hxy => hL.lay.apart x y (slE x (List.mem_append_left [K.P.x, K.P.y, K.P.z] hx)) (slE y hy) hxy)
    (fun x hx h => eP x hx x h rfl) ⟨exy, exz, eyz⟩) fun s₂ ⟨c1, c2, c3, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (setCounter_ok s₂ (j := 7) (by decide)) fun s₃ ⟨x₃, k₃⟩ => ?_
  -- The invariant for `[1]P`.
  obtain U : Unch base (winW K) s.mem s₃.mem := by
    rw [k₃.mem]
    refine (U₁.trans U₂).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
  have m₃ : s₃.mem = s₂.mem := k₃.mem
  -- `[1]P` is kept by the copy into `E`.
  obtain kT : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z],
      wordsVal s₃.mem base x K.M.n = wordsVal s₁.mem base x K.M.n := by
    intro x hx
    rw [m₃]
    refine U₂.wordsVal (fun w hw => ?_) (b64 x (s1 x hx).1)
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hL.tbl_apart (x := K.E.x) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.y) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.z) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
  obtain kP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine U₁.wordsVal (fun w hw => ?_) (b64 x (winRo_slots K x (pRo x hx)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact (tP _ (by simp) x hx).symm
  obtain c1' : ∀ r ∈ [Reg.x1], r ∈ Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
  obtain I₁ : BuildInvE K C base size P s 1 s₃ := by
    refine ⟨⟨hs₂.of_keeps k₃ (by decide), ((k₁.mono c1').trans (k₂.mono c1')).trans
      ((Keeps.regs k₃).mono fun r hr => by simp at hr; simp [hr]), U, hM.unch U (winW_mo hL hM) hn,
      fun j hj1 hj => ?_⟩, fun x hx => ?_, ?_, by rw [x₃]⟩
    · obtain rfl : j = 1 := by omega_using [hj1, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [kT _ (by simp), a1]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a2]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a3]; exact hF.ro_lt _ (by simp [winRo])
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [kT _ (by simp), kT _ (by simp), kT _ (by simp), a1, a2, a3, mul_one_pt]
        exact hF.pt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [m₃]
      rcases hx with rfl | rfl | rfl
      · rw [c1, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c2, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c3, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [m₃, c1, c2, c3, kP _ (by simp), kP _ (by simp), kP _ (by simp), mul_one_pt]
      exact hF.pt
  exact countLoop_ok (Inv := fun j t => BuildInvE K C base size P s (8 - j) t) (n := 7) (by decide)
    (fun j t h1 h2 hi => WP.mono (buildStep_ok hL hA hp hC hM3 hP hF (m := 8 - j) (by omega_using [h2]) (by omega_using [h1]) hi hpa hr hfar hca)
      fun u ⟨I, x⟩ => ⟨by rw [show 8 - (j - 1) = 8 - j + 1 by omega_using [h1, h2]]; exact I,
        by rw [x]; congr 1; omega_using [h2]⟩)
    (fun t hi => hi.inv) (by decide) I₁

end VG.Proof.Weierstrass.AArch64
