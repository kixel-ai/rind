module

public import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# The window method on AArch64: `R = 16 R`

Four doublings in Jacobian coordinates, a loop of two (`dbl2_ok`, `jac_ok`), and `Y = 1` where the result is `O`
(`ySel_ok`): `quad_ok`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-! ## Four doublings in Jacobian coordinates -/

/-- A field program on numbered slots, writing slots of `winOther`: the loop's frame. -/
theorem winNP_ok {pa : Option AddFn} {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {N : List FOp} (hN : NumOk N) {p q o : Pt}
    (hAp : RcbApart K.S p q o) (hSl : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winSlots K)
    (hW : ∀ x ∈ rcbW K.S o, x ∈ winOther K) (hLo : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winRo K ++ winOther K)
    {V : List Nat} {E : Nat → Fe C} {s : State}
    (hI : Inv K.M base size C.p (· ∈ winSlots K) V E s) (hV : ∀ x ∈ rcbR K.S p q, x ∈ V) :
    WP isa (WinCfg.winProg pa K.M (ofN N K.S p q o)) s fun s' => KeepRegs (clob K.M.n) s s' ∧
      Unch base (loopW K) s.mem s'.mem ∧ ∃ E' : Nat → Fe C,
      Inv K.M base size C.p (· ∈ winSlots K) ([o.x, o.y, o.z] ++ V) E' s' ∧
      (∀ x, x ∉ rcbW K.S o → E' x = E x) ∧
      (E' o.x, E' o.y, E' o.z) = (runOps N (fun y => E (rcbσ K.S p q o y)) 6,
        runOps N (fun y => E (rcbσ K.S p q o y)) 7, runOps N (fun y => E (rcbσ K.S p q o y)) 8) := by
  refine (WP.mono (ofN_progs_ok (fun ops {_ _ _} hI hS hLo hR => fprogL_ok (by decide) hL.lay hA.al hp ops hI hS hLo hR) hN hAp hSl (hA.low hLo) hI hV)
    fun s' ⟨k, I, v⟩ => ⟨⟨k.gpr, k.rd, k.wr, k.sp⟩, k.unch.mono fun w hw => ?_, _, I,
      fun x hx => runOps_of_not_out _ _ fun op hop h => hx (h ▸ ofN_out hN op hop), v⟩)
  simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
  rcases hw with ⟨y, hy, rfl⟩ | rfl
  · exact Or.inl ⟨y, hW y hy, rfl⟩
  · exact Or.inr rfl

/-- `winNP_ok` inline, or with the products' own calls. -/
theorem winN_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {N : List FOp} (hN : NumOk N) {p q o : Pt}
    (hAp : RcbApart K.S p q o) (hSl : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winSlots K)
    (hW : ∀ x ∈ rcbW K.S o, x ∈ winOther K) (hLo : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winRo K ++ winOther K)
    {V : List Nat} {E : Nat → Fe C} {s : State}
    (hI : Inv K.M base size C.p (· ∈ winSlots K) V E s) (hV : ∀ x ∈ rcbR K.S p q, x ∈ V) :
    WP isa (fprogB K.M (ofN N K.S p q o)) s fun s' => KeepRegs (clob K.M.n) s s' ∧
      Unch base (loopW K) s.mem s'.mem ∧ ∃ E' : Nat → Fe C,
      Inv K.M base size C.p (· ∈ winSlots K) ([o.x, o.y, o.z] ++ V) E' s' ∧
      (∀ x, x ∉ rcbW K.S o → E' x = E x) ∧
      (E' o.x, E' o.y, E' o.z) = (runOps N (fun y => E (rcbσ K.S p q o y)) 6,
        runOps N (fun y => E (rcbσ K.S p q o y)) 7, runOps N (fun y => E (rcbσ K.S p q o y)) 8) :=
  winNP_ok (pa := none) hL hA hp hN hAp hSl hW hLo hI hV

/-- The slots of a numbered program from `p` and `q` into `o`, a point written. -/
theorem winJ_sl {K : WinCfg} {o p q : Pt} (ho : ∀ x ∈ [o.x, o.y, o.z], x ∈ winOther K)
    (hp : ∀ x ∈ [p.x, p.y, p.z], x ∈ winRo K ++ winOther K)
    (hq : ∀ x ∈ [q.x, q.y, q.z], x ∈ winRo K ++ winOther K) :
    (∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winSlots K) ∧ (∀ x ∈ rcbW K.S o, x ∈ winOther K) ∧
      ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winRo K ++ winOther K := by
  obtain hW : ∀ x ∈ rcbW K.S o, x ∈ winOther K := by
    intro x hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h <;> subst h
    · win_in
    · win_in
    · win_in
    · win_in
    · win_in
    · win_in
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact ho _ (by simp)
  obtain hL : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winRo K ++ winOther K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ (hW x hx)
    · simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h | h | h <;> subst h
      · win_in
      · win_in
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hq _ (by simp)
      · exact hq _ (by simp)
      · exact hq _ (by simp)
  refine ⟨fun x hx => ?_, hW, hL⟩
  have := hL x hx
  simp only [winSlots, List.mem_append] at this ⊢
  exact Or.inl this

/-- What a program reads is in `V`. -/
local macro "rcb_sub" : tactic => `(tactic| plain_simp_names (
                   intro x hx
                   simp only [rcbR, WinCfg.zeroPt, List.cons_append, List.nil_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hx ⊢
                   rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))

/-- The count of the doublings: `x19 = j + 2 ^ 33`. -/
theorem dblSet_ok (s : State) {j : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block [.movz .x .x2 2 2, .add .x .x19 .x19 .x2]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * 2) ∧ Keeps [.x2, .x19] s t := by
  obtain c2 : (2 : BitVec 16).setWidth 64 <<< (16 * 2) = BitVec.ofNat 64 (2 ^ 32 * 2) := by
    apply BitVec.eq_of_toNat_eq; simp
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, show 16 * 2 < 64 by decide, ite_true,
    c2, Option.some.injEq, exists_eq_left', read_x]
  simp (disch := decide) only [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, BitVec.setWidth_eq, hx]
  refine ⟨BitVec.ofNat_add_ofNat .., fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- One less doubling to count: `x19 = j + 2 ^ 32 c` and `x2 = c`. -/
theorem dblCnt_ok (s : State) {j c : Nat} (hj : j < 2 ^ 32) (hc : c < 2)
    (hx : s.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * (c + 1))) :
    WP isa (.block [.movz .x .x2 1 2, .sub .x .x19 .x19 .x2, .lsr .x .x2 .x19 32]) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * c) ∧ t.gpr .x2 = BitVec.ofNat 64 c ∧
      Keeps [.x2, .x19] s t := by
  obtain c1 : (1 : BitVec 16).setWidth 64 <<< (16 * 2) = BitVec.ofNat 64 (2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq; simp
  obtain e : BitVec.ofNat 64 (j + 2 ^ 32 * (c + 1)) - BitVec.ofNat 64 (2 ^ 32) =
      BitVec.ofNat 64 (j + 2 ^ 32 * c) := by
    rw [Nat.mul_succ, ← Nat.add_assoc, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]
  obtain hlt : j + 2 ^ 32 * c < 2 ^ 64 := by omega_using [hj, hc]
  obtain l : BitVec.ofNat 64 (j + 2 ^ 32 * c) >>> 32 = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega_using [hc]), Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hj, Nat.zero_add]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, show 16 * 2 < 64 by decide,
    ite_true, c1, Option.some.injEq, exists_eq_left', read_x]
  simp (disch := decide) only [RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, BitVec.setWidth_eq, hx, e, l]
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- The slots the doublings keep in the environment: `E` and the constants. -/
def dblV (K : WinCfg) : List Nat := [K.E.x, K.E.y, K.E.z, K.S.a, K.S.b3, K.zero]

/-- Two doublings, `E` to `D` and back, and one less to count. -/
theorem dbl2_ok {pa : Option AddFn} {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s₀ s : State} (hF : WinFixed K C base s₀ P k)
    (hS : WinSt K C base size P s₀ s) {j c e : Nat} (hj : j < 2 ^ 32) (hc : 1 ≤ c) (hc2 : c ≤ 2)
    (hx : s.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * c)) {E : Nat → Fe C}
    (hI : Inv K.M base size C.p (· ∈ winSlots K) (dblV K) E s)
    (hJ : InvJ C (E K.E.x) (E K.E.y) (E K.E.z) (mul e P)) :
    WP isa (WinCfg.dbl2 K pa) s fun s' =>
      WinSt K C base size P s₀ s' ∧ s'.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * (c - 1)) ∧
      s'.gpr .x2 = BitVec.ofNat 64 (c - 1) ∧ ∃ E' : Nat → Fe C,
      Inv K.M base size C.p (· ∈ winSlots K) (dblV K) E' s' ∧
      InvJ C (E' K.E.x) (E' K.E.y) (E' K.E.z) (mul (4 * e) P) := by
  obtain ⟨-, -, ro_lt, hz⟩ := hS.ro_tmv hL hF
  obtain ⟨a1, a2, a3, a4⟩ := hL.rcbApart_jac
  obtain oR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain oE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain oD : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain sZ : ∀ x ∈ [(WinCfg.zeroPt K).x, (WinCfg.zeroPt K).y, (WinCfg.zeroPt K).z], x ∈ winRo K ++ winOther K := by
    intro x hx
    simp only [WinCfg.zeroPt, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst hx; win_in
  obtain sl := fun (P : Pt) (h : ∀ x ∈ [P.x, P.y, P.z], x ∈ winOther K) x (hx : x ∈ [P.x, P.y, P.z]) =>
    List.mem_append_right (winRo K) (h x hx)
  obtain w2 := winJ_sl oD (sl _ oE) (sl _ oE)
  obtain w3 := winJ_sl oE (sl _ oD) (sl _ oD)
  obtain hQ := fun (a : Nat) => hC.onCurve_mul hP a
  simp only [WinCfg.dbl2, WinCfg.double, dblJChoice_eq]
  refine WP.seq (WP.mono (winNP_ok hL hA hp (dblJChoiceN_ok (K.M.n == 4)) a2 w2.1 w2.2.1 w2.2.2 hI
    (by intro x hx; simp only [rcbR, dblV, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))
    fun s₂ ⟨k₂, U₂, E₂, I₂, _, v₂⟩ => ?_)
  obtain S₂ := hS.next hL I₂.scr (k₂.mono clob_combClob) U₂
  obtain J₂ := InvJ.dbl' hC hM3 (hQ e) hJ (v₂.trans (dblJChoiceN_run (K.M.n == 4) _))
  rw [hC.double hP] at J₂
  refine WP.seq (WP.mono (winNP_ok hL hA hp (dblJChoiceN_ok (K.M.n == 4)) a3 w3.1 w3.2.1 w3.2.2 I₂
    (by intro x hx; simp only [rcbR, dblV, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))
    fun s₃ ⟨k₃, U₃, E₃, I₃, _, v₃⟩ => ?_)
  obtain S₃ := S₂.next hL I₃.scr (k₃.mono clob_combClob) U₃
  obtain J₃ := InvJ.dbl' hC hM3 (hQ _) J₂ (v₃.trans (dblJChoiceN_run (K.M.n == 4) _))
  rw [hC.double hP, show 2 * (2 * e) = 4 * e by omega_using []] at J₃
  obtain x₃ : s₃.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * ((c - 1) + 1)) := by
    rw [k₃.gpr _ (x19_not_clob _), k₂.gpr _ (x19_not_clob _), hx, Nat.sub_add_cancel hc]
  refine WP.mono (dblCnt_ok s₃ hj (by omega_using [hc2, hc]) x₃) fun s₄ ⟨x₄, y₄, k₄⟩ => ?_
  obtain hs₄ := S₃.scr.of_keeps k₄ (by decide)
  obtain cc : ∀ r ∈ [Reg.x2, .x19], r ∈ combClob K.M.n := by
    intro r hr
    simp only [combClob, clob, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp
  refine ⟨S₃.next hL hs₄ ((Keeps.regs k₄).mono cc) (by rw [k₄.mem]; exact Unch.refl _ _ _), x₄, y₄,
    E₃, (I₃.of_mem hs₄ k₄.mem).sub ?_, J₃⟩
  intro x hx
  simp only [dblV, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- `R = 16 R` in Jacobian coordinates, but `Y`: the triple `(X : Y : Z)` stands for
`[16 e]P` (or `Z = 0`), `R` is `(XZ : Y : Z³)` and `E.z` is `Z`. -/
theorem jac_ok {pa : Option AddFn} {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s₀ s : State} (hF : WinFixed K C base s₀ P k)
    (hS : WinSt K C base size P s₀ s) {e j : Nat} (hj : j < 2 ^ 32)
    (hx : s.gpr .x19 = BitVec.ofNat 64 j)
    (hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
      (mul e P)) :
    WP isa (WinCfg.jac K pa) s fun s' =>
      WinSt K C base size P s₀ s' ∧ s'.gpr .x19 = s.gpr .x19 ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z, K.E.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      ∃ X Y Z : Fe C, InvJ C X Y Z (mul (16 * e) P) ∧ tmv C K.M.n base s' K.R.x = X * Z ∧
        tmv C K.M.n base s' K.R.y = Y ∧ tmv C K.M.n base s' K.R.z = Z * Z * Z ∧
        tmv C K.M.n base s' K.E.z = Z := by
  obtain ⟨-, -, ro_lt, hz⟩ := hS.ro_tmv hL hF
  obtain ⟨a1, a2, a3, a4⟩ := hL.rcbApart_jac
  obtain oR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain oE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain oD : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in
  obtain sZ : ∀ x ∈ [(WinCfg.zeroPt K).x, (WinCfg.zeroPt K).y, (WinCfg.zeroPt K).z], x ∈ winRo K ++ winOther K := by
    intro x hx
    simp only [WinCfg.zeroPt, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst hx; win_in
  obtain sl := fun (P : Pt) (h : ∀ x ∈ [P.x, P.y, P.z], x ∈ winOther K) x (hx : x ∈ [P.x, P.y, P.z]) =>
    List.mem_append_right (winRo K) (h x hx)
  obtain w1 := winJ_sl oE (sl _ oR) sZ
  obtain w4 := winJ_sl oR (sl _ oE) sZ
  obtain V0 : ∀ x ∈ [K.S.a, K.S.b3, K.zero, K.R.x, K.R.y, K.R.z],
      x ∈ winSlots K ∧ wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | h | h | h
    · exact ⟨by win_in, ro_lt _ (by simp [winRo])⟩
    · exact ⟨by win_in, ro_lt _ (by simp [winRo])⟩
    · exact ⟨by win_in, ro_lt _ (by simp [winRo])⟩
    all_goals exact ⟨winOther_mem (oR _ (by simp [h])), hlt _ (by simp [h])⟩
  obtain I₀ : Inv K.M base size C.p (· ∈ winSlots K) [K.S.a, K.S.b3, K.zero, K.R.x, K.R.y, K.R.z]
      (tmv C K.M.n base s) s :=
    ⟨hS.scr, hS.mod, fun x hx => (V0 x hx).1, fun x hx => (V0 x hx).2, fun _ _ => rfl⟩
  obtain cc : ∀ r ∈ [Reg.x2, .x19], r ∈ combClob K.M.n := by
    intro r hr
    simp only [combClob, clob, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp
  rw [WinCfg.jac]
  simp only [toJ_eq, fromJ_eq]
  -- Into Jacobian coordinates, in `E`.
  refine WP.seq (WP.mono (winNP_ok hL hA hp toJN_ok a1 w1.1 w1.2.1 w1.2.2 I₀ (by rcb_sub))
    fun s₁ ⟨k₁, U₁, E₁, I₁, _, v₁⟩ => ?_)
  obtain S₁ := hS.next hL I₁.scr (k₁.mono clob_combClob) U₁
  obtain J₁ : InvJ C (E₁ K.E.x) (E₁ K.E.y) (E₁ K.E.z) (mul e P) :=
    InvJ.of_toJ (z := tmv C K.M.n base s K.zero) hC hR (show toM _ _ _ = 0 by rw [hz]; exact toM_zero _ _)
      (v₁.trans (toJN_run _))
  -- The count.
  refine WP.seq (WP.mono (dblSet_ok s₁ ((k₁.gpr _ (x19_not_clob _)).trans hx))
    fun s₂ ⟨x₂, k₂⟩ => ?_)
  obtain hs₂ := S₁.scr.of_keeps k₂ (by decide)
  obtain S₂ := S₁.next hL hs₂ ((Keeps.regs k₂).mono cc) (by rw [k₂.mem]; exact Unch.refl _ _ _)
  -- Twice two doublings.
  obtain hloop : WP isa (.loop (WinCfg.dbl2 K pa) (.nonzero .x .x2)) s₂ fun t =>
      WinSt K C base size P s₀ t ∧ t.gpr .x19 = BitVec.ofNat 64 j ∧ ∃ E' : Nat → Fe C,
        Inv K.M base size C.p (· ∈ winSlots K) (dblV K) E' t ∧
        InvJ C (E' K.E.x) (E' K.E.y) (E' K.E.z) (mul (16 * e) P) := by
    refine WP.loop (M := isa) (fun c t => 1 ≤ c ∧ c ≤ 2 ∧ WinSt K C base size P s₀ t ∧
        t.gpr .x19 = BitVec.ofNat 64 (j + 2 ^ 32 * c) ∧ ∃ E' : Nat → Fe C,
        Inv K.M base size C.p (· ∈ winSlots K) (dblV K) E' t ∧
        InvJ C (E' K.E.x) (E' K.E.y) (E' K.E.z) (mul (4 ^ (2 - c) * e) P))
      (fun c t ⟨hc, hc2, St, xt, Et, It, Jt⟩ => ?_) 2 s₂
      ⟨by decide, Nat.le_refl _, S₂, x₂, E₁, (I₁.of_mem hs₂ k₂.mem).sub (by
        intro x hx; simp only [dblV, List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx with h | h | h | h | h | h <;> simp only [h, true_or, or_true]),
        by simpa using J₁⟩
    refine WP.mono (dbl2_ok hL hA hp hC hM3 hP hF St hj hc hc2 xt It Jt)
      fun t' ⟨St', xt', yt', E', It', Jt'⟩ => ?_
    obtain ev : isa.eval (.nonzero .x .x2) t' = some (decide (c - 1 ≠ 0)) := by
      show some (t'.read .x .x2 != 0) = _
      rw [read_x, yt']
      rcases (by omega_using [hc, hc2] : c = 1 ∨ c = 2) with rfl | rfl <;> rfl
    rcases (by omega_using [hc, hc2] : c = 1 ∨ c = 2) with rfl | rfl
    · refine Or.inl ⟨ev, St', by simpa using xt', E', It', ?_⟩
      rw [show 16 * e = 4 * (4 ^ (2 - 1) * e) by simp only [Nat.reduceSub, Nat.reducePow]; omega_using []]
      exact Jt'
    · refine Or.inr ⟨ev, 1, by decide, Nat.le_refl _, by decide, St', xt', E', It', by simpa using Jt'⟩
  refine WP.seq (WP.mono hloop fun s₅ ⟨S₅, x₅, E₅, I₅, J₅⟩ => ?_)
  -- Back to projective coordinates, in `R`.
  refine WP.mono (winNP_ok hL hA hp fromJN_ok a4 w4.1 w4.2.1 w4.2.2 I₅
    (by intro x hx; simp only [rcbR, dblV, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))
    fun s₆ ⟨k₆, U₆, E₆, I₆, o₆, v₆⟩ => ?_
  obtain S₆ := S₅.next hL I₆.scr (k₆.mono clob_combClob) U₆
  obtain ⟨-, -, -, hz₅⟩ := S₅.ro_tmv hL hF
  obtain z₅ : E₅ K.zero = 0 := by
    rw [← I₅.val _ (by simp [dblV]), hz₅]; exact toM_zero _ _
  obtain r₆ : (E₆ K.R.x, E₆ K.R.y, E₆ K.R.z) = (E₅ K.E.x * E₅ K.E.z, E₅ K.E.y + E₅ K.zero,
      E₅ K.E.z * E₅ K.E.z * E₅ K.E.z) := v₆.trans (fromJN_run _)
  simp only [z₅, Prod.mk.injEq] at r₆
  obtain ez : E₆ K.E.z = E₅ K.E.z := o₆ _ (a4.apart _ (by simp [rcbR]))
  refine ⟨S₆, by rw [k₆.gpr _ (x19_not_clob _), x₅, hx],
    fun x hx => I₆.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with
      h | h | h | h <;> simp [h, dblV]),
    E₅ K.E.x, E₅ K.E.y, E₅ K.E.z, J₅, ?_, ?_, ?_, ?_⟩
  · exact (I₆.val _ (by simp)).trans r₆.1
  · exact (I₆.val _ (by simp)).trans (r₆.2.1.trans (by grind))
  · exact (I₆.val _ (by simp)).trans r₆.2.2
  · exact (I₆.val _ (by simp [dblV])).trans ez

/-! ## `Y = 1` where `Z = 0` -/

theorem sel_mask (c v : BitVec 64) (p : Prop) [Decidable p] :
    c &&& mask p ||| v &&& ~~~(mask p) = if p then c else v := by
  by_cases h : p <;> simp [mask, h, -BitVec.reduceAllOnes]

/-- Word `w` of `R.y`: Montgomery's one where `x2` is the mask of `p`. -/
theorem ySelWord_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (K : WinCfg)
    (p : Prop) [Decidable p] (hx2 : s.gpr .x2 = mask p) {w : Nat} (ho : K.R.y + 8 * w + 8 ≤ size)
    (ho8 : K.R.y % 8 = 0) :
    WP isa (.block (WinCfg.ySelWord K w)) s fun t =>
      t.mem = s.mem.writeW (off base (K.R.y + 8 * w))
        (if p then wordOf K.one w else word s.mem base (K.R.y + 8 * w)) ∧
      KeepRegs [.x4, .x9] s t := by
  rw [show WinCfg.ySelWord K w = ([ld .x9 (K.R.y + 8 * w)] : List Instr) ++
      (([.bicRor .x .x9 .x9 .x2 0] : List Instr) ++ (const64 .x4 (wordOf K.one w) ++
        (([.logic .and .x .x4 .x4 .x2, .logic .orr .x .x4 .x4 .x9] : List Instr) ++
          ([st .x4 (K.R.y + 8 * w)] : List Instr)))) by
      simp only [WinCfg.ySelWord, List.cons_append, List.nil_append],
    WP.block_append_iff]
  refine WP.mono (ld_ok hs (d := K.R.y + 8 * w) ho (by omega_using [ho8]) .x9) fun s₁ ⟨e₁, k₁, _⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain m₁ : s₁.gpr .x2 = mask p := (k₁.gpr _ (by decide)).trans hx2
  rw [WP.block_append_iff]
  obtain hb : WP isa (.block [.bicRor .x .x9 .x9 .x2 0]) s₁ fun t =>
      t.gpr .x9 = word s.mem base (K.R.y + 8 * w) &&& ~~~(mask p) ∧ Keeps [.x9] s₁ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits,
      show (0 : Nat) < 64 from by decide, ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      rotateRight_zero', e₁, m₁, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)
  refine WP.mono hb fun s₂ ⟨x₂, k₂⟩ => ?_
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s₂ .x4 _) fun s₃ ⟨x₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain m₃ : s₃.gpr .x2 = mask p := by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), m₁]
  obtain n₃ : s₃.gpr .x9 = word s.mem base (K.R.y + 8 * w) &&& ~~~(mask p) := by
    rw [k₃.gpr _ (by decide), x₂]
  rw [WP.block_append_iff]
  obtain hc : WP isa (.block [.logic .and .x .x4 .x4 .x2, .logic .orr .x .x4 .x4 .x9]) s₃ fun t =>
      t.gpr .x4 = (if p then wordOf K.one w else word s.mem base (K.R.y + 8 * w)) ∧
        Keeps [.x4] s₃ t := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write,
      BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq, x₃, m₃, n₃, sel_mask,
      Option.some.injEq, exists_eq_left']
    refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]
  refine WP.mono hc fun s₄ ⟨x₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  refine WP.mono (st_out hs₄ (o := K.R.y + 8 * w) ho (by omega_using [ho8]) .x4) fun t ⟨m, kt, _⟩ => ⟨?_, ?_⟩
  · rw [m, x₄, k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  · exact ((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      (((Keeps.regs k₃).mono (by decide)).trans ((Keeps.regs k₄).mono (by decide)))).trans
      (kt.mono (by decide))

/-- The first `k` words of `R.y`. -/
theorem ySelWords_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (K : WinCfg)
    (p : Prop) [Decidable p] (hx2 : s.gpr .x2 = mask p) (ho8 : K.R.y % 8 = 0) :
    ∀ k, K.R.y + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap (WinCfg.ySelWord K))) s fun t =>
      (∀ w < k, word t.mem base (K.R.y + 8 * w) =
        if p then wordOf K.one w else word s.mem base (K.R.y + 8 * w)) ∧
      KeepRegs [.x4, .x9] s t ∧ Outside base K.R.y (8 * k) s.mem t.mem
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (ySelWords_ok hs K p hx2 ho8 k (by omega_using [hk])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    refine WP.mono (ySelWord_ok hs₁ K p ((k₁.gpr _ (by decide)).trans hx2) (w := k) (by omega_using [hk]) ho8)
      fun s₂ ⟨m₂, k₂⟩ => ?_
    obtain O₂ : Outside base (K.R.y + 8 * k) 8 s₁.mem s₂.mem := by
      rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hk, hn])
    refine ⟨fun j hj => ?_, k₁.trans k₂,
      (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))⟩
    rcases Nat.lt_or_ge j k with h | h
    · rw [O₂.word (by omega_using [h]) (by omega_using [hk, hn, h]), e₁ j h]
    · obtain rfl : j = k := by omega_using [hj, h]
      rw [m₂, word_writeW_self, O₁.word (by omega_using []) (by omega_using [hn, hk])]

/-- `R.y` = Montgomery's one where `E.z` is zero. -/
theorem ySel_ok {K : WinCfg} {base : Addr} {size : Nat} (hL : WinLay K size) (hA : WinA K)
    {s : State} (hs : Scr s base size) (h1 : K.one < 2 ^ (64 * K.M.n)) :
    WP isa (.block (WinCfg.ySel K)) s fun t =>
      wordsVal t.mem base K.R.y K.M.n = (if wordsVal s.mem base K.E.z K.M.n = 0 then K.one
        else wordsVal s.mem base K.R.y K.M.n) ∧
      KeepRegs [.x1, .x2, .x4, .x5, .x7, .x9, .x16] s t ∧
      Unch base [(K.R.y, 8 * K.M.n)] s.mem t.mem := by
  have hn := hs.nowrap
  obtain hy : K.R.y ∈ winSlots K := by win_in
  obtain hz : K.E.z ∈ winSlots K := by win_in
  rw [WinCfg.ySel, WP.block_append_iff]
  refine WP.mono (zeroMask_ok hs hL.n0 (hL.lay.le _ hz) (hA.sl _ hz)) fun s₁ ⟨m₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono (ySelWords_ok hs₁ K _ m₁ (hA.sl _ hy) K.M.n (hL.lay.le _ hy))
    fun t ⟨e, kt, O⟩ => ⟨?_, ?_, ?_⟩
  · by_cases hz0 : wordsVal s.mem base K.E.z K.M.n = 0
    · simp only [hz0, ↓reduceIte]
      exact wordsVal_of_shifts _ _ _ _ _ h1 fun j hj => by simp only [e j hj, hz0, ↓reduceIte]; rfl
    · simp only [hz0, ↓reduceIte]
      rw [← k₁.mem]
      exact wordsVal_of_words _ _ _ _ _ _ fun j hj => by simp only [e j hj, hz0, ↓reduceIte]
  · exact ((Keeps.regs k₁).mono (by decide)).trans (kt.mono (by decide))
  · rw [← k₁.mem]; exact O.unch.mono (by simp)

/-- `R = 16 R`: `[e]P` to `[16 e]P`. -/
theorem quad_ok {pa : Option AddFn} {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s₀ s : State} (hF : WinFixed K C base s₀ P k)
    (hS : WinSt K C base size P s₀ s) {e j : Nat} (hj : j < 2 ^ 32)
    (hx : s.gpr .x19 = BitVec.ofNat 64 j)
    (hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
      (mul e P)) :
    WP isa (WinCfg.quad K pa) s fun s' =>
      WinSt K C base size P s₀ s' ∧ s'.gpr .x19 = s.gpr .x19 ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (16 * e) P) := by
  rw [WinCfg.quad]
  refine WP.seq (WP.mono (jac_ok hL hA hp hC hM3 hP hF hS hj hx hlt hR)
    fun s₁ ⟨S₁, x₁, l₁, X, Y, Z, hJ, ex, ey, ez, eE⟩ => ?_)
  have hn := S₁.scr.nowrap
  refine WP.mono (ySel_ok hL hA S₁.scr (Nat.lt_trans hone_lt hpn)) fun s₂ ⟨v₂, k₂, U₂⟩ => ?_
  obtain hRy : K.R.y ∈ winOther K := by win_in
  obtain c₂ : ∀ r ∈ [Reg.x1, .x2, .x4, .x5, .x7, .x9, .x16], r ∈ combClob K.M.n := by
    intro r hr
    simp only [combClob, clob, maskRegs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain S₂ := S₁.next hL (S₁.scr.of_keepRegs k₂ (by decide)) (k₂.mono c₂)
    (U₂.mono fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact List.mem_append_left _ (List.mem_map_of_mem hRy))
  obtain ⟨rxy, -, ryz, -⟩ := hL.other_ne
  obtain hws : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winWs K := fun x hx => winOther_ws K x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_in)
  obtain eR : ∀ x ∈ [K.R.x, K.R.z], x ≠ K.R.y →
      wordsVal s₂.mem base x K.M.n = wordsVal s₁.mem base x K.M.n := by
    intro x hx hne
    obtain hxw : x ∈ winWs K := hws x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h <;> simp [h])
    refine U₂.wordsVal (fun w hw => ?_) (by have := hL.lay.le x (winWs_slots K x hxw); omega_using [hn, this])
    rw [List.mem_singleton.mp hw]
    exact hL.apart₂ hxw (hws _ (by simp)) hne
  obtain ex₂ := eR K.R.x (by simp) rxy
  obtain ez₂ := eR K.R.z (by simp) (Ne.symm ryz)
  obtain tm : ∀ {x}, wordsVal s₂.mem base x K.M.n = wordsVal s₁.mem base x K.M.n →
      tmv C K.M.n base s₂ x = tmv C K.M.n base s₁ x := fun h => by
    show toM _ _ _ = toM _ _ _; rw [h]
  obtain hZ : (wordsVal s₁.mem base K.E.z K.M.n = 0) ↔ Z = 0 := by
    rw [← toM_eq_zero_iff hp (l₁ _ (by simp)), ← eE]
  obtain ey₂ : tmv C K.M.n base s₂ K.R.y = if Z = 0 then 1 else Y := by
    by_cases h : wordsVal s₁.mem base K.E.z K.M.n = 0
    · have e₂ : wordsVal s₂.mem base K.R.y K.M.n = K.one := by rw [v₂]; simp only [h, ↓reduceIte]
      show toM _ _ _ = _
      rw [e₂, hone]; simp only [hZ.mp h, ↓reduceIte]
    · have e₂ : wordsVal s₂.mem base K.R.y K.M.n = wordsVal s₁.mem base K.R.y K.M.n := by
        rw [v₂]; simp only [h, ↓reduceIte]
      rw [tm e₂, ey]
      exact (ite_eq_right_iff.mpr fun h' => absurd (hZ.mpr h') h).symm
  refine ⟨S₂, (k₂.gpr _ (by decide)).trans x₁, fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₂]; exact l₁ _ (by simp)
    · rw [v₂]; split
      · exact hone_lt
      · exact l₁ _ (by simp)
    · rw [ez₂]; exact l₁ _ (by simp)
  · rw [tm ex₂, ey₂, tm ez₂, ex, ez]
    exact InvJ.out hC hJ

end VG.Proof.Weierstrass.AArch64
