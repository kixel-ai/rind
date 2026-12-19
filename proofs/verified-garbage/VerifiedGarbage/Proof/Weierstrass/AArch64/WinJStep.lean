module

import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Impl.Weierstrass.AArch64.WindowJ
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase

/-!
# Field programs of Jacobian coordinates on AArch64

What a doubling must do for the windows (`DblSpec`), and field programs whose
sums and differences are calls (`linProg_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- The slots the Jacobian window method's field programs use are apart:
the doublings between `R` and `D`, and `fromJ` from `R` into `D` (`z` the
slots of zero). -/
theorem _root_.VG.Proof.Weierstrass.WinLay.rcbApart_winJ {K : WinCfg} {size : Nat} (hL : WinLay K size) :
    RcbApart K.S K.R K.R K.D ∧ RcbApart K.S K.D K.D K.R ∧
      RcbApart K.S K.R ⟨K.zero, K.zero, K.zero⟩ K.D :=
  ⟨hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 13, 14, 15]) (lr := [16, 17, 0, 1, 2, 0, 1, 2]) rfl rfl,
    hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 0, 1, 2]) (lr := [16, 17, 13, 14, 15, 13, 14, 15]) rfl rfl,
    hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 13, 14, 15]) (lr := [16, 17, 0, 1, 2, 18, 18, 18]) rfl rfl⟩

/-- The slots of a point, written. -/
theorem pt_other {K : WinCfg} {p : Pt} (h : p = K.R ∨ p = K.E ∨ p = K.D) :
    ∀ x ∈ [p.x, p.y, p.z], x ∈ winOther K := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases h with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> win_mem

theorem x30_not_clob (n : Nat) : Reg.x30 ∉ clob n := fun h => absurd (mem_clobAll h) (by decide)

/-! ## Doublings -/

/-- The slots the doublings keep in the environment: `R` and the constants. -/
def dblVR (K : WinCfg) : List Nat := [K.R.x, K.R.y, K.R.z, K.S.a, K.S.b3, K.zero]

/-- What a window's doubling from `p` into `o` must do, the slots `V`
holding their values: change only the registers `combClob` and the loop's
slots, and leave `o` holding `2p` by the numbered doubling. -/
def DblSpec (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (prog : Prog isa) (p o : Pt)
    (V : List Nat) : Prop :=
  ∀ (E : Nat → Fe C) (s : State), Inv K.M base size C.p (· ∈ winSlots K) V E s →
    WP isa prog s fun s' => KeepRegs (clob K.M.n ++ winSaved K.M.n) s s' ∧ Unch base (loopW K) s.mem s'.mem ∧
      ∃ E' : Nat → Fe C, Inv K.M base size C.p (· ∈ winSlots K) ([o.x, o.y, o.z] ++ V) E' s' ∧
      (E' o.x, E' o.y, E' o.z) = (runOps (dblJChoiceN (K.M.n == 4)) (fun y => E (rcbσ K.S p p o y)) 6,
        runOps (dblJChoiceN (K.M.n == 4)) (fun y => E (rcbσ K.S p p o y)) 7,
        runOps (dblJChoiceN (K.M.n == 4)) (fun y => E (rcbσ K.S p p o y)) 8)

/-! ## Calls for sums and differences -/

/-- What a field operation keeps, calls of it included: all but the link. -/
structure LinkKeepJ (M : Mod) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob M.n → r ≠ .x30 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : ∀ x, (∀ w ∈ W, ofs base x < w ∨ w + 8 * M.n ≤ ofs base x) →
    (ofs base x < M.tmp ∨ M.tmp + 8 * M.n ≤ ofs base x) → s'.mem x = s.mem x

theorem _root_.VG.Proof.Mont.AArch64.OpKeep.linkJ {M : Mod} {base : Addr} {o : Nat} {s s' : State} (h : OpKeep M base o s s') :
    LinkKeepJ M base [o] s s' :=
  ⟨fun r hr _ => h.gpr r hr, h.rd, h.wr, h.sp, fun x hx ht => h.mem x (hx o (List.mem_singleton_self _)) ht⟩

theorem linFn_ok {M : Mod} {base : Addr} {size m : Nat} {s : State} (hs : Scr s base size)
    (hM : ModOkA M size m s.mem base) (hA : ModA M) (hf : M.n = 6 ∨ P521.supported M = true) {sb : Bool}
    {po pa pb : Addr} (hpo : PtrW s (WinCfg.linO M.n) po (8 * M.n)) (hpa : Ptr s (WinCfg.linA M.n) pa (8 * M.n))
    (hpb : Ptr s (WinCfg.linB M.n) pb (8 * M.n))
    (hAl : wordsVal s.mem pa 0 M.n < m) (hBl : wordsVal s.mem pb 0 M.n < m) :
    WP isa (WinCfg.linFn M sb) s fun t => OpKeepR M.n po 0 s t ∧
      wordsVal t.mem po 0 M.n = if sb then (wordsVal s.mem pa 0 M.n + m - wordsVal s.mem pb 0 M.n) % m
        else (wordsVal s.mem pa 0 M.n + wordsVal s.mem pb 0 M.n) % m := by
  unfold WinCfg.linFn
  cases h : P521.supported M with
  | true =>
    obtain ⟨hn, hm⟩ := P521.supported_mod h hM.red
    have r5 : WinCfg.linO 9 = .x5 := rfl
    have r3 : WinCfg.linA 9 = .x3 := rfl
    have r4 : WinCfg.linB 9 = .x4 := rfl
    rw [hn] at hpo hpa hpb
    rw [r5] at hpo
    rw [r3] at hpa
    rw [r4] at hpb
    rw [hn, hm] at hAl hBl
    rw [hn, hm, r5, r3, r4]
    cases sb with
    | true =>
      refine WP.mono (VG.Proof.Mont.AArch64.P521.subR_ok hpa hpb hpo hAl hBl) fun t ⟨k, v⟩ => ⟨k, ?_⟩
      rw [ite_eq_left rfl]; exact v
    | false =>
      refine WP.mono (VG.Proof.Mont.AArch64.P521.addR_ok hpa hpb hpo hAl hBl) fun t ⟨k, v⟩ => ⟨k, ?_⟩
      rw [ite_eq_right (by decide)]; exact v
  | false =>
    have hn : M.n = 6 := hf.resolve_right (by rw [h]; decide)
    have h1 : WinCfg.linA M.n ∉ Reg.x7 :: low M.n := by rw [hn]; decide
    have h2 : WinCfg.linB M.n ∉ Reg.x7 :: .x2 :: low M.n := by rw [hn]; decide
    have h3 : WinCfg.linO M.n ∉ Reg.x7 :: top M.n :: .x2 :: .x17 :: low M.n ++ dRegs M.n := by rw [hn]; decide
    cases sb with
    | true => exact subR_okW hs hM.toW hM.n10 hA hpo hpa hpb h1 h2 h3 hAl hBl
    | false => exact addR_okW hs hM.toW hM.n10 hA hpo hpa hpb h1 h2 h3 (by omega_using [hAl, hBl])

theorem linPtrs_ok {n o a b : Nat} (hn : n = 6 ∨ n = 9) (ho : o < 4096) (ha : a < 4096) (hb : b < 4096) (s : State) :
    WP isa (.block [.addImm .x (WinCfg.linO n) .x0 o, .addImm .x (WinCfg.linA n) .x0 a,
      .addImm .x (WinCfg.linB n) .x0 b]) s fun t =>
      t.gpr (WinCfg.linO n) = off (s.gpr .x0) o ∧ t.gpr (WinCfg.linA n) = off (s.gpr .x0) a ∧
      t.gpr (WinCfg.linB n) = off (s.gpr .x0) b ∧
      Keeps [WinCfg.linO n, WinCfg.linA n, WinCfg.linB n] s t := by
  apply WP.of_runBlock
  rcases hn with rfl | rfl <;>
  · simp only [WinCfg.linO, WinCfg.linA, WinCfg.linB, Nat.reduceEqDiff, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil,
      exec_addImm_x ho, exec_addImm_x ha, exec_addImm_x hb, State.read, BitVec.setWidth_eq, RegUpd.gpr_write,
      reduceCtorEq, Option.some.injEq, exists_eq_left', off]
    refine ⟨trivial, trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- A call of a sum or difference. -/
theorem linCall_ok {f : String} {M : Mod} {base : Addr} {size m : Nat} {s : State} (hs₀ : Scr s base size)
    (hM : ModOkA M size m s.mem base) (hA : ModA M) {sb : Bool} {o a b : Nat} (hf : WinCfg.linFits M o a b = true)
    (lo : o + 8 * M.n ≤ size) (la : a + 8 * M.n ≤ size) (lb : b + 8 * M.n ≤ size)
    (hAl : wordsVal s.mem base a M.n < m) (hBl : wordsVal s.mem base b M.n < m) :
    WP isa (WinCfg.linCall f M sb o a b) s fun t => LinkKeepJ M base [o] s t ∧
      wordsVal t.mem base o M.n = if sb then (wordsVal s.mem base a M.n + m - wordsVal s.mem base b M.n) % m
        else (wordsVal s.mem base a M.n + wordsVal s.mem base b M.n) % m := by
  simp only [WinCfg.linFits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨hf, ⟨ho, ha⟩, hb⟩ := hf
  have hn : M.n = 6 ∨ M.n = 9 := hf.imp id fun h => (P521.supported_mod h hM.red).1
  have hsz : size ≤ 32768 := hs₀.enc
  have hnw := hs₀.nowrap
  unfold WinCfg.linCall
  refine WP.seq (WP.mono (linPtrs_ok hn ho ha hb s) fun q ⟨qo, qa, qb, kq⟩ => ?_)
  rw [hs₀.x0] at qo qa qb
  have link : ∀ r ∈ [WinCfg.linO M.n, WinCfg.linA M.n, WinCfg.linB M.n, Reg.x0], q.callEntry.gpr r = q.gpr r := fun r hr =>
    State.callEntry_gpr q (by revert r; rcases hn with h | h <;> rw [h] <;> decide)
  have hx0 : Reg.x0 ∉ [WinCfg.linO M.n, WinCfg.linA M.n, WinCfg.linB M.n] := by
    rcases hn with h | h <;> rw [h] <;> decide
  have hsub : ∀ r ∈ [WinCfg.linO M.n, WinCfg.linA M.n, WinCfg.linB M.n], r ∈ clob M.n := by
    rcases hn with h | h <;> rw [h] <;> decide
  have hs : Scr q.callEntry base size :=
    ⟨(link .x0 (by simp)).trans ((kq.gpr _ hx0).trans hs₀.x0), by
      rw [State.callEntry_wr, kq.wr]; exact hs₀.wr, hnw, hsz⟩
  have hmem : q.callEntry.mem = s.mem := kq.mem
  have ptr : ∀ {d e : Nat}, d + 8 ≤ 8 * M.n → e + 8 * M.n ≤ size →
      InRegions (q.callEntry.rd ++ q.callEntry.wr) (off base e + BitVec.ofNat 64 d) 8 := fun {d e} hd he => by
    show InRegions _ (off (off base e) d) 8
    rw [Mont.off_off]
    have := hs.ld (d := e + d) (by omega_using [hd, he])
    rwa [hs.x0] at this
  have hpa : Ptr q.callEntry (WinCfg.linA M.n) (off base a) (8 * M.n) :=
    ⟨(link _ (by simp)).trans qa, fun d hd => ptr hd la, by omega_using [la, hsz]⟩
  have hpb : Ptr q.callEntry (WinCfg.linB M.n) (off base b) (8 * M.n) :=
    ⟨(link _ (by simp)).trans qb, fun d hd => ptr hd lb, by omega_using [lb, hsz]⟩
  have n0 : 0 < M.n := hM.n0
  have hpo : PtrW q.callEntry (WinCfg.linO M.n) (off base o) (8 * M.n) := by
    refine ⟨(link _ (by simp)).trans qo, fun d hd => ?_, by omega_using [lo, hsz], ?_⟩
    · show InRegions _ (off (off base o) d) 8
      rw [Mont.off_off]
      have := hs.st (d := o + d) (by omega_using [lo, hd])
      rwa [hs.x0] at this
    · simp only [off]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [lo, hsz]),
        Nat.mod_eq_of_lt (by omega_using [hnw, lo, n0])]
      omega_using [hnw, lo]
  have ev : ∀ x, wordsVal q.callEntry.mem (off base x) 0 M.n = wordsVal s.mem base x M.n := fun x => by
    rw [Mont.wordsVal_off, Nat.add_zero, hmem]
  obtain ⟨tr, t, et, kt, eq⟩ := linFn_ok (sb := sb) hs (by rw [hmem]; exact hM) hA hf hpo hpa hpb (by rw [ev]; exact hAl) (by rw [ev]; exact hBl)
  have ret : isa.ret q.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr _ (x30_not_clob _), ite_true]
  have out : Outside base o (8 * M.n) s.mem t.mem := by
    have h : Outside (off base o) 0 (8 * M.n) q.callEntry.mem t.mem := kt.mem
    rw [hmem] at h
    exact Mont.Outside.of_off h (by omega_using [lo, hsz])
  rw [Mont.wordsVal_off, Nat.add_zero, ev, ev] at eq
  refine ⟨_, t, Exec.call (call_callEntry q) et ret, ⟨fun r hr h30 => ?_, kt.rd.trans kq.rd, kt.wr.trans kq.wr,
    kt.sp.trans kq.sp, fun x hx _ => out x (hx o (List.mem_singleton_self _))⟩, eq⟩
  rw [kt.gpr r hr, State.callEntry_gpr q (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hr (h ▸ (by simp [clob])), fun h => hr (h ▸ (by simp [clob])), h30⟩), kq.gpr r fun h => hr (hsub r h)]

/-- `Inv.update` for an operation that may lose the link. -/
theorem Inv.updateJ {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    {V : List Nat} {E : Nat → Fin m} {s s' : State} (hI : Inv M base size m Sl V E s) {o : Nat}
    (ho : Sl o) (hk : LinkKeepJ M base [o] s s') (hr : wordsVal s'.mem base o M.n < m) {v : Fin m}
    (hv : toM m (2 ^ (64 * M.n)) (wordsVal s'.mem base o M.n) = v) :
    Inv M base size m Sl (o :: V) (Fun.update E o v) s' := by
  let s₀ : State := {s with gpr := fun r => if r = .x30 then s'.gpr .x30 else s.gpr r}
  have hI₀ : Inv M base size m Sl V E s₀ := hI.of_mem ⟨hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩ rfl
  have hok : OpKeep M base o s₀ s' := ⟨fun r hr => by
    show _ = if r = .x30 then s'.gpr .x30 else s.gpr r
    split
    · next h => rw [h]
    · next h => exact hk.gpr r hr h, hk.rd, hk.wr, hk.sp, fun x hx ht => hk.mem x (by simpa using hx) ht⟩
  exact hI₀.update hL ho hok hr hv

/-- One operation. -/
theorem opLin_ok {F : WinCfg.LinFns} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hLow : Low M (op.out :: op.ins)) (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (WinCfg.opLin F M op) s fun s' =>
      LinkKeepJ M base [op.out] s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s' := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  cases op with
  | mul o a b => exact WP.mono (opProg_ok hL hAl hm hI hS hLow hR) fun _ ⟨k, I⟩ => ⟨k.linkJ, I⟩
  | add o a b =>
    simp only [WinCfg.opLin]
    split
    · next h =>
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
      refine WP.mono (linCall_ok hI.scr hI.mod hAl.mod h (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
        (hI.lt a hR.1) (hI.lt b hR.2)) fun s' ⟨hk, heq⟩ => ⟨hk, Inv.updateJ hL hI hS.1 hk ?_ ?_⟩
      · rw [heq]; exact Nat.mod_lt _ m0
      · rw [heq]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [toM_add, hI.val a hR.1, hI.val b hR.2]
    · exact WP.mono (fop_ok hL hAl hm hI hS hR) fun _ ⟨k, I⟩ => ⟨k.linkJ, I⟩
  | sub o a b =>
    simp only [WinCfg.opLin]
    split
    · next h =>
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
      have hB := hI.lt b hR.2
      refine WP.mono (linCall_ok hI.scr hI.mod hAl.mod h (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
        (hI.lt a hR.1) hB) fun s' ⟨hk, heq⟩ => ⟨hk, Inv.updateJ hL hI hS.1 hk ?_ ?_⟩
      · rw [heq]; exact Nat.mod_lt _ m0
      · rw [heq]; simp only [↓reduceIte]; rw [toM_sub (by omega_using [hB]), hI.val a hR.1, hI.val b hR.2]
    · exact WP.mono (fop_ok hL hAl hm hI hS hR) fun _ ⟨k, I⟩ => ⟨k.linkJ, I⟩

/-- The operations, the link aside. -/
theorem progsLin_ok {F : WinCfg.LinFns} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv M base size m Sl V E s → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) →
      (∀ op ∈ ops, Low M (op.out :: op.ins)) → readsOk ops V = true →
      WP isa (progs (ops.map (WinCfg.opLin F M))) s fun s' => LinkKeepJ M base (ops.map FOp.out) s s' ∧
        Inv M base size m Sl (validAfter ops V) (runOps ops E) s'
  | [], _, _, s, hI, _, _, _ => WP.block_nil ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, hI⟩
  | [op], V, E, s, hI, hS, hf, hR => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    exact opLin_ok hL hAl hm hI (hS op (List.mem_cons_self ..)) (hf op (List.mem_cons_self ..)) hR.1
  | op :: op' :: ops, V, E, s, hI, hS, hf, hR => by
    rw [readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    show WP isa (.seq (WinCfg.opLin F M op) (progs ((op' :: ops).map (WinCfg.opLin F M)))) s _
    refine WP.seq (WP.mono (opLin_ok hL hAl hm hI (hS op (List.mem_cons_self ..)) (hf op (List.mem_cons_self ..))
      hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_)
    refine WP.mono (progsLin_ok hL hAl hm (op' :: ops) I₁ (fun op'' h => hS op'' (List.mem_cons_of_mem _ h))
      (fun op'' h => hf op'' (List.mem_cons_of_mem _ h)) hR.2)
      fun s₂ ⟨k₂, I₂⟩ => ⟨⟨fun r hr h => (k₂.gpr r hr h).trans (k₁.gpr r hr h), k₂.rd.trans k₁.rd,
        k₂.wr.trans k₁.wr, k₂.sp.trans k₁.sp, fun x hx ht => ?_⟩, I₂⟩
    rw [List.map_cons] at hx
    rw [k₂.mem x (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ht,
      k₁.mem x (fun w hw => hx w (by rw [List.mem_singleton.mp hw]; exact List.mem_cons_self ..)) ht]

/-- The operations, the link kept around them. -/
theorem linProg_ok {F : Option WinCfg.LinFns} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp)
    (hf : ∀ G, F = some G → (progs (ops.map (WinCfg.opLin G M))).allInstrs (fun i => !vclobbers i .v30) = true)
    {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x)
    (hLow : ∀ op ∈ ops, Low M (op.out :: op.ins)) (hR : readsOk ops V = true) :
    WP isa (WinCfg.linProg F M ops) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' := by
  cases F with
  | none => exact fprogB_ok (share := false) hL hAl hm ops hI hS hLow hR
  | some G =>
    have hv := hf G rfl
    rw [Code.allInstrs_eq] at hv
    unfold WinCfg.linProg
    refine WP.seq (WP.mono (insOf_ok [(.x30, .v30, 0)] s (by simp) (by decide)) fun a ⟨ag, am, ard, awr, asp, al, _⟩ => ?_)
    have ka : KeepRegs [] s a := ⟨fun r _ => congrFun ag r, ard, awr, asp⟩
    have Ia := hI.of_mem (hI.scr.of_keepRegs ka (by decide)) am
    obtain ⟨tr, t, et, kt, It⟩ := progsLin_ok (F := G) hL hAl hm ops Ia hS hLow hR
    have keep : t.v .v30 = a.v .v30 := Exec.vec (fun i hi => by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hv i hi) et
    refine WP.seq ⟨tr, t, et, ?_⟩
    refine WP.mono (umovOf_ok [(.x30, .v30, 0)] t (by simp) (by decide)) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
    have h30 : z.gpr .x30 = s.gpr .x30 := by
      rw [zl (.x30, .v30, 0) (by simp)]
      show laneOf t .v30 0 = _
      rw [laneOf, keep]
      exact al (.x30, .v30, 0) (by simp)
    have Iz := It.of_mem (It.scr.of_keepRegs (rs := [.x30])
      ⟨fun r hr => zg r (by simpa using hr), zrd, zwr, zsp⟩ (by decide)) zm
    refine ⟨⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp),
      fun x hx ht => by rw [zm, kt.mem x hx ht, am]⟩, Iz⟩
    by_cases h : r = .x30
    · rw [h, h30]
    · rw [zg r (by simpa using h), kt.gpr r hr h, ag]

end VG.Proof.Weierstrass.AArch64
