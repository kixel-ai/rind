module

public import VerifiedGarbage.Proof.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.Det
public import VerifiedGarbage.Impl.P384.AArch64.Joint
public import VerifiedGarbage.Proof.Weierstrass.Joint
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Impl.P384.AArch64.Joint
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PowLit

/-! # P-384's joint multiplication, not in Montgomery's form (AArch64) -/

-- separate module: the loop's proofs, which a change to the verification does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.Joint

open VG VG.AArch64 VG.Impl.P384.AArch64 VG.Proof.P384.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th)
open VG.Impl.Fe58.AArch64 (T0 next cnt)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Proof.Ed25519.AArch64 (Keeps)
open VG.Proof.Fe58.AArch64 (T M Ar Fr look Kp Kv nW M.set M.put M.ln kp_set kp_set2 look_set)
open VG.Proof.Fe58.AArch64.Joint (D D.nil D.ite D.loop D.of CTs eval_nz ldrb_ok)
open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve} {b τ S : Addr} {G Q A B : Point C} {u v j j' : Nat} {X Y : M → Prop} {c : Prog isa}

/-! ## The loop's states -/

/-- Public bytes outside the area. -/
def Dig (b : Addr) (a : Nat → Addr) (n : Nat) (f : Nat → BitVec 8) (s : State) : Prop :=
  ∀ i < n, InRegions (s.rd ++ s.wr) (a i) 1 ∧ 4096 ≤ ofs b (a i) ∧ s.mem (a i) = f i

abbrev qA (b : Addr) (i : Nat) : Addr := b - BitVec.ofNat 64 QD + BitVec.ofNat 64 (i + 1)
abbrev gA (b : Addr) (i : Nat) : Addr := b - BitVec.ofNat 64 GD + BitVec.ofNat 64 (i + 2)

/-- The generator's table, outside the area. -/
structure Gen (b T : Addr) (G : Point C) (s : State) : Prop where
  sym : s.syms "VG_P384_GTAB" = T
  rd : ∀ i < 128, ∀ d, d + 8 ≤ 96 → InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (96 * i) + BitVec.ofNat 64 d) 8
  out : ∀ i < 12288, 4096 ≤ ofs b (T + BitVec.ofNat 64 i)
  e : ∀ i < 128, wordsVal s.mem (T + BitVec.ofNat 64 (96 * i)) 0 6 ≤ p ∧ wordsVal s.mem (T + BitVec.ofNat 64 (96 * i)) 48 6 ≤ p ∧
    InvJ C (Fin.ofNat C.p (wordsVal s.mem (T + BitVec.ofNat 64 (96 * i)) 0 6)) (Fin.ofNat C.p (wordsVal s.mem (T + BitVec.ofNat 64 (96 * i)) 48 6)) 1 (mul (2 * i + 1) G)

/-- What the loop starts from, outside the area. -/
structure Jo (b T S : Addr) (G : Point C) (u v : Nat) (s : State) : Prop where
  ar : Ar b s
  sp : s.sp = S
  q : Dig b (qA b) 385 (FastNaf.byte 5 v) s
  g : Dig b (gA b) 770 (FastNaf.wbyte u) s
  t : Gen b T G s

/-- The area where `j` digits are left. -/
structure LM (b : Addr) (Q : Point C) (j : Nat) (m₀ m : M) : Prop where
  x0 : m.g .x0 = b
  t : Tb Q m
  l0 : m.ln 0 = BitVec.ofNat 64 j
  l1 : m.ln 1 = m₀.ln 1
  fr : Kv stepR [.v30, .v31] (blw 78) m₀ m

theorem LM.k {m₀ m m' : M} (h : LM b Q j m₀ m) (k : Kv stepR [.v31] (blw 78) m m') : LM b Q j m₀ m' := by
  have v := k.v .v30 (by decide)
  exact ⟨(k.g _ (by decide)).trans h.x0, h.t.w fun i hi => k.w i (by simp only [blw]; omega), (congrArg (BitVec.extractLsb' (64 * 0) 64) v).trans h.l0, (congrArg (BitVec.extractLsb' (64 * 1) 64) v).trans h.l1,
    h.fr.trans k (fun _ h => h) (by decide) fun _ h => h⟩

/-- The loop's states, from `s₀`. -/
structure LS (b T S : Addr) (G Q : Point C) (u v : Nat) (X : M → Prop) (j : Nat) (s₀ s : State) : Prop where
  o : Jo b T S G u v s₀
  fr : Fr b s₀ s
  sy : s.syms = s₀.syms
  l : LM b Q j (look b s₀) (look b s)
  x : X (look b s)

/-- Constant time for public registers. -/
abbrev CT (rs : List Reg) (c : Prog isa) : Prop := CTs "VG_P384_GTAB" rs c

theorem LS.pub {s₀ s : State} (h : LS b τ S G Q u v X j s₀ s) : s.sp = S ∧ s.syms "VG_P384_GTAB" = τ := ⟨h.fr.sp.trans h.o.sp, by rw [h.sy]; exact h.o.t.sym⟩

theorem D.st {rs : List Reg} (hc : CT rs c) (g : Reg → BitVec 64) (hg : ∀ m, m.g .x0 = b → X m → ∀ r ∈ rs, m.g r = g r)
    (h : ∀ s₀ s, LS b τ S G Q u v X j s₀ s → Ar b s → WP isa c s fun t => (Y (look b t) ∧ Kv stepR [.v31] (blw 78) (look b s) (look b t)) ∧ Fr b s t) :
    D c (LS b τ S G Q u v X j) (LS b τ S G Q u v Y j) :=
  D.of hc g (fun _ _ hs => ⟨hs.pub.1, hs.pub.2, hg _ hs.l.x0 hs.x⟩) fun s₀ s hs =>
    WP.mono_syms (h s₀ s hs (hs.o.ar.of hs.fr)) fun _ ⟨⟨y, k⟩, f⟩ e => ⟨hs.o, hs.fr.trans f, e.trans hs.sy, hs.l.k k, y⟩

theorem D.t {rs : List Reg} (hc : CT rs c) (g : Reg → BitVec 64) (hg : ∀ m, m.g .x0 = b → X m → ∀ r ∈ rs, m.g r = g r)
    (h : ∀ m, m.g .x0 = b → m.ln 0 = BitVec.ofNat 64 j → X m → T b c m fun m' => Y m' ∧ Kv stepR [.v31] (blw 78) m m') : D c (LS b τ S G Q u v X j) (LS b τ S G Q u v Y j) :=
  D.st hc g hg fun _ s hs ha => h _ hs.l.x0 hs.l.l0 hs.x s ha rfl

/-! ## The accumulator -/

/-- The word that says whether a point isn't infinity. -/
def fl : Point C → BitVec 64
  | .infinity => 0
  | .affine .. => 1

/-- The accumulator. -/
structure Acc (A : Point C) (m : M) : Prop where
  bd : Bd [0, 1, 2] m
  fl : m.w 72 = fl A
  pt : A ≠ .infinity → InvJ C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) A

theorem sl_k {rs : List Reg} {vs : List VReg} {W : Nat → Prop} {m m' : M} (k : Kv rs vs W m m') {n : Nat} (h8 : n ≠ 8) (h : ∀ i, 6 * n ≤ i → i < 6 * n + 6 → ¬ W i) : sl m' n = sl m n :=
  sl_w h8 fun i h1 h2 => k.w i (h i h1 h2)

theorem Acc.k {rs : List Reg} {vs : List VReg} {W : Nat → Prop} {m m' : M} (h : Acc A m) (k : Kv rs vs W m m') (hW : ∀ i, W i → 18 ≤ i ∧ i ≠ 72) : Acc A m' := by
  have s (n : Nat) (hn : n < 3) : sl m' n = sl m n := sl_k k (by omega) fun i _ _ h => by have := hW i h; omega
  refine ⟨h.bd.w fun n hn _ => s n ((by decide : ∀ n ∈ [0, 1, 2], n < 3) n hn), (k.w _ fun h => (hW _ h).2 rfl).trans h.fl, fun ha => ?_⟩
  rw [ev_w (s 0 (by decide)), ev_w (s 1 (by decide)), ev_w (s 2 (by decide))]
  exact h.pt ha

/-- The accumulator, and the point in slots 10 and 11. -/
structure En (A B : Point C) (m : M) : Prop where
  a : Acc A m
  bd : Bd [10, 11] m
  e : InvJ C (ev C.p m 10) (ev C.p m 11) 1 B

local macro "ct" rs:term : term => `(VG.Taint.constantTime (A := taintS ["VG_P384_GTAB"]) (Taint.ofRegs $rs) (fun _ _ _ _ h => h) (by taint_decide))

theorem gx {m : M} (h0 : m.g .x0 = b) : ∀ r ∈ [Reg.x0], m.g r = b := fun _ hr => List.mem_singleton.mp hr ▸ h0

theorem mul2_ne (H : Crv C) (hA : onCurve C A = true) (h : A ≠ .infinity) : add A A ≠ .infinity := by
  have e : add A A = mul 2 A := by
    rw [show add A A = add (mul 1 A) (mul 1 A) by rw [mul_one_pt], H.law.add_mul_mul hA]
  rw [e]
  exact Window5.mul_ne_infinity H.ord hA h (by decide) (Nat.lt_of_lt_of_le (by decide) H.n)

theorem fl_ne : A ≠ .infinity → fl A = 1 := by
  cases A with
  | infinity => exact fun h => absurd rfl h
  | affine => exact fun _ => rfl

theorem dbl_D (H : Crv C) (hA : onCurve C A = true) : D dbl1 (LS b τ S G Q u v (Acc A) j) (LS b τ S G Q u v (Acc (add A A)) j) := by
  refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ a => ?_
  refine T.mono (dbl1_ok H.p (half_ok H) h0 a.bd (by decide)) fun m' ⟨b1, e1, k1⟩ => ?_
  have k : Kv stepR [.v31] (blw 60) m m' := (Kv.refl stepR [.v31] (blw 60) m).trans k1 (fun _ h => h) (fun _ h => h) (wrSs_blw (n := 10) (by decide))
  refine ⟨⟨fun n hn => b1 n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ dblV [0, 1, 2]) n hn), (k.w 72 (by simp [blw])).trans (a.fl.trans ?_), fun h => ?_⟩,
    (Kv.refl stepR [.v31] (blw 78) m).trans k (fun _ h => h) (fun _ h => h) fun i h => Nat.lt_trans h (by decide)⟩
  · by_cases h : A = .infinity
    · subst h; rfl
    · rw [fl_ne h, fl_ne (mul2_ne H hA h)]
  · have ha : A ≠ .infinity := fun e => h (by rw [e]; rfl)
    rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide)]
    exact dblS_pt H.law H.am3 (half_ok H) hA (a.pt ha)

/-! ## The addition -/

/-- The coordinates after an addition's code, which is one of distinct points. -/
structure Ad (A B : Point C) (m : M) : Prop where
  bd : Bd [0, 1, 2, 4] m
  lt : sl m 2 < p
  fl : m.w 72 = 1
  ne : A ≠ B → InvJ C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (add A B)
  eq : A = B ↔ ev C.p m 2 = 0 ∧ ev C.p m 4 = 0
  en : Bd [10, 11] m ∧ InvJ C (ev C.p m 10) (ev C.p m 11) 1 B

theorem maddS_h {h : Fe C} (E : Nat → Fe C) : evs h E (maddS 10 11) 2 = E 2 * (E 10 * (E 2 * E 2) - E 0) ∧ evs h E (maddS 10 11) 4 = E 1 - E 11 * (E 2 * (E 2 * E 2)) := by
  simp only [evs, maddS, upd, evS, Nat.reduceEqDiff, ite_true, ite_false, and_self]

theorem madd_D (H : Crv C) (hA : onCurve C A = true) (hB : onCurve C B = true) (hA0 : A ≠ .infinity) :
    D (steps (maddS 10 11)) (LS b τ S G Q u v (En A B) j) (LS b τ S G Q u v (Ad A B) j) := by
  refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
  have B0 : Bd [0, 1, 2, 10, 11] m := fun n hn h8 => by
    rcases List.mem_append.mp (show n ∈ [0, 1, 2] ++ [10, 11] from hn) with h | h
    · exact q.a.bd n h h8
    · exact q.bd n h h8
  refine T.mono (steps_lt H.p (half_ok H) (maddS 10 11) h0 B0 (by decide)) fun m' ⟨b1, e1, l1, k1⟩ => ?_
  have k : Kp stepR (blw 60) m m' := k1.mono (fun _ h => h) (wrSs_blw (n := 10) (by decide))
  have s (n : Nat) (hn : 10 ≤ n) : sl m' n = sl m n := sl_w (by omega) fun i h1 _ => k.w i (by simp only [blw]; omega)
  have hZ : ev C.p m 2 ≠ 0 := fun h => hA0 (((q.a.pt hA0).z_zero_iff H.law).mp h)
  obtain ⟨e2, e4⟩ := maddS_h (h := hf C) (ev C.p m)
  refine ⟨⟨fun n hn => b1 n ((by decide : ∀ n ∈ [0, 1, 2, 4], n ∈ outV [0, 1, 2, 10, 11] (maddS 10 11)) n hn), l1 2 (by decide), (k.w 72 (by simp [blw])).trans (q.a.fl.trans (fl_ne hA0)), fun hne => ?_, ?_,
    q.bd.w fun n hn _ => s n ((by decide : ∀ n ∈ [10, 11], 10 ≤ n) n hn), by rw [ev_w (s 10 (by decide)), ev_w (s 11 (by decide))]; exact q.e⟩, (k.mono (fun _ h => h) fun i h => Nat.lt_trans h (by decide)).kv _⟩
  · cases B with
    | infinity => exact absurd ((q.e.z_zero_iff H.law).mpr rfl) H.law.one_ne_zero
    | affine x y =>
      obtain ⟨ex, ey⟩ := q.e.affine_coords H.law
      obtain rfl : x = ev C.p m 10 := by rw [ex]; grind
      obtain rfl : y = ev C.p m 11 := by rw [ey]; grind
      have := (q.a.pt hA0).madd H.law H.am3 hA hB hZ hne
      rw [← maddS_ev (h := hf C)] at this
      rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide)]
      exact this
  · rw [e1 2 (by decide), e1 4 (by decide), e2, e4]
    cases B with
    | infinity => exact absurd ((q.e.z_zero_iff H.law).mpr rfl) H.law.one_ne_zero
    | affine x y =>
    cases A with
    | infinity => exact absurd rfl hA0
    | affine x' y' =>
      obtain ⟨ex, ey⟩ := q.e.affine_coords H.law
      obtain ⟨fx, fy⟩ := (q.a.pt hA0).affine_coords H.law
      rw [ex, ey, fx, fy]
      generalize ev C.p m 2 = Z at *
      constructor
      · intro h
        cases h
        constructor <;> grind
      · intro ⟨h1, h2⟩
        have z2 := H.law.mul_ne_zero hZ hZ
        have h1 : x - x' = 0 := Classical.byContradiction fun h => H.law.mul_ne_zero hZ (H.law.mul_ne_zero h z2) (by grind)
        have h2 : y' - y = 0 := Classical.byContradiction fun h => H.law.mul_ne_zero h (H.law.mul_ne_zero hZ z2) (by grind)
        rw [show x = x' by grind, show y = y' by grind]

theorem ors_ok : ∀ (rs : List Reg) {m : M}, .x1 ∉ rs → T b (.block (rs.map fun r => .logic .orr .x .x1 .x1 r)) m fun m' => (m'.g .x1 = 0 ↔ m.g .x1 = 0 ∧ rv m.g rs = 0) ∧ Kp [.x1] nW m m'
  | [], m, _ => T.nil ⟨by simp only [rv, and_true], Kp.refl _ _ _⟩
  | r :: rs, m, h => by
    have o : m.g .x1 ||| m.g r = 0 ↔ m.g .x1 = 0 ∧ m.g r = 0 := BitVec.or_eq_zero_iff
    refine T.cons (m' := m.set .x1 (m.g .x1 ||| m.g r)) rfl (T.mono (ors_ok rs fun hr => h (List.mem_cons_of_mem _ hr)) fun m' ⟨e, k⟩ => ⟨e.trans ?_, (kp_set m .x1 (m.g .x1 ||| m.g r)).trans k (fun _ h => h) fun _ h => h⟩)
    rw [rv, rv_congr (g := m.g) (g' := (m.set .x1 (m.g .x1 ||| m.g r)).g) fun q hq => ite_eq_right fun (e : q = .x1) => h (e ▸ List.mem_cons_of_mem _ hq), show (m.set .x1 (m.g .x1 ||| m.g r)).g .x1 = m.g .x1 ||| m.g r from rfl,
      o, and_assoc, show m.g r = 0 ↔ (m.g r).toNat = 0 from BitVec.toNat_inj.symm]
    exact and_congr_right fun _ => by omega

/-- Whether a number is zero. -/
theorem zero_ok {m : M} (h0 : m.g .x0 = b) {n : Nat} (hn : n < 85) (h8 : n ≠ 8) : T b (.block (zero n)) m fun m' => (m'.g .x1 = 0 ↔ sl m n = 0) ∧ Kp stepR nW m m' := by
  unfold zero
  rw [List.append_assoc]
  refine T.app (T.mono (T.keep (W := PA :: tl) (P := fun g => rv g tl = sl m n) ?_ fun s hs hm => ?_) fun m1 ⟨e1, k1⟩ => T.cons rfl (T.mono (ors_ok tl (by decide)) fun m2 ⟨e2, k2⟩ => ⟨e2.trans ?_, ?_⟩))
  · simp only [lod, ld2, at_, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · subst hm
    rw [sl6 _ h8]
    exact WP.mono (lods_ok hs h0 tl hn) fun t ⟨e, k⟩ => ⟨(regsVal_rv t tl).symm.trans e, k⟩
  · rw [← e1]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · exact ((k1.mono (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => h

/-- The low word of slot `n`, and zeros. -/
theorem small_ok {m : M} (h0 : m.g .x0 = b) {n : Nat} (hn : n < 85) (h8 : n ≠ 8) (x : BitVec 16) :
    T b (.block (small n x)) m fun m' => sl m' n = x.toNat ∧ Kp stepR (fun i => 6 * n ≤ i ∧ i < 6 * n + 6) m m' := by
  obtain ⟨m1, hm⟩ : ∃ m1 : M, ((m.set .x1 (x.setWidth 64)).set .x2 0).set PO (m.g .x0 + BitVec.ofNat 64 (48 * n)) = m1 := ⟨_, rfl⟩
  have g : m1.g PO = b + BitVec.ofNat 64 (8 * (6 * n)) := by
    rw [← hm, show 8 * (6 * n) = 48 * n by omega, ← h0]; rfl
  have k1 : Kp stepR nW m m1 := by
    rw [← hm]; exact (((kp_set m .x1 _).mono (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h
  have g1 : m1.g .x1 = x.setWidth 64 ∧ m1.g .x2 = 0 := by rw [← hm]; exact ⟨rfl, rfl⟩
  refine T.cons rfl (T.cons rfl (T.cons (m' := m1) (by simp only [at_, VG.Proof.Fe58.AArch64.ex, show 48 * n < 4096 by omega, ite_true]; exact congrArg some hm) ?_))
  clear hm
  refine T.mono (st2_ok (u := 6 * n) (k := 0) (o := 0) [.x1, .x2, .x2, .x2, .x2, .x2] (by decide) g rfl (by simp only [List.length_cons, List.length_nil]; omega) (by decide)) fun m2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide) fun _ h => absurd h id).trans k2 (by simp) fun _ h => h⟩
  rw [sl6 _ h8]
  refine e2.trans ?_
  simp only [rv, g1.1, g1.2]
  show (x.setWidth 64).toNat + 0 = _
  rw [BitVec.toNat_setWidth, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem flag_ok {m : M} (h0 : m.g .x0 = b) (x : BitVec 16) : T b (.block (flag x)) m fun m' => m'.w 72 = x.setWidth 64 ∧ Kp stepR (fun i => i = 72) m m' := by
  have g : (m.set .x1 (x.setWidth 64)).g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [BitVec.add_zero]; exact h0
  refine T.cons rfl (T.cons (m' := (m.set .x1 (x.setWidth 64)).put 72 (x.setWidth 64)) ?_ (T.nil ⟨by simp only [M.put, ite_true], fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), rfl, fun i hi => ite_eq_right hi⟩))
  simp only [VG.Proof.Fe58.AArch64.ex, VG.Proof.Fe58.AArch64.ix_at g 72 (o := FL) rfl (by decide)]
  rfl

theorem first_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) (e : Bd [10, 11] m ∧ InvJ C (ev C.p m 10) (ev C.p m 11) 1 B) : T b (.block first) m fun m' => Acc B m' ∧ Kp stepR (fun i => i < 18 ∨ i = 72) m m' := by
  unfold first
  simp only [List.append_assoc]
  rw [← List.append_assoc (lod tl 10), ← List.append_assoc (lod tl 11)]
  refine T.app (T.mono (cp_ok h0 (n := 10) (o := 0) (by decide) (by decide)) fun m1 ⟨s1, k1⟩ => ?_)
  refine T.app (T.mono (cp_ok ((k1.g _ (by decide)).trans h0) (n := 11) (o := 1) (by decide) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have k2' := (k1.mono (W' := fun i => i < 18 ∨ i = 72) (fun _ h => h) fun i h => by omega).trans k2 (fun _ h => h) fun i h => by omega
  refine T.app (T.mono (small_ok ((k2'.g _ (by decide)).trans h0) (n := 2) (by decide) (by decide) 1) fun m3 ⟨s3, k3⟩ => ?_)
  have k3' := k2'.trans k3 (fun _ h => h) fun i h => by omega
  refine T.mono (flag_ok ((k3'.g _ (by decide)).trans h0) 1) fun m4 ⟨s4, k4⟩ => ?_
  have k4' := k3'.trans k4 (fun _ h => h) fun i h => by omega
  have t0 : sl m4 0 = sl m 10 := (sl_w (by decide) fun i h1 h2 => k4.w i (by omega)).trans ((sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans ((sl_w (by decide) fun i h1 h2 => k2.w i (by omega)).trans s1))
  have t1 : sl m4 1 = sl m 11 := (sl_w (by decide) fun i h1 h2 => k4.w i (by omega)).trans ((sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans (s2.trans (sl_w (by decide) fun i h1 h2 => k1.w i (by omega))))
  have t2 : sl m4 2 = 1 := (sl_w (by decide) fun i h1 h2 => k4.w i (by omega)).trans s3
  have hB : B ≠ .infinity := fun h => H.law.one_ne_zero ((e.2.z_zero_iff H.law).mpr h)
  refine ⟨⟨fun n hn h8 => ?_, s4.trans (fl_ne hB).symm, fun _ => ?_⟩, k4'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · rw [t0]; exact e.1 10 (by decide) (by decide)
    · rw [t1]; exact e.1 11 (by decide) (by decide)
    · rw [t2]; decide +kernel
  · rw [ev_w t0, ev_w t1, show ev C.p m4 2 = 1 from congrArg (Fin.ofNat C.p) t2]; exact e.2

/-- The state after the code that tests whether slot `n` is zero. -/
theorem zero_D {P : M → Prop} {n : Nat} {z : Bool} (hn : n < 85) (h8 : n ≠ 8) (ht : CT [.x0] (.block (zero n))) (hz : ∀ m, P m → decide (sl m n = 0) = z)
    (hk : ∀ m m', Kp stepR nW m m' → P m → P m') : D (.block (zero n)) (LS b τ S G Q u v P j) (LS b τ S G Q u v (fun m => P m ∧ (m.g .x1 != 0) = !z) j) := by
  refine D.t (rs := [.x0]) ht (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => T.mono (zero_ok h0 hn h8) fun m' ⟨e, k⟩ => ⟨⟨hk m m' k q, ?_⟩, (k.mono (fun _ h => h) fun _ h => absurd h id).kv _⟩
  rw [← hz m q, Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_congr e

theorem ev0 (H : Crv C) {m : M} {n : Nat} (h : sl m n < p) : sl m n = 0 ↔ ev C.p m n = 0 := by
  rw [ev, Fin.ext_iff]
  show _ ↔ sl m n % C.p = 0 % C.p
  rw [H.p, Nat.mod_eq_of_lt h, Nat.zero_mod]

theorem Ad.k {m m' : M} (h : Ad A B m) (k : Kp stepR (fun i => 30 ≤ i ∧ i < 36) m m') : Ad A B m' := by
  have s (n : Nat) (h5 : n ≠ 5) (h8 : n ≠ 8) : sl m' n = sl m n := sl_w h8 fun i _ _ => k.w i (by omega)
  refine ⟨h.bd.w fun n hn h8 => s n ((by decide : ∀ n ∈ [0, 1, 2, 4], n ≠ 5) n hn) h8, by rw [s 2 (by decide) (by decide)]; exact h.lt, (k.w 72 (by decide)).trans h.fl, fun hn => ?_, ?_,
    h.en.1.w fun n hn h8 => s n ((by decide : ∀ n ∈ [10, 11], n ≠ 5) n hn) h8, ?_⟩
  · rw [ev_w (s 0 (by decide) (by decide)), ev_w (s 1 (by decide) (by decide)), ev_w (s 2 (by decide) (by decide))]; exact h.ne hn
  · rw [ev_w (s 2 (by decide) (by decide)), ev_w (s 4 (by decide) (by decide))]; exact h.eq
  · rw [ev_w (s 10 (by decide) (by decide)), ev_w (s 11 (by decide) (by decide))]; exact h.en.2

theorem add_D (H : Crv C) (hA : onCurve C A = true) (hB : onCurve C B = true) : D addE (LS b τ S G Q u v (En A B) j) (LS b τ S G Q u v (Acc (add A B)) j) := by
  have hl : D (.block [.ldr .x .x1 .x0 FL]) (LS b τ S G Q u v (En A B) j) (LS b τ S G Q u v (fun m => En A B m ∧ m.g .x1 = fl A) j) := by
    refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
    have g : m.g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [BitVec.add_zero]; exact h0
    refine T.cons (m' := m.set .x1 (m.w 72)) (by simp only [VG.Proof.Fe58.AArch64.ex, VG.Proof.Fe58.AArch64.ix_at g 72 (o := FL) rfl (by decide)]; rfl) (T.nil ⟨⟨⟨q.a.k ((kp_set _ _ _).kv []) fun _ h => absurd h id, q.bd, q.e⟩, q.a.fl⟩, ((kp_set _ _ _).mono (by decide) fun _ h => absurd h id).kv _⟩)
  refine hl.seq ?_
  by_cases hA0 : A = .infinity
  · subst hA0
    refine D.ite (b := false) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some (by rw [show s.gpr .x1 = _ from hs.x.2]; rfl))) ?_
    rw [infinity_add']
    exact D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => T.mono (first_ok H h0 ⟨q.1.bd, q.1.e⟩) fun m' ⟨a, k⟩ => ⟨a, (k.mono (fun _ h => h) fun i h => by simp only [blw]; omega).kv _⟩
  refine D.ite (b := true) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some (by rw [show s.gpr .x1 = _ from hs.x.2, fl_ne hA0]; rfl))) ?_
  refine ((madd_D H hA hB hA0).mono (fun _ _ h => ⟨h.o, h.fr, h.sy, h.l, h.x.1⟩) fun _ _ h => h).seq ?_
  have e2 (m : M) (q : Ad A B m) : sl m 2 = 0 ↔ add A B = .infinity ∨ A = B := by
    refine (ev0 H q.lt).trans ?_
    by_cases h : A = B
    · exact ⟨fun _ => .inr h, fun _ => (q.eq.mp h).1⟩
    · exact ((q.ne h).z_zero_iff H.law).trans ⟨.inl, fun h' => h'.resolve_right h⟩
  by_cases h2 : add A B = .infinity ∨ A = B
  · refine (zero_D (P := Ad A B) (n := 2) (z := true) (by decide) (by decide) (ct [.x0]) (fun m q => decide_eq_true ((e2 m q).mpr h2)) fun m m' k q => q.k (k.mono (fun _ h => h) fun _ h => absurd h id)).seq ?_
    refine D.ite (b := false) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some hs.x.2)) ?_
    refine D.seq (J := LS b τ S G Q u v (fun m => Ad A B m ∧ sl m 5 < p ∧ (ev C.p m 5 = 0 ↔ A = B)) j) ?_ ?_
    · refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
      refine T.mono (one_step H (s := ⟨.sqr, 5, 4, 0⟩) (V := [0, 1, 2, 4]) h0 q.1.bd (by decide) (.inr rfl)) fun m' ⟨l5, e5, k5⟩ => ?_
      have k5 : Kp stepR (fun i => 30 ≤ i ∧ i < 36) m m' := k5
      refine ⟨⟨q.1.k k5, l5, ?_⟩, (k5.mono (fun _ h => h) fun i h => by simp only [blw]; omega).kv _⟩
      have e0 : ev C.p m 2 = 0 := (ev0 H q.1.lt).mp ((e2 m q.1).mpr h2)
      rw [show ev C.p m' 5 = _ from e5, q.1.eq]
      show ev C.p m 4 * ev C.p m 4 = 0 ↔ _
      exact ⟨fun h => ⟨e0, Classical.byContradiction fun hn => H.law.mul_ne_zero hn hn h⟩, fun h => by rw [h.2]; grind⟩
    have k5 (m m' : M) (k : Kp stepR nW m m') (q : Ad A B m ∧ sl m 5 < p ∧ (ev C.p m 5 = 0 ↔ A = B)) : Ad A B m' ∧ sl m' 5 < p ∧ (ev C.p m' 5 = 0 ↔ A = B) := by
      have s : sl m' 5 = sl m 5 := sl_w (by decide) fun i _ _ => k.w i id
      exact ⟨q.1.k (k.mono (fun _ h => h) fun _ h => absurd h id), by rw [s]; exact q.2.1, by rw [ev_w s]; exact q.2.2⟩
    by_cases hAB : A = B
    · refine (zero_D (n := 5) (z := true) (by decide) (by decide) (ct [.x0]) (fun m q => decide_eq_true ((ev0 H q.2.1).mpr (q.2.2.mpr hAB))) k5).seq ?_
      refine D.ite (b := false) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some hs.x.2)) ?_
      refine D.seq (J := LS b τ S G Q u v (Acc B) j) (D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => T.mono (first_ok H h0 q.1.1.en) fun m' ⟨a, k⟩ => ⟨a, (k.mono (fun _ h => h) fun i h => by simp only [blw]; omega).kv _⟩) ?_
      rw [hAB]
      exact dbl_D H hB
    · refine (zero_D (n := 5) (z := false) (by decide) (by decide) (ct [.x0]) (fun m q => decide_eq_false fun h => hAB (q.2.2.mp ((ev0 H q.2.1).mp h))) k5).seq ?_
      refine D.ite (b := true) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some hs.x.2)) ?_
      refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => T.mono (flag_ok h0 0) fun m' ⟨e, k⟩ => ⟨⟨?_, ?_, fun h => absurd (h2.resolve_right hAB) h⟩, (k.mono (fun _ h => h) fun i h => by simp only [blw]; omega).kv _⟩
      · exact fun n hn h8 => by
          rw [sl_w h8 fun i _ _ => k.w i (by have := (by decide : ∀ n ∈ [0, 1, 2], n < 3) n hn; omega)]
          exact q.1.1.bd n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ [0, 1, 2, 4]) n hn) h8
      · rw [e, h2.resolve_right hAB]; rfl
  · refine (zero_D (P := Ad A B) (n := 2) (z := false) (by decide) (by decide) (ct [.x0]) (fun m q => decide_eq_false fun h => h2 ((e2 m q).mp h)) fun m m' k q => q.k (k.mono (fun _ h => h) fun _ h => absurd h id)).seq ?_
    refine D.ite (b := true) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some hs.x.2)) ?_
    have h2 := not_or.mp h2
    refine D.nil fun _ _ h => ⟨h.o, h.fr, h.sy, h.l, fun n hn => h.x.1.bd n ((by decide : ∀ n ∈ [0, 1, 2], n ∈ [0, 1, 2, 4]) n hn), h.x.1.fl.trans (fl_ne h2.1).symm, fun _ => h.x.1.ne h2.2⟩

/-! ## A digit -/

/-- A public byte outside the area. -/
theorem Dig.at {s₀ s : State} {a : Nat → Addr} {n i : Nat} {f : Nat → BitVec 8} (h : Dig b a n f s₀) (k : Fr b s₀ s) (hi : i < n) : InRegions (s.rd ++ s.wr) (a i) 1 ∧ s.mem (a i) = f i := by
  obtain ⟨h1, h2, h3⟩ := h i hi
  exact ⟨by rw [k.rd, k.wr]; exact h1, (k.mem _ fun w hw => List.mem_singleton.mp hw ▸ .inr (by show 0 + 4096 ≤ _; omega)).trans h3⟩

abbrev Bt (A : Point C) (x y : Nat) (m : M) : Prop := Acc A m ∧ m.g .x1 = BitVec.ofNat 64 x ∧ m.g .x2 = BitVec.ofNat 64 y
abbrev Ct (A : Point C) (j : Nat) (m : M) : Prop := Acc A m ∧ m.g T0 = BitVec.ofNat 64 j

/-- The bytes of a digit. -/
theorem byte_D {l : List Instr} {a a' : Addr} {o : Nat} (ho : o < 4096) (ht : CT [.x0, T0] (.block (l ++ ([.ldrb .x1 .x3 0, .ldrb .x2 .x3 o] : List Instr)))) {x y : BitVec 8}
    (hl : ∀ m : M, m.g .x0 = b → m.g T0 = BitVec.ofNat 64 (j + 1) → T b (.block l) m fun m' => m'.g .x3 = a ∧ Kp [.x3] nW m m') (ha : a + BitVec.ofNat 64 o = a')
    (h : ∀ s₀ s, Jo b τ S G u v s₀ → Fr b s₀ s → (InRegions (s.rd ++ s.wr) a 1 ∧ s.mem a = x) ∧ InRegions (s.rd ++ s.wr) a' 1 ∧ s.mem a' = y) :
    D (.block (l ++ ([.ldrb .x1 .x3 0, .ldrb .x2 .x3 o] : List Instr))) (LS b τ S G Q u v (Ct A (j + 1)) (j + 1)) (LS b τ S G Q u v (Bt A x.toNat y.toNat) (j + 1)) := by
  refine D.st ht (fun r => if r = .x0 then b else BitVec.ofNat 64 (j + 1)) (fun m h0 hc r hr => ?_) fun s₀ s hs ha' => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h0
    · exact hc.2
  rw [WP.block_append_iff]
  refine WP.mono (hl _ hs.l.x0 hs.x.2 s ha' rfl) fun s1 ⟨⟨g1, k1⟩, f1⟩ => ?_
  have g1 : s1.gpr .x3 = a := g1
  obtain ⟨⟨r1, v1⟩, r2, -⟩ := h s₀ s1 hs.o (hs.fr.trans f1)
  obtain ⟨s2, x2, l2, f2⟩ := ldrb_ok (b := b) (s := s1) (t := .x1) (n := .x3) (o := 0) (a := a) (by decide) (by rw [g1]; exact BitVec.add_zero a) r1
  have v2 := (h s₀ s2 hs.o ((hs.fr.trans f1).trans f2)).2.2
  obtain ⟨s3, x3, l3, f3⟩ := ldrb_ok (b := b) (s := s2) (t := .x2) (n := .x3) (o := o) (a := a') ho (by
    rw [show s2.gpr .x3 = a from (congrFun (congrArg M.g l2) .x3).trans g1]; exact ha) (by rw [f2.rd, f2.wr]; exact r2)
  refine WP.block_cons_iff.mpr ⟨_, x2, WP.block_cons_iff.mpr ⟨_, x3, WP.block_nil ⟨?_, (f1.trans f2).trans f3⟩⟩⟩
  rw [l3, l2, v1, v2]
  have k : Kp stepR nW (look b s) (((look b s1).set .x1 (BitVec.ofNat 64 x.toNat)).set .x2 (BitVec.ofNat 64 y.toNat)) :=
    ((k1.mono (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h
  exact ⟨⟨hs.x.1.k (k.kv []) fun _ h => absurd h id, rfl, rfl⟩, (k.mono (fun _ h => h) fun _ h => absurd h id).kv _⟩

/-! ### Its entry -/

theorem mag_bv : ∀ y < 256, y % 2 = 1 → ∀ n : Bool,
    ((BitVec.ofNat 64 y >>> 1 ^^^ (0#64 - if n then 1#64 else 0)) &&& 127#64) * 96#64 = BitVec.ofNat 64 (96 * ((if n then 256 - y else y) / 2)) := by decide +kernel

theorem sgn7 : ∀ y < 256, BitVec.ofNat 64 y >>> 7 = if decide (128 ≤ y) then 1#64 else 0 := by decide +kernel

theorem mag_ok {m : M} {y z : Nat} (hy : y < 256 ∧ y % 2 = 1) (hz : z < 256) {n : Bool} (hn : decide (128 ≤ z) = n) (h1 : m.g .x1 = BitVec.ofNat 64 y) (h2 : m.g .x2 = BitVec.ofNat 64 z) :
    T b (.block mag) m fun m' => m'.g .x1 = BitVec.ofNat 64 (96 * ((if n then 256 - y else y) / 2)) ∧ m'.g .x3 = (if n then 1#64 else 0) ∧ Kp [.x1, .x2, .x3] nW m m' := by
  have e2 := sgn7 z hz
  rw [← h2, hn] at e2
  refine T.run rfl ⟨?_, e2, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · rw [← mag_bv y hy.1 hy.2 n, ← e2, ← h1]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

abbrev eR : List Reg := [PO, PA, .x1, .x2] ++ tl ++ th
abbrev eW : Nat → Prop := fun i => 60 ≤ i ∧ i < 72

/-- Entry `i` of `P`'s table in slots 10 and 11. -/
structure Et (P : Point C) (i : Nat) (m m' : M) : Prop where
  x : sl m' 10 ≤ p
  y : sl m' 11 ≤ p
  e : InvJ C (ev C.p m' 10) (ev C.p m' 11) 1 (mul (2 * i + 1) P)
  k : Kp eR eW m m'

theorem entry_ok {s : State} {q : Addr} (ha : Ar b s) (h0 : (look b s).g .x0 = b) (hp : Ptr s PA q 96) :
    WP isa (.block entry) s fun t => (sl (look b t) 10 = wordsVal s.mem q 0 6 ∧ sl (look b t) 11 = wordsVal s.mem q 48 6 ∧ Kp eR eW (look b s) (look b t)) ∧ Fr b s t := by
  unfold entry
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (keep_kp (b := b) (W := eR) (P := fun g => rv g tl = wordsVal s.mem q 0 6 ∧ rv g th = wordsVal s.mem q 48 6) ?_ ?_) fun s1 ⟨⟨⟨e1, e2⟩, k1⟩, f1⟩ => ?_
  · simp only [ld2, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · rw [WP.block_append_iff]
    refine WP.mono (ld2_ok tl (by decide) hp (by decide) rfl (by decide) (by decide) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
    refine WP.mono (ld2_ok th (by decide) (hp.of_keeps k1 (by decide)) (by decide) rfl (by decide) (by decide) (by decide)) fun s2 ⟨e2, k2⟩ => ⟨⟨?_, ?_⟩, (k1.mono (by decide)).trans (k2.mono (by decide))⟩
    · rw [← regsVal_rv, regsVal_keep k2 (by decide)]; exact e1
    · rw [← regsVal_rv]; rw [k1.mem] at e2; exact e2
  · have st : T b (.block (sto tl 10 ++ sto th 11)) (look b s1) fun m' => sl m' 10 = wordsVal s.mem q 0 6 ∧ sl m' 11 = wordsVal s.mem q 48 6 ∧ Kp eR eW (look b s) m' := by
      have x1 := (k1.g .x0 (by decide)).trans h0
      refine T.app (T.mono (sto_ok x1 tl (n := 10) (by decide)) fun m2 ⟨s2, k2⟩ => T.mono (sto_ok ((k2.g _ (by decide)).trans x1) th (n := 11) (by decide)) fun m3 ⟨s3, k3⟩ => ⟨?_, ?_, ?_⟩)
      · rw [← e1, ← s2, sl6 _ (by decide)]; exact wv_congr fun i h1 h2 => k3.w i (by omega)
      · rw [← e2, sl6 _ (by decide)]; exact s3.trans (rv_congr fun r hr => k2.g r ((by decide : ∀ r ∈ th, r ∉ [PO]) r hr))
      · exact ((k1.mono (W' := eW) (fun _ h => h) fun _ h => absurd h id).trans k2 (by decide) fun i h => by omega).trans k3 (by decide) fun i h => by omega
    exact WP.mono (st s1 (ha.of f1) rfl) fun t ⟨q, f2⟩ => ⟨q, f1.trans f2⟩

theorem entQ_ok {P : Point C} {s : State} (ha : Ar b s) (h0 : (look b s).g .x0 = b) (t : Tb P (look b s)) {i : Nat} (hi : i < 8) (h : (look b s).g .x1 = BitVec.ofNat 64 (96 * i)) :
    WP isa (.block entQ) s fun t => Et P i (look b s) (look b t) ∧ Fr b s t := by
  unfold entQ
  have h1 : T b (.block ([.add .x PA .x0 .x1, .addImm .x PA PA 1536] : List Instr)) (look b s) fun m' => m'.g PA = b + BitVec.ofNat 64 (8 * (6 * (32 + 2 * i))) ∧ Kp [PA] nW (look b s) m' := by
    refine T.run rfl ⟨?_, kp_set2 ..⟩
    show (look b s).g .x0 + (look b s).g .x1 + 1536#64 = _
    rw [h0, h, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (b + BitVec.ofNat 64 ·) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (h1 s ha rfl) fun s1 ⟨⟨g1, k1⟩, f1⟩ => WP.mono (entry_ok (ha.of f1) ((k1.g _ (by decide)).trans h0) (ptr_at (n := 96) (ha.of f1) g1 (by omega))) fun t' ⟨⟨e1, e2, k2⟩, f2⟩ => ⟨?_, f1.trans f2⟩
  rw [words_wv rfl 6 0 rfl (by omega)] at e1
  rw [words_wv rfl 6 48 rfl (by omega)] at e2
  have w1 : (look b s1).w = (look b s).w := funext fun i => k1.w i id
  rw [w1] at e1 e2
  have e1 : sl (look b t') 10 = sl (look b s) (32 + 2 * i) := e1.trans (sl6 _ (by omega)).symm
  have e2 : sl (look b t') 11 = sl (look b s) (33 + 2 * i) := e2.trans ((sl6 _ (by omega)).trans (by congr 1; omega)).symm
  have bd (n : Nat) (h1 : 32 ≤ n) (h2 : n < 48) : sl (look b s) n ≤ p := t.bd n (tV_mem n h2 (by omega) (.inr h1)) (by omega)
  refine ⟨by rw [e1]; exact bd _ (by omega) (by omega), by rw [e2]; exact bd _ (by omega) (by omega), by rw [ev_w e1, ev_w e2]; exact t.e i hi, ?_⟩
  exact (k1.mono (by decide) fun _ h => absurd h id).trans k2 (fun _ h => h) fun _ h => h

theorem entG_ok {s₀ s : State} (g : Gen b τ G s₀) (f : Fr b s₀ s) (e : s.syms = s₀.syms) (ha : Ar b s) (h0 : (look b s).g .x0 = b) {i : Nat} (hi : i < 128)
    (h : (look b s).g .x1 = BitVec.ofNat 64 (96 * i)) : WP isa (.block entG) s fun t => Et G i (look b s) (look b t) ∧ Fr b s t := by
  unfold entG
  rw [WP.block_append_iff]
  have hp : WP isa (.block [.adrSym .x2 "VG_P384_GTAB", .add .x PA .x2 .x1]) s fun t => (t.gpr PA = τ + BitVec.ofNat 64 (96 * i) ∧ Kp [.x2, PA] nW (look b s) (look b t)) ∧ Fr b s t := by
    refine WP.block_cons_iff.mpr ⟨_, exec_adrSym, ?_⟩
    have f2 : Fr b s (s.write .x .x2 (s.syms "VG_P384_GTAB")) := ⟨rfl, rfl, rfl, Weierstrass.Unch.refl _ _ _⟩
    have h2 : T b (.block [.add .x PA .x2 .x1]) (look b (s.write .x .x2 (s.syms "VG_P384_GTAB"))) fun m' => m'.g PA = τ + BitVec.ofNat 64 (96 * i) ∧ Kp [.x2, PA] nW (look b s) m' := by
      refine T.run rfl ⟨?_, ?_⟩
      · rw [look_set, e, g.sym, ← h]; rfl
      · rw [look_set]; exact ((kp_set _ _ _).mono (by decide) fun _ h => h).trans (kp_set _ _ _) (by decide) fun _ h => h
    exact WP.mono (h2 _ (ha.of f2) rfl) fun t ⟨q, f3⟩ => ⟨q, f2.trans f3⟩
  refine WP.mono hp fun s1 ⟨⟨g1, k1⟩, f1⟩ => ?_
  have f' := f.trans f1
  have pt : Ptr s1 PA (τ + BitVec.ofNat 64 (96 * i)) 96 := ⟨g1, fun d hd => by rw [f'.rd, f'.wr]; exact g.rd i hi d hd, by decide⟩
  refine WP.mono (entry_ok (ha.of f1) ((k1.g _ (by decide)).trans h0) pt) fun t' ⟨⟨e1, e2, k2⟩, f2⟩ => ⟨?_, f1.trans f2⟩
  have mv (d : Nat) (hd : d + 48 ≤ 96) : wordsVal s1.mem (τ + BitVec.ofNat 64 (96 * i)) d 6 = wordsVal s₀.mem (τ + BitVec.ofNat 64 (96 * i)) d 6 := by
    have w (d : Nat) (hd : d + 8 ≤ 96) : word s1.mem (τ + BitVec.ofNat 64 (96 * i)) d = word s₀.mem (τ + BitVec.ofNat 64 (96 * i)) d :=
      Mem.readW_congr fun c hc => f'.mem _ fun w hw => List.mem_singleton.mp hw ▸ .inr (by
        have := g.out (96 * i + d + c) (by omega)
        rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
        show 0 + 4096 ≤ _
        omega)
    simp (disch := omega) only [wordsVal, w]
  rw [mv 0 (by decide)] at e1
  rw [mv 48 (by decide)] at e2
  obtain ⟨b1, b2, q⟩ := g.e i hi
  refine ⟨by rw [e1]; exact b1, by rw [e2]; exact b2, ?_, (k1.mono (by decide) fun _ h => absurd h id).trans k2 (fun _ h => h) fun _ h => h⟩
  rw [ev, ev, e1, e2]; exact q

/-- A digit that isn't zero, from its low byte. -/
theorem dig_y {w k j : Nat} (hw : w = 5 ∨ w = 9) (h : FastNaf.magnitude w k j ≠ 0) : ∃ i, ((FastNaf.byte w k j).toNat < 256 ∧ (FastNaf.byte w k j).toNat % 2 = 1) ∧
    (if FastNaf.negative w k j then 256 - (FastNaf.byte w k j).toNat else (FastNaf.byte w k j).toNat) / 2 = i ∧ i < 2 ^ (w - 2) ∧ FastNaf.magnitude w k j = 2 * i + 1 := by
  have e1 := FastNaf.byte_toNat w k j
  have o := (FastNaf.magnitude_odd_or_zero w k j).resolve_left h
  have l : FastNaf.magnitude w k j < 2 ^ (w - 1) := by
    rcases hw with rfl | rfl
    · have := FastNaf.magnitude_le (.inl rfl : FastNaf.Width 5) k j
      exact Nat.lt_of_le_of_lt this (by decide)
    · have e : FastNaf.magnitude 9 k j = FastNaf9.magnitude k j := rfl
      rw [e]; exact Nat.lt_of_le_of_lt (FastNaf9.magnitude_le k j) (by decide)
  have e2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by rcases hw with rfl | rfl <;> rfl
  have e3 : 2 ^ (w - 1) ≤ 256 := by rcases hw with rfl | rfl <;> decide
  refine ⟨_, ⟨(FastNaf.byte w k j).isLt, ?_⟩, rfl, ?_, ?_⟩ <;> rw [e1] <;> split <;> omega

/-- A digit's point. -/
theorem pick_D (H : Crv C) {P : Point C} {w k : Nat} (hw : w = 5 ∨ w = 9) {z : BitVec 8} {ent : List Instr} (hm : FastNaf.magnitude w k j ≠ 0) (hz : decide (128 ≤ z.toNat) = FastNaf.negative w k j)
    (hE : ∀ s₀ s, Jo b τ S G u v s₀ → Fr b s₀ s → s.syms = s₀.syms → LM b Q (j + 1) (look b s₀) (look b s) → Ar b s → ∀ i < 2 ^ (w - 2), (look b s).g .x1 = BitVec.ofNat 64 (96 * i) →
      WP isa (.block ent) s fun t => Et P i (look b s) (look b t) ∧ Fr b s t)
    (ht : CT [.x0, .x1, .x2] (.block (mag ++ ent ++ negY))) :
    D (.block (mag ++ ent ++ negY)) (LS b τ S G Q u v (Bt A (FastNaf.byte w k j).toNat z.toNat) (j + 1)) (LS b τ S G Q u v (En A (FastNaf.point C P w k j)) (j + 1)) := by
  obtain ⟨i, hy, hi, hi', em⟩ := dig_y hw hm
  refine D.st ht (fun r => if r = .x0 then b else if r = .x1 then BitVec.ofNat 64 (FastNaf.byte w k j).toNat else BitVec.ofNat 64 z.toNat) (fun m h0 hc r hr => ?_) fun s₀ s hs ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h0
    · exact hc.2.1
    · exact hc.2.2
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (mag_ok (b := b) hy z.isLt hz hs.x.2.1 hs.x.2.2 s ha rfl) fun s1 ⟨⟨t1, b1, k1⟩, f1⟩ e1 => ?_
  rw [hi] at t1
  have K1 : Kv stepR [.v31] (blw 78) (look b s) (look b s1) := (k1.mono (by decide) fun _ h => absurd h id).kv _
  rw [WP.block_append_iff]
  refine WP.mono (hE s₀ s1 hs.o (hs.fr.trans f1) (e1.trans hs.sy) (hs.l.k K1) (ha.of f1) i hi' t1) fun s2 ⟨q, f2⟩ => ?_
  have K2 := K1.trans ((q.k.mono (rs' := stepR) (W' := blw 78) (by decide) fun i h => by simp only [blw]; omega).kv [.v31]) (fun _ h => h) (fun _ h => h) fun _ h => h
  have x2 := (K2.g .x0 (by decide)).trans hs.l.x0
  have g2 : (look b s2).g .x3 = if FastNaf.negative w k j then 1#64 else 0 := (q.k.g _ (by decide)).trans b1
  have y2 := q.y
  rw [sl6 _ (by decide)] at y2
  refine WP.mono (negY_ok x2 y2 s2 ((ha.of f1).of f2) rfl) fun t ⟨⟨e3, k3⟩, f3⟩ => ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, (f1.trans f2).trans f3⟩
  · exact ((hs.x.1.k (k1.kv []) fun _ h => absurd h id).k (q.k.kv []) fun i h => by omega).k (k3.kv []) fun i h => by omega
  · have s10 : sl (look b t) 10 = sl (look b s2) 10 := sl_w (by decide) fun i h1 h2 => k3.w i (by omega)
    intro n hn _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [s10]; exact q.x
    · rw [sl6 _ (by decide), show 6 * 11 = 66 from rfl, e3]; split <;> omega
  · have s10 : sl (look b t) 10 = sl (look b s2) 10 := sl_w (by decide) fun i h1 h2 => k3.w i (by omega)
    have s11 : sl (look b t) 11 = if FastNaf.negative w k j then p - sl (look b s2) 11 else sl (look b s2) 11 := by
      rw [sl6 _ (by decide), sl6 _ (by decide), show 6 * 11 = 66 from rfl, e3, g2]
      cases FastNaf.negative w k j <;> rfl
    rw [ev_w s10, show ev C.p (look b t) 11 = Fin.ofNat C.p (sl (look b t) 11) from rfl, s11, FastNaf.point, em]
    have qe := q.e
    cases FastNaf.negative w k j
    · exact qe
    · simp only [ite_true]
      rw [neg_ev H q.y]
      exact qe.negY
  · exact K2.trans ((k3.mono (rs' := stepR) (W' := blw 78) (by decide) fun i h => by simp only [blw]; omega).kv [.v31]) (fun _ h => h) (fun _ h => h) fun _ h => h

theorem digit_D (H : Crv C) {P : Point C} (hA : onCurve C A = true) (hP : onCurve C P = true) {w k : Nat} {z : BitVec 8} {byte ent : List Instr}
    (hb : D (.block byte) (LS b τ S G Q u v (Ct A (j + 1)) (j + 1)) (LS b τ S G Q u v (Bt A (FastNaf.byte w k j).toNat z.toNat) (j + 1)))
    (he : D (.block (mag ++ ent ++ negY)) (LS b τ S G Q u v (Bt A (FastNaf.byte w k j).toNat z.toNat) (j + 1)) (LS b τ S G Q u v (En A (FastNaf.point C P w k j)) (j + 1)) ∨ FastNaf.magnitude w k j = 0) :
    D (digitE byte ent) (LS b τ S G Q u v (Acc A) (j + 1)) (LS b τ S G Q u v (Acc (add A (FastNaf.point C P w k j))) (j + 1)) := by
  have hc : D (.block [.umov .x T0 .v30 0]) (LS b τ S G Q u v (Acc A) (j + 1)) (LS b τ S G Q u v (Ct A (j + 1)) (j + 1)) :=
    D.t (rs := []) (ct []) (fun _ => 0) (fun _ _ _ _ h => absurd h (by simp)) fun m _ l a => T.run rfl ⟨⟨a.k ((kp_set _ _ _).kv []) fun _ h => absurd h id, l⟩, ((kp_set _ _ _).mono (by decide) fun _ h => absurd h id).kv _⟩
  refine hc.seq (hb.seq (D.ite (b := decide (FastNaf.magnitude w k j ≠ 0)) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some ?_)) ?_))
  · have e : s.gpr .x1 = BitVec.ofNat 64 (FastNaf.byte w k j).toNat := hs.x.2.1
    have hy := (FastNaf.byte w k j).isLt
    have z := FastNaf.byte_zero_iff w k j
    rw [← BitVec.toNat_inj] at z
    rw [e, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))]
    exact not_congr z
  by_cases hm : FastNaf.magnitude w k j = 0
  · have e0 : add A (FastNaf.point C P w k j) = A := by
      have hi : mul 0 P = .infinity := by rw [mul]; rfl
      rw [FastNaf.point, hm, hi, show (if FastNaf.negative w k j then negPt .infinity else .infinity : Point C) = .infinity by split <;> rfl, add_infinity]
    rw [e0]
    simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact D.nil fun _ _ h => ⟨h.o, h.fr, h.sy, h.l, h.x.1⟩
  · simp only [hm, ne_eq, not_false_eq_true, decide_true, ite_true]
    exact (he.resolve_right hm).seq (add_D H hA (FastNaf.onCurve_point H.law hP w k j))

/-! ## A digit of each scalar -/

theorem wbyte_lo (k j : Nat) : FastNaf.wbyte k (2 * j) = FastNaf.byte 9 k j := by
  have e1 : (FastNaf.word k j).toNat = if FastNaf.negative 9 k j then 65536 - FastNaf.magnitude 9 k j else FastNaf.magnitude 9 k j := FastNaf9.word_toNat k j
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  have h0 := FastNaf.negative_magnitude_pos 9 k j
  apply BitVec.eq_of_toNat_eq
  rw [FastNaf.byte_toNat, FastNaf.wbyte, Nat.mul_div_cancel_left j (by decide), Nat.mul_mod_right, BitVec.extractLsb'_toNat, e1]
  cases hn : FastNaf.negative 9 k j
  · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.shiftRight_zero]; omega
  · have := h0 hn
    simp only [ite_true, Nat.mul_zero, Nat.shiftRight_zero]; omega

theorem wbyte_hi (k j : Nat) : decide (128 ≤ (FastNaf.wbyte k (2 * j + 1)).toNat) = FastNaf.negative 9 k j := by
  have e1 : (FastNaf.word k j).toNat = if FastNaf.negative 9 k j then 65536 - FastNaf.magnitude 9 k j else FastNaf.magnitude 9 k j := FastNaf9.word_toNat k j
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  have h0 := FastNaf.negative_magnitude_pos 9 k j
  rw [FastNaf.wbyte, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, BitVec.extractLsb'_toNat, e1, Nat.shiftRight_eq_div_pow]
  cases hn : FastNaf.negative 9 k j
  · simp only [Bool.false_eq_true, ite_false]; exact decide_eq_false (by omega)
  · have := h0 hn
    simp only [ite_true]; exact decide_eq_true (by omega)

theorem byteQ_D (hj : j < 385) : D (.block byteQ) (LS b τ S G Q u v (Ct A (j + 1)) (j + 1)) (LS b τ S G Q u v (Bt A (FastNaf.byte 5 v j).toNat (FastNaf.byte 5 v j).toNat) (j + 1)) := by
  refine byte_D (l := [.movz .x .x3 (BitVec.ofNat 16 QD) 0, .sub .x .x3 .x0 .x3, .add .x .x3 .x3 T0]) (a := qA b j) (o := 0) (by decide) (ct [.x0, T0]) (fun m h0 h => ?_) (BitVec.add_zero _) fun s₀ s o f => ⟨o.q.at f hj, o.q.at f hj⟩
  refine T.run rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · show m.g .x0 - BitVec.ofNat 64 QD + m.g T0 = _
    rw [h0, h]
  · simp only [M.set, show r ≠ .x3 from fun e => hr (List.mem_singleton.mpr e), ite_false]

theorem byteG_D (hj : j < 385) : D (.block byteG) (LS b τ S G Q u v (Ct A (j + 1)) (j + 1)) (LS b τ S G Q u v (Bt A (FastNaf.byte 9 u j).toNat (FastNaf.wbyte u (2 * j + 1)).toNat) (j + 1)) := by
  refine byte_D (l := [.movz .x .x3 (BitVec.ofNat 16 GD) 0, .sub .x .x3 .x0 .x3, .add .x .x3 .x3 T0, .add .x .x3 .x3 T0]) (a := gA b (2 * j)) (a' := gA b (2 * j + 1)) (o := 1) (by decide) (ct [.x0, T0]) (fun m h0 h => ?_) ?_
    fun s₀ s o f => ⟨wbyte_lo u j ▸ o.g.at (i := 2 * j) f (by omega), o.g.at (i := 2 * j + 1) f (by omega)⟩
  · refine T.run rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
    · show m.g .x0 - BitVec.ofNat 64 GD + m.g T0 + m.g T0 = _
      rw [h0, h, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (b - BitVec.ofNat 64 GD + BitVec.ofNat 64 ·) (show j + 1 + (j + 1) = 2 * j + 2 by omega)
    · simp only [M.set, show r ≠ .x3 from fun e => hr (List.mem_singleton.mpr e), ite_false]
  · rw [gA, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem next_D (hj : j < 385) : D (.block next) (LS b τ S G Q u v (Acc A) (j + 1)) fun s₀ t => LS b τ S G Q u v (Acc A) j s₀ t ∧ (t.gpr T0 = 0 ↔ j = 0) := by
  refine D.of (rs := []) (ct []) (fun _ => 0) (fun _ _ hs => ⟨hs.pub.1, hs.pub.2, fun _ h => absurd h (by simp)⟩) fun s₀ s hs => ?_
  refine WP.mono_syms (VG.Proof.Fe58.AArch64.next_ok (b := b) _ hs.l.l0 (by omega) s (hs.o.ar.of hs.fr) rfl) fun t ⟨⟨n0, n1, z, k⟩, f⟩ e => ⟨⟨hs.o, hs.fr.trans f, e.trans hs.sy, ?_, hs.x.k k fun _ h => absurd h id⟩, z⟩
  exact ⟨(k.g _ (by decide)).trans hs.l.x0, hs.l.t.w fun i _ => k.w i id, n0, n1.trans hs.l.l1, hs.l.fr.trans k (by decide) (by decide) fun _ h => absurd h id⟩

variable (H : Crv C) (hG : onCurve C G = true) (hQ : onCurve C Q = true)
include H hG hQ

theorem body_D (hj : j < 385) : D jbody (LS b τ S G Q u v (Acc (jointPoint G Q u v (j + 1) 9)) (j + 1)) fun s₀ t => LS b τ S G Q u v (Acc (jointPoint G Q u v j 9)) j s₀ t ∧ (t.gpr T0 = 0 ↔ j = 0) := by
  have hA := jointPoint_curve H.law hG hQ u v (j + 1) 9
  have h1 := H.law.onCurve_add hA hA
  have h2 := H.law.onCurve_add h1 (FastNaf.onCurve_point H.law hQ 5 v j)
  have tQ : CT [.x0, .x1, .x2] (.block (mag ++ entQ ++ negY)) := ct [.x0, .x1, .x2]
  have tG : CT [.x0, .x1, .x2] (.block (mag ++ entG ++ negY)) := ct [.x0, .x1, .x2]
  rw [← jointPoint_step H.law hG hQ u v j 9]
  refine (dbl_D H hA).seq ((digit_D H h1 hQ (byteQ_D hj) (Classical.or_iff_not_imp_right.mpr fun hm => pick_D H (.inl rfl) hm (FastNaf.byte_negative 5 v j) (fun s₀ s _ _ _ l ha i hi h => ?_) tQ)).seq
    ((digit_D H h2 hG (byteG_D hj) (Classical.or_iff_not_imp_right.mpr fun hm => pick_D H (.inr rfl) hm (wbyte_hi u j) (fun s₀ s o f e l ha i hi h => ?_) tG)).seq (next_D hj)))
  · exact entQ_ok ha l.x0 l.t hi h
  · exact entG_ok o.t f e ha l.x0 hi h

/-! ## The whole -/

/-- The states while the loop runs. -/
def LI (b τ S : Addr) (G Q : Point C) (u v j : Nat) (s₀ s : State) : Prop := j ≤ 385 ∧ LS b τ S G Q u v (Acc (jointPoint G Q u v j 9)) j s₀ s

theorem loop_D : D (.loop jbody (.nonzero .x T0)) (LI b τ S G Q u v 385) (LI b τ S G Q u v 0) := by
  refine D.loop (I := LI b τ S G Q u v) (fun j => ?_) 384
  by_cases hj : j < 385
  · exact (body_D H hG hQ hj).mono (fun _ _ h => h.2) fun s₀ t h => ⟨⟨Nat.le_of_lt hj, h.1⟩, h.2⟩
  · exact ⟨fun _ _ h => absurd h.1 (by omega), RelCT.of_false fun _ _ ⟨⟨_, h⟩, _⟩ => absurd h.1 (by omega)⟩

/-- What the loop starts from. -/
structure J0 (b τ S : Addr) (G Q : Point C) (u v : Nat) (s₀ s : State) : Prop where
  e : s = s₀
  o : Jo b τ S G u v s₀
  x0 : (look b s₀).g .x0 = b
  t : Tb Q (look b s₀)

omit H hG hQ in
theorem init_ok {m : M} (h0 : m.g .x0 = b) (t : Tb Q m) : T b (.block (small 0 0 ++ small 1 0 ++ small 2 0 ++ flag 0 ++ cnt 385)) m fun m' => LM b Q 385 m m' ∧ Acc (.infinity : Point C) m' := by
  simp only [List.append_assoc]
  refine T.app (T.mono (small_ok h0 (n := 0) (by decide) (by decide) 0) fun m1 ⟨s1, k1⟩ => ?_)
  refine T.app (T.mono (small_ok ((k1.g _ (by decide)).trans h0) (n := 1) (by decide) (by decide) 0) fun m2 ⟨s2, k2⟩ => ?_)
  have k2' := (k1.mono (W' := blw 78) (fun _ h => h) fun i h => by simp only [blw]; omega).trans k2 (fun _ h => h) fun i h => by simp only [blw]; omega
  refine T.app (T.mono (small_ok ((k2'.g _ (by decide)).trans h0) (n := 2) (by decide) (by decide) 0) fun m3 ⟨s3, k3⟩ => ?_)
  have k3' := k2'.trans k3 (fun _ h => h) fun i h => by simp only [blw]; omega
  refine T.app (T.mono (flag_ok ((k3'.g _ (by decide)).trans h0) 0) fun m4 ⟨s4, k4⟩ => ?_)
  have k4' := k3'.trans k4 (fun _ h => h) fun i h => by simp only [blw]; omega
  refine T.mono (VG.Proof.Fe58.AArch64.cnt_ok m4 (n := 385) (by decide)) fun m5 ⟨n0, n1, k5⟩ => ?_
  have k : Kv stepR [.v30, .v31] (blw 78) m m5 := (k4'.kv _).trans k5 (by decide) (by decide) fun _ h => absurd h id
  refine ⟨⟨(k.g _ (by decide)).trans h0, t.w fun i hi => k.w i (by simp only [blw]; omega), n0, n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k4'.v _)), k⟩, fun n hn h8 => ?_, (k5.w _ id).trans s4, fun h => absurd rfl h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · rw [sl_w (m := m1) (by decide) fun i h1 h2 => (k5.w i id).trans ((k4.w i (by omega)).trans ((k3.w i (by omega)).trans (k2.w i (by omega)))), s1]; exact Nat.zero_le _
  · rw [sl_w (m := m2) (by decide) fun i h1 h2 => (k5.w i id).trans ((k4.w i (by omega)).trans (k3.w i (by omega))), s2]; exact Nat.zero_le _
  · rw [sl_w (m := m3) (by decide) fun i h1 h2 => (k5.w i id).trans (k4.w i (by omega)), s3]; exact Nat.zero_le _

/-- What the code leaves: the point's projective coordinates. -/
structure JR (b : Addr) (A : Point C) (m m' : M) : Prop where
  l1 : m'.ln 1 = m.ln 1
  x : sl m' 0 < p
  y : sl m' 1 ≤ p
  z : sl m' 2 < p
  e : Rep C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) A
  fr : Kv stepR [.v30, .v31] (blw 78) m m'

omit hG hQ in
theorem out_D : D (.seq (.block [.ldr .x .x1 .x0 FL]) (.ite (.nonzero .x .x1) (steps [⟨.sqr, 3, 2, 0⟩, ⟨.mul, 0, 0, 2⟩, ⟨.mul, 2, 2, 3⟩]) (.block (small 0 0 ++ small 1 1 ++ small 2 0))))
    (LS b τ S G Q u v (Acc A) j) (LS b τ S G Q u v (fun m => sl m 0 < p ∧ sl m 1 ≤ p ∧ sl m 2 < p ∧ Rep C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) A) j) := by
  have hl : D (.block [.ldr .x .x1 .x0 FL]) (LS b τ S G Q u v (Acc A) j) (LS b τ S G Q u v (fun m => Acc A m ∧ m.g .x1 = fl A) j) := by
    refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
    have g : m.g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [BitVec.add_zero]; exact h0
    refine T.cons (m' := m.set .x1 (m.w 72)) (by simp only [VG.Proof.Fe58.AArch64.ex, VG.Proof.Fe58.AArch64.ix_at g 72 (o := FL) rfl (by decide)]; rfl) (T.nil ⟨⟨q.k ((kp_set _ _ _).kv []) fun _ h => absurd h id, q.fl⟩, ((kp_set _ _ _).mono (by decide) fun _ h => absurd h id).kv _⟩)
  refine hl.seq ?_
  by_cases hA0 : A = .infinity
  · subst hA0
    refine D.ite (b := false) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some (by rw [show s.gpr .x1 = _ from hs.x.2]; rfl))) ?_
    refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
    simp only [Bool.false_eq_true, ite_false, List.append_assoc]
    refine T.app (T.mono (small_ok h0 (n := 0) (by decide) (by decide) 0) fun m1 ⟨s1, k1⟩ => ?_)
    refine T.app (T.mono (small_ok ((k1.g _ (by decide)).trans h0) (n := 1) (by decide) (by decide) 1) fun m2 ⟨s2, k2⟩ => ?_)
    have k2' := (k1.mono (W' := blw 78) (fun _ h => h) fun i h => by simp only [blw]; omega).trans k2 (fun _ h => h) fun i h => by simp only [blw]; omega
    refine T.mono (small_ok ((k2'.g _ (by decide)).trans h0) (n := 2) (by decide) (by decide) 0) fun m3 ⟨s3, k3⟩ => ?_
    have t0 : sl m3 0 = 0 := (sl_w (by decide) fun i h1 h2 => (k3.w i (by omega)).trans (k2.w i (by omega))).trans s1
    have t1 : sl m3 1 = 1 := (sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans s2
    have t2 : sl m3 2 = 0 := s3
    have z (n : Nat) (h : sl m3 n = 0) : ev C.p m3 n = 0 := congrArg (Fin.ofNat C.p) h
    refine ⟨⟨by rw [t0]; decide +kernel, by rw [t1]; decide +kernel, by rw [t2]; decide +kernel, z 0 t0, ?_, z 2 t2⟩, (k2'.trans k3 (fun _ h => h) fun i h => by simp only [blw]; omega).kv _⟩
    rw [show ev C.p m3 1 = 1 from congrArg (Fin.ofNat C.p) t1]
    exact H.law.one_ne_zero
  · refine D.ite (b := true) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some (by rw [show s.gpr .x1 = _ from hs.x.2, fl_ne hA0]; rfl))) ?_
    refine D.t (rs := [.x0]) (ct [.x0]) (fun _ => b) (fun m h0 _ => gx h0) fun m h0 _ q => ?_
    refine T.mono (steps_lt H.p (half_ok H) [⟨.sqr, 3, 2, 0⟩, ⟨.mul, 0, 0, 2⟩, ⟨.mul, 2, 2, 3⟩] h0 q.1.bd (by decide)) fun m' ⟨b1, e1, l1, k1⟩ => ?_
    have hj := q.1.pt hA0
    have r := hj.rep_of_ne fun h => hA0 ((hj.z_zero_iff H.law).mp h)
    refine ⟨⟨l1 0 (by decide), b1 1 (by decide) (by decide), l1 2 (by decide), ?_⟩, (k1.mono (fun _ h => h) fun i h => Nat.lt_of_lt_of_le (wrSs_blw (n := 4) (by decide) i h) (by decide)).kv _⟩
    rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide)]
    simp only [evs, evS, upd, Nat.reduceEqDiff, ite_true, ite_false]
    rwa [Lean.Grind.Semiring.mul_assoc] at r

theorem jmult_D (hu : u < 2 ^ 384) (hv : v < 2 ^ 384) : D jmult (J0 b τ S G Q u v) fun s₀ t => JR b (add (mul u G) (mul v Q)) (look b s₀) (look b t) ∧ Fr b s₀ t := by
  have i : D (.block (small 0 0 ++ small 1 0 ++ small 2 0 ++ flag 0 ++ cnt 385)) (J0 b τ S G Q u v) (LI b τ S G Q u v 385) := by
    refine D.of (rs := [.x0]) (S := S) (τ := τ) (ct [.x0]) (fun _ => b) (fun s₀ s h => ?_) fun s₀ s h => ?_
    · rw [h.e]
      exact ⟨h.o.sp, h.o.t.sym, gx h.x0⟩
    · rw [h.e]
      refine WP.mono_syms (init_ok h.x0 h.t s₀ h.o.ar rfl) fun t ⟨⟨l, a⟩, f⟩ e => ⟨Nat.le_refl _, h.o, f, e, l, ?_⟩
      rw [jointPoint_topB G Q hu hv 9]
      exact a
  refine i.seq ((loop_D H hG hQ).seq ((out_D H (j := 0) (A := jointPoint G Q u v 0 9)).mono (fun _ _ h => h.2) fun s₀ t h => ⟨?_, h.fr⟩))
  rw [← jointPoint_zero G Q u v 9]
  exact ⟨h.l.l1, h.x.1, h.x.2.1, h.x.2.2.1, h.x.2.2.2, h.l.fr⟩

end VG.Proof.P384.AArch64.Joint
