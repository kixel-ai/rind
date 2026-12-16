module

public import VerifiedGarbage.Proof.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Impl.P384.AArch64.Comb
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64

/-! # Multiples of P-384's generator on AArch64 -/

-- separate module: the multiplication, which a change to the functions around it does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.P384.AArch64 VG.Impl.P384.AArch64.Comb
open VG.Impl.Mont.AArch64.P384Field (tl th adds subs shl)
open VG.Impl.Fe58.AArch64 (cnt next)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Proof.Fe58.AArch64 (T M Env Ar Fr look Kp Kv ex run ix_at nW M.set M.setV M.put M.ln M.vs M.vn ins_ex kp_set cmeq_dup2 bit_mask cnt_ok next_ok)
open VG.Proof.Fe58.AArch64.Comb (Tn Vs ldq_ok Ap ln29 bif_mask weave_ok mag mag_le dS dS_next mag_b)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

variable {b : Addr}

/-! ## The selection -/

/-- The pair of words `i` of entry `x`, once `e` entries are read. -/
def tq (E : Env) (τ : Addr) (x : BitVec 64) (e i : Nat) : BitVec 128 := if x.toNat < e then E.o.read (τ + BitVec.ofNat 64 (96 * x.toNat + 16 * i)) 16 else 0

/-- A selection after `e` entries. -/
structure Se (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  a : m.v .v24 = dup2 x
  c : m.v .v19 = dup2 (BitVec.ofNat 64 e)
  o : m.v .v20 = dup2 1
  q : ∀ i < 6, m.v (Q i) = tq m.e τ x e i

theorem sel1_ok {τ : Addr} {x : BitVec 64} {e t : Nat} {p : Reg} {m : M} (H : Tn 6144 b m.e τ) (ht : t < 10) (he : e + t < 64) (hn : m.g p = τ + BitVec.ofNat 64 (96 * e)) (I : Se τ x (e + t) m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 6).flatMap fun i => [.ldrq .v17 p (96 * t + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]))) m fun m' => Se τ x (e + t + 1) m' ∧ Vs selV m m' := by
  have hj : x = BitVec.ofNat 64 (e + t) ↔ x.toNat = e + t := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if x.toNat = e + t then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    exact ite_congr (propext (eq_comm.trans hj)) (fun _ => rfl) fun _ => rfl
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (e + t + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (e + t + 1)))
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Vs selV m m1 := (Vs.set ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (by decide) _).set (by decide) _
  refine T.mono (T.each (fun i m' => (∀ n < 6, m'.v (Q n) = tq m.e τ x (e + t + (if n < i then 1 else 0)) n) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ Vs selV m m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, k1⟩) fun m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨y, hy⟩ : ∃ y, m.e.o.read (τ + BitVec.ofNat 64 (96 * e + (96 * t + 16 * i))) 16 = y := ⟨_, rfl⟩
    refine T.cons (m' := m2.setV .v17 y) ?_ (T.cons (m' := (m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [ldq_ok (τ := τ) (u := 96 * e) (by rw [k2.e]; exact H) (by rw [k2.g]; exact hn) (by omega) (by omega), k2.e, hy]
    · simp only [ex, VOp.eval, M.st, Option.map_some, M.setV, ite_true, hq.1, ite_false]
      rw [show (if VReg.v18 = VReg.v17 then y else m2.v .v18) = if x.toNat = e + t then BitVec.allOnes 128 else 0 from a2, bit_mask]
    · have en : ∀ r, r ≠ Q i → r ≠ .v17 → ((m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))).v r = m2.v r := fun r h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      by_cases e' : n = i
      · subst e'
        refine (ite_eq_left rfl).trans ?_
        rw [q2 n hi, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        unfold tq
        by_cases hx' : x.toNat = e + t
        · rw [ite_eq_left hx', ite_eq_left (by omega), ← hy]
          exact congrArg (fun k => m.e.o.read (τ + BitVec.ofNat 64 k) 16) (by omega)
        · rw [ite_eq_right hx']
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have h17 := Q_nq n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h17
        rw [en _ (Q_ne n hn i hi e') h17.1, q2 n hn]
        exact congrArg (fun k => tq m.e τ x (e + t + k) n) (by split <;> split <;> omega)
    · exact ((M.vn _ _ (Ne.symm hq.2.1)).trans (M.vn _ _ (by decide))).trans a2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.1)).trans (M.vn _ _ (by decide))).trans c2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.1)).trans (M.vn _ _ (by decide))).trans o2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.2.1)).trans (M.vn _ _ (by decide))).trans d2
    · exact (k2.set (by decide) _).set (Q_mem hi) _
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.1).trans (ite_eq_right hq.2.1)).trans (I.q n hn)
  · refine ⟨⟨d2.trans ?_, c2.trans (M.vs _ _ _), o2.trans ?_, fun i hi => ?_⟩, k2⟩
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · rw [q2 i hi, ite_eq_left hi, k2.e]

/-- `n` entries. -/
theorem sel_ok {τ : Addr} {x : BitVec 64} {e n : Nat} {p : Reg} {m : M} (H : Tn 6144 b m.e τ) (he : e + n ≤ 64) (hn : m.g p = τ + BitVec.ofNat 64 (96 * e)) (I : Se τ x e m) (h : n ≤ 10 := by decide) :
    T b (.block (sel p n)) m fun m' => Se τ x (e + n) m' ∧ Vs selV m m' :=
  VG.Proof.Fe58.AArch64.T.each (fun t m' => Se τ x (e + t) m' ∧ Vs selV m m')
    (fun t ht m' ⟨I', k⟩ => T.mono (sel1_ok (by rw [k.e]; exact H) (by omega) (by omega) (by rw [k.g]; exact hn) I') fun _ ⟨J, k'⟩ => ⟨J, k.trans k'⟩)
    ⟨I, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ## Steps that select -/

/-- A selection after `e` entries, and where the next one is. -/
structure Sp (b : Addr) (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  s : Se τ x e m
  p : (m.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (96 * e)
  H : Tn 6144 b m.e τ

theorem Sp.kv {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : m'.v = m.v) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv]; exact a, by rw [hv]; exact c, by rw [hv]; exact o, fun i hi => by rw [hv, he]; exact q i hi⟩, by rw [hv]; exact p, by rw [he]; exact H⟩

theorem ap_of {τ : Addr} {e u : Nat} {s : State} (H : Tn 6144 b (look b s).e τ) (h0 : (look b s).g .x0 = b) (ho : (look b s).g PO = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 10 ≤ 64) (hn : (look b s).g .x30 = τ + BitVec.ofNat 64 (96 * e)) : Ap PO 960 s := by
  have k (v : Nat) (hv : v < 4096) (t : Nat) (ht : t < 960) : b + BitVec.ofNat 64 v ≠ s.gpr .x30 + BitVec.ofNat 64 t := fun c => by
    have a := H.ap (96 * e + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hn] at a
    have a' : 4096 ≤ (s.gpr .x30 + BitVec.ofNat 64 t - b).toNat := a
    rw [← c, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at a'
    omega
  refine ⟨fun o ho t ht c => k o (by omega) t ht ?_, fun o ho' t ht c => k (u + o) (by omega) t ht ?_⟩
  · rw [← c]; exact congrArg (· + _) h0.symm
  · rw [← c, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) ho.symm

/-- The products that select. -/
def sK (k : Op) : Bool := k == .mul || k == .muln

theorem scal_code : ∀ k : Op, sK k = true → k.code.all (Fe58.AArch64.Comb.scal PO) = true := by
  intro k h; cases k <;> first | exact absurd h (by decide) | decide +kernel

theorem vec_sel : (sel .x30 10).all (vecOk .x30 960) = true := by decide +kernel

theorem weave_t {τ : Addr} {e u : Nat} {m : M} {k : Op} (hk : sK k = true) (H : Tn 6144 b m.e τ) (h0 : m.g .x0 = b) (ho : m.g PO = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 10 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (96 * e)) {Q : M → Prop} (h : T b (.block (sel .x30 10 ++ k.code)) m Q) :
    T b (.block (Impl.Weave.weave k.code (sel .x30 10))) m Q := fun s hs hm => by
  subst hm
  exact weave_ok (scal_code k hk) vec_sel (ap_of H h0 ho hu he hn) (h s hs rfl)

abbrev spV : List VReg := .v29 :: selV

section
variable {q : Nat} [NeZero q]

/-- A step with ten entries' selection. -/
theorem stepS_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {τ : Addr} {x : BitVec 64} {k : Nat} (hk : k + 10 ≤ 64) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) (I : Sp b τ x k m) {s : Step} (hs : okS s = true) (ho' : s.o < 60) (hk' : sK s.k = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (stepS s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Sp b τ x (k + 10) m' ∧ Kv stepR spV (wrS s.o) m m' := by
  have hw : s.k.wide = false := by revert hk'; cases s.k <;> decide
  have h2 : s.k.two = true := by revert hk'; cases s.k <;> decide
  have h8 : s.k ≠ .mulw := fun e => by rw [e] at hk'; cases hk'
  simp only [okS, Bool.and_eq_true, hw, Bool.false_eq_true, ite_false] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 85 ∧ n ≠ 8 ∧ n ≠ 9 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  have hA := nN ha
  have hB := nN hb
  have hO := nN ho
  have ma : s.a ∈ V := hr _ (by simp [rdS])
  have mb : s.b ∈ V := hr _ (by simp [rdS, h2])
  have e48 : ∀ n, b + BitVec.ofNat 64 (48 * n) = b + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  refine T.seq (T.cons (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true]; rfl) <| T.cons (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true]; rfl) <|
    T.cons (by simp only [ex, show 48 * s.b < 4096 by omega, ite_true]; rfl) <| T.nil <| T.callE fun n g2 v2 w2 e2 => ?_)
  have en : n.e = m.e := e2
  have In := I.kv v2 en
  have kn : Kp [PO, PA, PB, .x30, .x16, .x17] nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2]
    simp only [M.set, hr.1, hr.2.1, hr.2.2.1, ite_false], v2, fun i _ => congrFun w2 i⟩
  have gp : n.g PO = b + BitVec.ofNat 64 (8 * (6 * s.o)) ∧ Args b n (6 * s.a) (6 * s.b) := by
    refine ⟨?_, ?_, ?_, (kn.g _ (by decide)).trans h0, by omega, by omega⟩
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
  have wn : n.w = m.w := w2
  clear g2 v2 w2 e2
  obtain ⟨gO, gA⟩ := gp
  rw [List.append_assoc]
  obtain ⟨n1, hn1⟩ : ∃ n1, (n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30))).set .x30 ((setLane (n.v .v29) 64 0 (n.g .x30)).extractLsb' (64 * 1) 64) = n1 := ⟨_, rfl⟩
  refine T.app (T.cons (ins_ex (by decide)) (T.cons (m' := n1) (by rw [← hn1]; rfl) (T.nil ?_)))
  have p1 : n1.g .x30 = τ + BitVec.ofNat 64 (96 * k) := by rw [← hn1]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans In.p
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hn1]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have e1 : n1.e = m.e := by rw [← hn1]; exact en
  have k1 : Kv [.x30] [.v29] nW n n1 := by
    rw [← hn1]
    exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have w1 : n1.w = m.w := by rw [← hn1]; exact wn
  clear hn1
  have v1 : ∀ r, r ≠ .v29 → n1.v r = n.v r := fun r hr => k1.v r (by simp [hr])
  have S1 : Se τ x k n1 := ⟨(v1 _ (by decide)).trans In.s.a, (v1 _ (by decide)).trans In.s.c, (v1 _ (by decide)).trans In.s.o,
    fun i hi => by rw [v1 _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi), e1, ← en]; exact In.s.q i hi⟩
  have H1 : Tn 6144 b n1.e τ := by rw [e1]; exact I.H
  have O1 : n1.g PO = b + BitVec.ofNat 64 (8 * (6 * s.o)) := (k1.g _ (by decide)).trans gO
  have x1 : n1.g .x0 = b := (k1.g _ (by decide)).trans gA.x0
  refine T.app (weave_t hk' H1 x1 O1 (by omega) hk p1 ?_)
  refine T.app (T.mono (sel_ok (n := 10) H1 hk p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have A2 : Args b n2 (6 * s.a) (6 * s.b) := ⟨by rw [k2.g]; exact (k1.g _ (by decide)).trans gA.pa, by rw [k2.g]; exact (k1.g _ (by decide)).trans gA.pb, by rw [k2.g]; exact x1, gA.hu, gA.hv⟩
  have w2 : n2.w = m.w := k2.w.trans w1
  rw [Op.code, hw]
  refine T.app (T.mono (T.env' (body_ok hw A2 (by rw [w2, ← sl6 m hA.2.1]; exact hV.le _ ma hA.2.1) fun _ => by rw [w2, ← sl6 m hB.2.1]; exact hV.le _ mb hB.2.1)) fun n3 ⟨⟨⟨l3, r3⟩, k3⟩, e3⟩ => ?_)
  refine T.mono (T.env' (st2_ok (u := 6 * s.o) tl (k := 0) rfl ((k3.g _ (by decide)).trans ((congrFun k2.g _).trans O1)) rfl (by have : tl.length = 6 := rfl; omega) (by decide))) fun n4 ⟨⟨q4, k4⟩, e4⟩ => ?_
  have hl : tl.length = 6 := rfl
  rw [hl, Nat.add_zero] at q4 k4
  have g4 : n4.g .x30 = τ + BitVec.ofNat 64 (96 * k) := (k4.g _ (by simp)).trans ((k3.g _ (by decide)).trans ((congrFun k2.g _).trans p1))
  have v4 : n4.v = n2.v := k4.v.trans k3.v
  obtain ⟨n5, hn5⟩ : ∃ n5, ((n4.set .x30 (n4.g .x30 + 960#64)).setV .v29 (setLane (n4.v .v29) 64 1 (n4.g .x30 + 960#64))).set .x30 ((setLane (n4.v .v29) 64 1 (n4.g .x30 + 960#64)).extractLsb' (64 * 0) 64) = n5 := ⟨_, rfl⟩
  refine T.run (m' := n5) (by rw [← hn5]; rfl) ?_
  have p5 : (n5.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (96 * (k + 10)) := by
    rw [← hn5]
    refine ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans ?_
    rw [g4, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have g5 : n5.g .x30 = n.g .x30 := by
    rw [← hn5]
    exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans (by rw [v4, k2.v _ (by decide)]; exact l1)
  have k5 : Kv [.x30] [.v29] nW n4 n5 := by
    rw [← hn5]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have e5 : n5.e = n2.e := by rw [← hn5]; exact e4.trans e3
  clear hn5
  have v5 : ∀ r, r ≠ .v29 → n5.v r = n2.v r := fun r hr => (k5.v r (by simp [hr])).trans (by rw [v4])
  have s5 : sl n5 s.o = rv n3.g tl := ((sl6 _ hO.2.1).trans (VG.Proof.P384.AArch64.wv_congr fun i _ _ => k5.w i id)).trans q4
  have k12 : Kv stepR spV (wrS s.o) m n2 := (((kn.kv spV).mono' (rs' := stepR) (W' := wrS s.o) (by decide) fun _ h => absurd h id).trans k1 (by decide) (by simp) fun _ h => absurd h id).trans
    (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [k2.g], k2.v, fun _ _ => by rw [k2.w]⟩ (by simp) (fun _ h => .tail _ h) fun _ h => absurd h id
  have K : Kv stepR spV (wrS s.o) m n5 := ((k12.trans (k3.kv []) (by decide) (by simp) fun _ h => h.elim).trans (k4.kv []) (by simp) (by simp) fun i hi => by
    simp only [wrS, hO.2.1, ite_false]; exact hi).trans k5 (by decide) (by simp) fun _ h => absurd h id
  refine ⟨g5, hV.out (.inr ho) K.w (fun _ => s5 ▸ l3) ?_, ⟨⟨(v5 _ (by decide)).trans S2.a, (v5 _ (by decide)).trans S2.c, (v5 _ (by decide)).trans S2.o,
    fun i hi => by rw [v5 _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi), e5]; exact S2.q i hi⟩, p5, by rw [e5, k2.e]; exact H1⟩, K⟩
  rw [s5]
  rw [w2] at r3
  exact rel_ev hq hh ((sl6 m hA.2.1) ▸ hV.el _ ma) (fun _ => (sl6 m hB.2.1) ▸ hV.el _ mb) (fun h => absurd h h8) r3

/-- The steps read only slots with an element, and write slots 4 to 8, 12 and 13. -/
def okT (V : List Nat) : List (Bool × Step) → Bool
  | [] => true
  | (b, s) :: ss => okS s && (4 ≤ s.o && s.o < 9 || 12 ≤ s.o && s.o < 14) && (rdS s).all V.contains && (!b || sK s.k) && okT (s.o :: V) ss

/-- How many entries the steps select from. -/
def cntS : List (Bool × Step) → Nat
  | [] => 0
  | (b, _) :: ss => (if b then 10 else 0) + cntS ss

/-- The words that the steps write. -/
abbrev mW : Nat → Prop := fun j => 24 ≤ j ∧ j < 60 ∨ 72 ≤ j ∧ j < 84

theorem stepsS_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {τ : Addr} {x : BitVec 64} : ∀ (ss : List (Bool × Step)) {k : Nat} {E : Nat → Fin q} {V : List Nat} {m : M},
    m.g .x0 = b → Sv E V m → Sp b τ x k m → okT V ss = true → k + cntS ss ≤ 64 →
    T b (stepsS ss) m fun m' => Sv (evs h E (ss.map (·.2))) (outV V (ss.map (·.2))) m' ∧ Sp b τ x (k + cntS ss) m' ∧ Kv stepR spV mW m m'
  | [], _, _, _, _, _, hV, I, _, _ => T.nil ⟨hV, I, Kv.refl _ _ _ _⟩
  | (d, s) :: ss, k, E, V, m, h0, hV, I, hs, hk => by
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, n ∈ V := fun n hn => by simpa using List.all_eq_true.mp h3 n hn
    have w : ∀ j, wrS s.o j → mW j := fun j hj => by
      obtain ⟨h, h'⟩ := hj
      show _ ∨ _
      split at h' <;> omega
    have hk' : k + (if d then 10 else 0) ≤ 64 ∧ k + (if d then 10 else 0) + cntS ss = k + cntS ((d, s) :: ss) := by
      have e : cntS ((d, s) :: ss) = (if d then 10 else 0) + cntS ss := rfl
      omega
    have one : T b (if d then stepS s else Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Sp b τ x (k + if d then 10 else 0) m' ∧ Kv stepR spV mW m m' := by
      match d, hd, hk' with
      | false, _, _ => exact T.mono (T.env' (step_ok hq hh h0 hV h1 hr)) fun m' ⟨⟨q, kk, _⟩, e⟩ => ⟨q, I.kv kk.v e, (kk.kv spV).mono' (fun _ h => h) w⟩
      | true, hd, hk' =>
        exact T.mono (stepS_ok hq hh hk'.1 h0 hV I h1 (by omega) (by simpa using hd) hr) fun m' ⟨q, J, kk⟩ => ⟨q, J, kk.mono' (fun _ h => h) w⟩
    match ss, h4, hk' with
    | [], _, _ => exact one
    | s' :: ss, h4, hk' =>
      refine T.seq (T.mono one fun m₁ ⟨q, J, kk⟩ => T.mono (stepsS_ok hq hh (s' :: ss) ((kk.g _ (by decide)).trans h0) q J h4 (by omega)) fun m₂ ⟨q', J', kk'⟩ =>
        ⟨q', by rw [← hk'.2]; exact J', kk.trans kk' (fun _ h => h) (fun _ h => h) fun _ h => h⟩)

theorem maddS_ev {h : Fin q} (E : Nat → Fin q) (A : J3 q) (h0 : E 0 = A.X) (h1 : E 1 = A.Y) (h2 : E 2 = A.Z * A.Z) (h3 : E 3 = A.Z * A.Z * A.Z) :
    let B := A.next (A.Z * A.Z * A.Z * E 11 - A.Y) (A.Z * A.Z * E 10 - A.X)
    let E' := evs h E (Comb.maddS.map (·.2))
    E' 4 = B.X ∧ E' 5 = B.Y ∧ E' 6 = B.Z * B.Z ∧ E' 7 = B.Z * B.Z * B.Z := by
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.maddS, List.map_cons, List.map_nil, upd, evS, Nat.reduceEqDiff, ite_true, ite_false, J3.next, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

end

variable {C : Curve}

/-- The accumulator, from slot `n`. -/
structure Acc (n : Nat) (A : J3 C.p) (m : M) : Prop where
  x : ev C.p m n = A.X
  y : ev C.p m (n + 1) = A.Y
  zz : ev C.p m (n + 2) = A.Z * A.Z
  zzz : ev C.p m (n + 3) = A.Z * A.Z * A.Z
  le : ∀ j < 4, sl m (n + j) ≤ p

theorem madd_ok (H : Crv C) {τ : Addr} {x : BitVec 64} {m : M} (h0 : m.g .x0 = b) (I : Sp b τ x 4 m) {A : J3 C.p} (hA : Acc 0 A m) (hB : Bd [10, 11] m) :
    T b (stepsS Comb.maddS) m fun m' => Acc 4 (A.next (A.Z * A.Z * A.Z * ev C.p m 11 - A.Y) (A.Z * A.Z * ev C.p m 10 - A.X)) m' ∧ Sp b τ x 64 m' ∧ Kv stepR spV mW m m' := by
  have l4 : ∀ n ∈ [0, 1, 2, 3] ++ [10, 11], n ≠ 8 → sl m n ≤ p := fun n hn h8 => by
    rcases List.mem_append.mp hn with hn | hn
    · have := hA.le n (by revert hn; revert n; decide)
      rwa [Nat.zero_add] at this
    · exact hB n hn h8
  refine T.mono (stepsS_ok H.p (half_ok H) Comb.maddS (E := ev C.p m) (V := [0, 1, 2, 3] ++ [10, 11]) h0 ⟨by decide, l4, fun _ _ => rfl⟩ I (by decide) (by decide))
    fun m' ⟨q, J, k⟩ => ?_
  have e := maddS_ev (h := hf C) (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  refine ⟨⟨(q.el 4 (by decide)).trans e.1, (q.el 5 (by decide)).trans e.2.1, (q.el 6 (by decide)).trans e.2.2.1, (q.el 7 (by decide)).trans e.2.2.2, fun j hj => ?_⟩, J, k⟩
  have := (by decide : ∀ j < 4, 4 + j ∈ outV ([0, 1, 2, 3] ++ [10, 11]) (Comb.maddS.map (·.2)) ∧ 4 + j ≠ 8) j hj
  exact q.le _ this.1 this.2

/-! ## Digits -/

theorem ld2_vec (n : Reg) : ∀ (rs : List Reg) (o : Nat), ∀ i ∈ ld2 n rs o, (vdstOf i).isNone = true
  | [], _, _, h => absurd h List.not_mem_nil
  | [_], _, _, h => absurd h List.not_mem_nil
  | _ :: _ :: rs, o, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ld2_vec n rs _ i h

/-- A slot in registers. -/
theorem lod_ok {m : M} (h0 : m.g .x0 = b) (rs : List Reg) {n : Nat} (hn : n < 85) (hr : rs.length = 6 ∧ rs.Nodup ∧ PA ∉ rs := by decide) :
    T b (.block (lod rs n)) m fun m' => rv m'.g rs = wv m.w (6 * n) 6 ∧ Kp (PA :: rs) nW m m' :=
  T.keep (P := fun g => rv g rs = wv m.w (6 * n) 6) (fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    · exact ld2_vec _ _ _ i hi) fun s hs hm => by
    subst hm
    exact WP.mono (lods_ok hs h0 rs hn hr) fun t ⟨e, k⟩ => ⟨(regsVal_rv t rs).symm.trans e, k⟩

abbrev nR : List Reg := PO :: PA :: oR

theorem shr7 {a b c d e f g a' b' c' d' e' f' g' : Nat} (ha : a' = b % 2 ^ 7 * 2 ^ (64 - 7) + a / 2 ^ 7) (hb : b' = c % 2 ^ 7 * 2 ^ (64 - 7) + b / 2 ^ 7) (hc : c' = d % 2 ^ 7 * 2 ^ (64 - 7) + c / 2 ^ 7)
    (hd : d' = e % 2 ^ 7 * 2 ^ (64 - 7) + d / 2 ^ 7) (he : e' = f % 2 ^ 7 * 2 ^ (64 - 7) + e / 2 ^ 7) (hf : f' = g % 2 ^ 7 * 2 ^ (64 - 7) + f / 2 ^ 7) (hg : g' = g / 2 ^ 7) :
    a' + 2 ^ 64 * (b' + 2 ^ 64 * (c' + 2 ^ 64 * (d' + 2 ^ 64 * (e' + 2 ^ 64 * (f' + 2 ^ 64 * 0))))) + 2 ^ 384 * g' =
      (a + 2 ^ 64 * (b + 2 ^ 64 * (c + 2 ^ 64 * (d + 2 ^ 64 * (e + 2 ^ 64 * (f + 2 ^ 64 * 0))))) + 2 ^ 384 * g) / 128 := by
  subst ha hb hc hd he hf hg
  simp only [Nat.reducePow, Nat.reduceSub]
  omega

theorem set7 (m : M) {a b c d e f g : BitVec 64} {r : Reg} (hr : r ∉ Reg.x6 :: tl) :
    (((((((m.set .x17 a).set .x22 b).set .x23 c).set .x11 d).set .x12 e).set .x13 f).set .x6 g).g r = m.g r := by
  simp only [tl, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [M.set, hr, ite_false]

theorem shr_ok (m : M) : T b (.block (List.zipWith (fun d e => .extr .x d e d 7) tl (tl.drop 1 ++ ([.x6] : List Reg)) ++ ([.lsr .x .x6 .x6 7] : List Instr))) m fun m' =>
    rv m'.g tl + 2 ^ 384 * (m'.g .x6).toNat = (rv m.g tl + 2 ^ 384 * (m.g .x6).toNat) / 128 ∧ Kp (.x6 :: tl) nW m m' := by
  have x {a b : BitVec 64} : ((a ++ b).extractLsb' 7 64).toNat = a.toNat % 2 ^ 7 * 2 ^ (64 - 7) + b.toNat / 2 ^ 7 := VG.Proof.Fe58.AArch64.extr_val (by decide)
  refine T.run rfl ⟨shr7 x x x x x x ?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)
  · exact set7 m hr

abbrev dgW : Nat → Prop := fun j => 84 ≤ j ∧ j < 91 ∨ j = 96

/-- Twice the odd scalar, or what is left of it. -/
abbrev sw (m : M) : Nat := wv m.w 84 7

theorem sw_eq (m : M) : sw m = wv m.w 84 6 + 2 ^ 384 * (m.w 90).toNat := by simp only [sw, wv, Nat.reduceAdd]; omega

theorem DG_ix {m : M} (h0 : m.g .x0 = b) : m.ix b .x0 DG = some 96 := ix_at (b := b) (n := .x0) (u := 0) (o := 768) (h0.trans (BitVec.add_zero b).symm) 96 rfl (by decide)

/-- A digit's eight bits. -/
theorem digit_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.digit) m fun m' => m'.g .x3 = BitVec.ofNat 64 (sw m % 256) ∧ m'.w 96 = BitVec.ofNat 64 (sw m % 256) ∧ sw m' = sw m / 128 ∧ Kp nR dgW m m' := by
  have h90 {m : M} (h0 : m.g .x0 = b) : m.ix b .x0 720 = some 90 := ix_at (b := b) (n := .x0) (u := 0) (o := 720) (h0.trans (BitVec.add_zero b).symm) 90 rfl (by decide)
  unfold Comb.digit
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok h0 tl (n := 14) (by decide)) fun m1 ⟨a1, k1⟩ => ?_)
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have eB : m1.g .x17 &&& 255#64 = BitVec.ofNat 64 (sw m % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := sw m % 256) (by omega), sw_eq, ← a1]
    simp only [rv]
    omega
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (sw m % 256) = d := ⟨_, rfl⟩
  rw [hd] at eB ⊢
  obtain ⟨m2, hm⟩ : ∃ m2, (((m1.set .x6 (m.w 90)).set .x2 255#64).set .x3 d).put 96 d = m2 := ⟨_, rfl⟩
  have w1 : m1.w 90 = m.w 90 := k1.w _ id
  refine T.app (T.cons (m' := m1.set .x6 (m.w 90)) (by rw [← w1]; simp only [ex, h90 x1, Option.map_some]) (T.cons (m' := (m1.set .x6 (m.w 90)).set .x2 255#64) rfl
    (T.cons (m' := ((m1.set .x6 (m.w 90)).set .x2 255#64).set .x3 d) (congrArg (fun x => some (((m1.set .x6 (m.w 90)).set .x2 255#64).set .x3 x)) eB)
    (T.cons (m' := m2) (by rw [← hm]; exact (congrArg (Option.map _) (DG_ix (b := b) x1)).trans rfl) (T.nil ?_)))))
  have k2 : Kp [.x6, .x2, .x3] (fun j => j = 96) m1 m2 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun i hi => ite_eq_right hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.put, M.set, hr, ite_false]
  have g3 : m2.g .x3 = d := by rw [← hm]; rfl
  have g6 : m2.g .x6 = m.w 90 := by rw [← hm]; rfl
  have w2 : m2.w 96 = d := by rw [← hm]; rfl
  have r2 : rv m2.g tl = wv m.w 84 6 := (rv_congr fun r hr => k2.g r ((by decide : ∀ r ∈ tl, r ∉ [.x6, .x2, .x3]) r hr)).trans a1
  clear hm
  rw [← List.append_assoc, show ∀ l r : List Instr, (l ++ [.lsr .x .x6 .x6 7, .str .x .x6 .x0 720]) ++ r = (l ++ [.lsr .x .x6 .x6 7]) ++ ([.str .x .x6 .x0 720] ++ r) by simp]
  refine T.app (T.mono (shr_ok m2) fun m3 ⟨a3, k3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1)
  refine T.app (T.cons (m' := m3.put 90 (m3.g .x6)) (by simp only [ex, h90 x3, Option.map_some]) (T.nil ?_))
  refine T.mono (sto_ok (m := m3.put 90 (m3.g .x6)) x3 tl (n := 14) (by decide)) fun m4 ⟨a4, k4⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [k4.g _ (by decide)]; exact (k3.g _ (by decide)).trans g3
  · rw [k4.w _ (by omega)]; exact (k3.w _ id).trans w2
  · rw [r2, g6, ← sw_eq] at a3
    rw [← a3, sw_eq]
    have e : m4.w 90 = m3.g .x6 := (k4.w _ (by omega)).trans (by simp only [M.put, ite_true])
    rw [e]
    exact congrArg (· + _) a4
  · have f1 := ((k1.mono (rs' := nR) (W' := dgW) (by decide) fun _ h => absurd h id).trans k2 (by decide) fun _ h => .inr h).trans k3 (by decide) fun _ h => absurd h id
    have f2 : Kp [] (fun j => j = 90) m3 (m3.put 90 (m3.g .x6)) := ⟨fun _ _ => rfl, rfl, fun i hi => by simp only [M.put, hi, ite_false]⟩
    exact (f1.trans f2 (by simp) fun j hj => by omega).trans k4 (by decide) fun j hj => by omega

theorem index_ok {m : M} {d : Nat} (hd : d < 256) (h : m.g .x3 = BitVec.ofNat 64 d) :
    T b (.block index) m fun m' => m'.g .x1 = BitVec.ofNat 64 (mag d) - 1 ∧ Kp [.x1, .x2] nW m m' := by
  refine T.run rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · show ((((m.g .x3 ^^^ (0#64 - m.g .x3 >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = _
    rw [h]; exact VG.Proof.Fe58.AArch64.Comb.mag_bv d hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

/-- The table of a digit. -/
theorem table_ok {m : M} {c : Nat} (h : m.ln 0 = BitVec.ofNat 64 c) (hc : 1 ≤ c ∧ c ≤ 56) :
    T b (.block table) m fun m' => m'.g .x16 = m.e.sy "VG_P384_COMB" + BitVec.ofNat 64 (6144 * min (56 - c) 54) ∧ Kp [.x16, .x2] nW m m' := by
  have e : ∀ c < 57, 1 ≤ c → (56#64 - (BitVec.ofNat 64 c + (BitVec.ofNat 64 c - 2#64) >>> 63)) * 6144#64 = BitVec.ofNat 64 (6144 * min (56 - c) 54) := by decide +kernel
  refine T.run rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · show (56#64 - (m.ln 0 + (m.ln 0 - 2#64) >>> 63)) * 6144#64 + m.e.sy "VG_P384_COMB" = _
    rw [h, e c (by omega) hc.1, BitVec.add_comm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

/-- The first four entries. -/
theorem start_ok {m : M} {τ : Addr} {x : BitVec 64} (H : Tn 6144 b m.e τ) (hT : m.g .x16 = τ) (hx : m.g .x1 = x) :
    T b (.block Comb.start) m fun m' => Sp b τ x 4 m' ∧ m'.g .x16 = τ + BitVec.ofNat 64 (96 * 4) ∧ Kv [.x16, .x2] (.v24 :: spV) nW m m' := by
  unfold Comb.start
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1, (((m.set .x2 1#64).setV .v24 (dup2 x)).setV .v20 (dup2 1)).setV .v19 0 = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm, ← hx]; rfl) ?_)
  have k1 : Kv [.x16, .x2] (.v24 :: spV) nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ?_, fun _ _ => rfl⟩
    simp only [List.cons_append, List.mem_cons, not_or] at hr
    simp only [M.setV, hr.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, ite_false]
    rfl
  have t1 : m1.g .x16 = τ + BitVec.ofNat 64 (96 * 0) := by rw [← hm, ← hT]; exact (BitVec.add_zero _).symm
  have a1 : m1.v .v24 = dup2 x := by rw [← hm]; rfl
  have b1 : m1.v .v20 = dup2 1 := by rw [← hm]; rfl
  have c1 : m1.v .v19 = dup2 (BitVec.ofNat 64 0) := by rw [← hm]; exact (M.vs _ _ _).trans (by decide : (0 : BitVec 128) = dup2 (BitVec.ofNat 64 0))
  have e1 : m1.e = m.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (VG.Proof.Fe58.AArch64.T.eachI (fun i m' => m'.g = m1.g ∧ (∀ r, (∀ n < 6, r ≠ Q n) → m'.v r = m1.v r) ∧ (∀ n < i, m'.v (Q n) = 0) ∧ m'.w = m1.w ∧ m'.e = m1.e ∧ i ≤ 6)
    (fun i hi m' ⟨g, v, q, w, e, _⟩ => ⟨m'.setV (Q i) 0, rfl, g, fun r hr => (M.vn _ _ (hr i hi)).trans (v r hr), fun n hn => ?_, w, e, hi⟩)
      ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, by decide⟩) fun m2 ⟨g2, v2, q2, w2, e2, _⟩ => ?_)
  · by_cases e : n = i
    · subst e; exact M.vs _ _ _
    · exact (M.vn _ _ (Q_ne n (by omega) i hi e)).trans (q n (by omega))
  have I0 : Se τ x 0 m2 := ⟨(v2 _ (by decide)).trans a1, (v2 _ (by decide)).trans c1, (v2 _ (by decide)).trans b1, fun i hi => (q2 i hi).trans (ite_eq_right (Nat.not_lt_zero _)).symm⟩
  refine T.app (T.mono (sel_ok (n := 4) (e := 0) (by rw [e2, e1]; exact H) (by decide) (by rw [g2]; exact t1) I0) fun m3 ⟨I3, k3⟩ => ?_)
  have g0 : m3.g .x16 + 384#64 = τ + BitVec.ofNat 64 (96 * 4) := by rw [k3.g, g2, t1]; exact congrArg (· + _) (BitVec.add_zero _)
  have e3 : m3.e = m.e := k3.e.trans (e2.trans e1)
  refine T.run (m' := (m3.set .x16 (m3.g .x16 + 384#64)).setV .v29 (setLane (m3.v .v29) 64 1 (m3.g .x16 + 384#64))) rfl
    ⟨⟨⟨(M.vn _ _ (by decide)).trans I3.a, (M.vn _ _ (by decide)).trans I3.c, (M.vn _ _ (by decide)).trans I3.o, fun i hi => (M.vn _ _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi)).trans (I3.q i hi)⟩,
      (congrArg (BitVec.extractLsb' (64 * 1) 64) (M.vs _ _ _)).trans ((ln29 _ _ (by decide) (by decide)).trans ((ite_eq_left rfl).trans g0)), by rw [← e3] at H; exact H⟩, by simp only [M.setV, M.set, ite_true]; exact g0, ?_⟩
  refine k1.trans (rs' := [.x16]) (vs' := spV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => by show m3.w _ = _; rw [k3.w, w2]⟩ (by decide) (fun _ h => .tail _ h) fun _ h => h
  · exact (ite_eq_right fun e => hr (by rw [e]; decide)).trans (by rw [k3.g, g2])
  · exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans ((k3.v r fun h => hr (.tail _ h)).trans (v2 r fun n hn e => hr (by rw [e]; exact .tail _ (Q_mem hn))))

/-- The mask for a digit that is zero. -/
theorem zero_ok {m : M} (h0 : m.g .x0 = b) {k : Nat} (hk : k ≤ 64) (h : m.g .x1 = BitVec.ofNat 64 k - 1) :
    T b (.block zero) m fun m' => m'.w 97 = (if k = 0 then BitVec.allOnes 64 else 0) ∧ Kp [.x1, .x2] (fun j => j = 97) m m' := by
  have e : ∀ k < 65, 0#64 - (BitVec.ofNat 64 k - 1) >>> 63 = if k = 0 then BitVec.allOnes 64 else 0 := by decide
  have hz : m.ix b .x0 ZR = some 97 := ix_at (b := b) (n := .x0) (u := 0) (o := 776) (h0.trans (BitVec.add_zero b).symm) 97 rfl (by decide)
  have ez := e k (by omega)
  rw [← h] at ez
  refine T.cons rfl (T.cons rfl (T.cons rfl (T.cons (m' := (((m.set .x2 (m.g .x1 >>> 63)).set .x1 0#64).set .x2 (0#64 - m.g .x1 >>> 63)).put 97 (0#64 - m.g .x1 >>> 63)) ?_ (T.nil ⟨?_, fun r hr => ?_, rfl, fun i hi => ?_⟩))))
  · exact (congrArg (Option.map _) hz).trans rfl
  · rw [← ez]; simp only [M.put, ite_true]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.put, M.set, hr, ite_false]
  · simp only [M.put, hi, ite_false]; rfl

/-! ## The entry -/

/-- The entry selected, in slots 10 and 11. -/
theorem ent_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (([.addImm .x .x16 .x0 480] : List Instr) ++ (List.range 6).map fun i => .strq (Q i) .x16 (16 * i))) m fun m' =>
      (∀ i < 6, m'.w (60 + 2 * i) = vdword (m.v (Q i)) 0 ∧ m'.w (60 + (2 * i + 1)) = vdword (m.v (Q i)) 1) ∧ Kp [.x16] entW m m' := by
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m.set .x16 (m.g .x0 + 480#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g .x16 = b + BitVec.ofNat 64 (8 * 60) := by rw [← hm, ← h0]; rfl
  have k4 : Kp [.x16] nW m m4 := by rw [← hm]; exact kp_set _ _ _
  clear hm
  refine T.mono (VG.Proof.Fe58.AArch64.T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m.v ∧ (∀ j, ¬ entW j → m'.w j = m.w j) ∧
      (∀ n < i, m'.w (60 + 2 * n) = vdword (m.v (Q n)) 0 ∧ m'.w (60 + (2 * n + 1)) = vdword (m.v (Q n)) 1))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (60 + 2 * i) (vdword (m'.v (Q i)) 0)).put (60 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, k4.v, fun j _ => k4.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ⟨q5, fun r hr => by rw [g5]; exact k4.g r hr, v5, w5⟩
  · have t := (congrFun g .x16).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · rw [v]
    by_cases h : n = i
    · subst h
      exact ⟨(ite_eq_right (by omega)).trans (ite_eq_left rfl), ite_eq_left rfl⟩
    · exact ⟨(ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).1), (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).2)⟩

/-- The number at `u` in the table. -/
abbrev tw (E : Env) (τ : Addr) (u : Nat) : Nat := wv (fun i => E.o.readW (τ + BitVec.ofNat 64 (u + 8 * i)) 64) 0 6

theorem tq_w {E : Env} {τ : Addr} {x : BitVec 64} {e i : Nat} (h : x.toNat < e) :
    vdword (tq E τ x e i) 0 = E.o.readW (τ + BitVec.ofNat 64 (96 * x.toNat + 8 * (2 * i))) 64 ∧
    vdword (tq E τ x e i) 1 = E.o.readW (τ + BitVec.ofNat 64 (96 * x.toNat + 8 * (2 * i + 1))) 64 := by
  unfold tq
  rw [ite_eq_left h, read16_dwords, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨by rw [← Nat.mul_assoc], by rw [Nat.mul_add 8, ← Nat.mul_assoc, ← Nat.add_assoc]⟩

theorem wv_shift {w w' : Nat → BitVec 64} : ∀ {k u v : Nat}, (∀ j < k, w (u + j) = w' (v + j)) → wv w u k = wv w' v k
  | 0, _, _, _ => rfl
  | k + 1, u, v, h => by
    have h0 := h 0 (Nat.succ_pos k)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [wv, wv, h0, wv_shift (u := u + 1) (v := v + 1) fun j hj => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]; exact h (j + 1) (by omega)]

/-- The numbers of a table are at most `p`. -/
def Le (E : Env) (τ : Addr) : Prop := ∀ e < 64, tw E τ (96 * e) ≤ p ∧ tw E τ (96 * e + 48) ≤ p

/-- The digit's point, from the entry selected. -/
structure Entry (C : Curve) (τ : Addr) (d : Nat) (m m' : M) : Prop where
  bd : Bd [10, 11] m'
  x : mag d ≠ 0 → ev C.p m' 10 = Fin.ofNat C.p (tw m.e τ (96 * (mag d - 1)))
  y : mag d ≠ 0 → ev C.p m' 11 = sgn (decide (d / 128 = 1)) (Fin.ofNat C.p (tw m.e τ (96 * (mag d - 1) + 48)))
  kp : Kp dgR entW m m'

/-- A slot's `y` negated, or not. -/
theorem neg_fe (H : Crv C) {y y' : Nat} {c : Prop} [Decidable c] (hy : y ≤ p) (h : y' = if c then p - y else y) :
    y' ≤ p ∧ Fin.ofNat C.p y' = if c then -Fin.ofNat C.p y else Fin.ofNat C.p y := by
  subst h
  split
  · refine ⟨Nat.sub_le _ _, ?_⟩
    have e : Fin.ofNat C.p (p - y) + Fin.ofNat C.p y = 0 := by
      rw [← fa, Nat.sub_add_cancel hy, ← H.p]
      exact Fin.ext (Nat.mod_self _)
    grind
  · exact ⟨hy, rfl⟩

theorem finish_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) {τ : Addr} (hL : Le m.e τ) {d : Nat} (hd : d < 256) (hw : m.w 96 = BitVec.ofNat 64 d)
    (hq : ∀ i < 6, m.v (Q i) = tq m.e τ (BitVec.ofNat 64 (mag d) - 1) 64 i) : T b (.block finish) m (Entry C τ d m) := by
  unfold finish
  rw [List.append_assoc]
  refine T.app (T.mono (ent_ok h0) fun m1 ⟨q1, k1⟩ => ?_)
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have hm := mag_le hd
  have hx : (BitVec.ofNat 64 (mag d) - 1).toNat = if mag d = 0 then 2 ^ 64 - 1 else mag d - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    show (2 ^ 64 - 1 + _) % 2 ^ 64 = _
    split <;> omega
  have l0 (h : mag d = 0) (i : Nat) (hi : i < 12) : m1.w (60 + i) = 0 := by
    rw [ite_eq_left h] at hx
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega), tq, ite_eq_right (by omega)] at q
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2
  have l1 (h : mag d ≠ 0) (i : Nat) (hi : i < 12) : m1.w (60 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (96 * (mag d - 1) + 8 * i)) 64 := by
    rw [ite_eq_right h] at hx
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega)] at q
    have w := tq_w (E := m.e) (τ := τ) (x := BitVec.ofNat 64 (mag d) - 1) (e := 64) (i := i / 2) (by omega)
    rw [hx] at w
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1.trans w.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2.trans w.2
  have s1 (n : Nat) (hn : n < 2) : sl m1 (10 + n) = if mag d = 0 then 0 else tw m.e τ (96 * (mag d - 1) + 48 * n) := by
    rw [sl6 _ (by omega)]
    split
    · rename_i h
      have z (j : Nat) (hj : j < 6) : m1.w (6 * (10 + n) + j) = 0 := (congrArg m1.w (by omega)).trans (l0 h (6 * n + j) (by omega))
      have z0 := z 0 (by decide)
      rw [Nat.add_zero] at z0
      simp only [wv, Nat.add_assoc, Nat.reduceAdd, z0, z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide), z 5 (by decide)]
      rfl
    · rename_i h
      exact wv_shift fun j hj => (congrArg m1.w (by omega)).trans ((l1 h (6 * n + j) (by omega)).trans (congrArg (fun k => m.e.o.readW (τ + BitVec.ofNat 64 k) 64) (by omega)))
  have b1 (n : Nat) (hn : n < 2) : sl m1 (10 + n) ≤ p := by
    rw [s1 n hn]
    split
    · exact Nat.zero_le _
    · have := hL (mag d - 1) (by omega)
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact this.1
      · exact this.2
  have hz : m1.ix b .x0 DG = some 96 := DG_ix x1
  have w1 : m1.w 96 = BitVec.ofNat 64 d := (k1.w _ (by omega)).trans hw
  refine T.app (T.cons (m' := m1.set .x3 (BitVec.ofNat 64 d)) (by simp only [ex, hz, Option.map_some, w1]) (T.run (m' := (m1.set .x3 (BitVec.ofNat 64 d)).set .x3 (BitVec.ofNat 64 d >>> 7)) rfl ?_))
  obtain ⟨m2, hm2⟩ : ∃ m2, (m1.set .x3 (BitVec.ofNat 64 d)).set .x3 (BitVec.ofNat 64 d >>> 7) = m2 := ⟨_, rfl⟩
  have g2 : (m2.g .x3).toNat = d / 128 := by
    rw [← hm2]
    exact (BitVec.toNat_ushiftRight ..).trans ((Nat.shiftRight_eq_div_pow ..).trans (congrArg (· / 2 ^ 7) (Nat.mod_eq_of_lt (by omega))))
  have k2 : Kp [.x3] nW m1 m2 := by rw [← hm2]; exact (kp_set m1 .x3 _).trans (kp_set (m1.set .x3 (BitVec.ofNat 64 d)) .x3 _) (fun _ h => h) fun _ h => h
  rw [hm2]
  clear hm2
  have s2 (n : Nat) : sl m2 n = sl m1 n := sl_congr (funext fun i => k2.w i id)
  refine T.mono (negY_ok ((k2.g _ (by decide)).trans x1) (by rw [← sl6 m2 (n := 11) (by decide), s2]; exact b1 1 (by decide))) fun m3 ⟨e3, k3⟩ => ?_
  rw [← sl6 m2 (n := 11) (by decide), ← sl6 m3 (n := 11) (by decide), s2, g2] at e3
  have s3 : sl m3 10 = sl m1 10 := (sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans (s2 10)
  obtain ⟨f1, f2⟩ := neg_fe H (b1 1 (by decide)) e3
  refine ⟨fun n hn _ => ?_, fun h => ?_, fun h => ?_, ((k1.mono (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id).trans k3 (fun _ h => h) fun i hi => by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [s3]; exact b1 0 (by decide)
    · exact f1
  · have := s1 0 (by decide)
    rw [ite_eq_right h] at this
    exact congrArg (Fin.ofNat C.p) (s3.trans this)
  · have := s1 1 (by decide)
    rw [ite_eq_right h] at this
    refine f2.trans ?_
    rw [this, sgn]
    by_cases c : d / 128 = 1
    · simp [c]
    · simp [c, show ¬ 1 ≤ d / 128 by omega]

abbrev accW : Nat → Prop := fun j => j < 24

/-- The sum taken, unless the digit is zero. -/
theorem take_ok {m : M} (h0 : m.g .x0 = b) (z : Prop) [Decidable z] (hz : m.w 97 = if z then BitVec.allOnes 64 else 0) :
    T b (.block take) m fun m' => (∀ j < 24, m'.w j = if z then m.w j else m.w (24 + j)) ∧ Kv [.x1, .x2] [.v17, .v18, .v21] accW m m' := by
  unfold take
  obtain ⟨m1, hm⟩ : ∃ m1 : M, ((m.set .x2 (m.w 97)).setV .v18 (if z then BitVec.allOnes 128 else 0)).set .x1 (m.g .x0 + 192#64) = m1 := ⟨_, rfl⟩
  have ed : dup2 (m.w 97) = if z then BitVec.allOnes 128 else 0 := by rw [hz]; split <;> decide
  have hi : m.ix b .x0 ZR = some 97 := ix_at (b := b) (n := .x0) (u := 0) (o := 776) (h0.trans (BitVec.add_zero b).symm) 97 rfl (by decide)
  refine T.app (T.cons (m' := m.set .x2 (m.w 97)) (by simp only [ex, hi, Option.map_some]) (T.run (m' := m1) (by rw [← hm, ← ed]; rfl) ?_))
  have k1 : Kv [.x1, .x2] [.v17, .v18, .v21] nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.1, hr.2, ite_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.2.1, ite_false]
  have t0 : m1.g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [← hm]; exact h0.trans (BitVec.add_zero b).symm
  have t1 : m1.g .x1 = b + BitVec.ofNat 64 (8 * 24) := by rw [← hm, ← h0]; rfl
  have v1 : m1.v .v18 = if z then BitVec.allOnes 128 else 0 := by rw [← hm]; rfl
  clear hm
  refine T.mono (VG.Proof.Fe58.AArch64.T.each (fun i m' => (∀ j < 24, m'.w j = if j < 2 * i then (if z then m.w j else m.w (24 + j)) else m.w j) ∧ m'.g = m1.g ∧ m'.v .v18 = m1.v .v18 ∧
      Kv [.x1, .x2] [.v17, .v18, .v21] accW m m') (fun i hi m' ⟨q, g, v, k⟩ => ?_) ⟨fun j _ => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact k1.w _ id, rfl, rfl, k1.mono' (fun _ h => h) fun _ h => absurd h id⟩)
    fun m' ⟨q, _, _, k⟩ => ⟨fun j hj => (q j hj).trans (ite_eq_left hj), k⟩
  have a0 := (congrFun g .x0).trans t0
  have a1 := (congrFun g .x1).trans t1
  let x := ofVDwords (m'.w (0 + 2 * i)) (m'.w (0 + (2 * i + 1)))
  let y := ofVDwords (m'.w (24 + 2 * i)) (m'.w (24 + (2 * i + 1)))
  let m2 := ((m'.setV .v21 x).setV .v17 y).setV .v21 (if z then x else y)
  refine T.cons (m' := m'.setV .v21 x) ?_ (T.cons (m' := (m'.setV .v21 x).setV .v17 y) ?_ (T.cons (m' := m2) ?_
    (T.cons (m' := (m2.put (0 + 2 * i) (vdword (if z then x else y) 0)).put (0 + (2 * i + 1)) (vdword (if z then x else y) 1)) ?_ (T.nil ⟨fun j hj => ?_, g, ?_, ?_⟩))))
  · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0 (2 * i + 1) (by omega) (by omega)]
    rfl
  · have a1' : (m'.setV .v21 x).g .x1 = b + BitVec.ofNat 64 (8 * 24) := a1
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a1' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a1' (2 * i + 1) (by omega) (by omega)]
    rfl
  · have e18 : ((m'.setV .v21 x).setV .v17 y).v .v18 = if z then BitVec.allOnes 128 else 0 := (v.trans v1)
    simp only [ex, VOp.eval, M.st, Option.map_some, e18, M.vs, M.vn _ _ (show VReg.v21 ≠ .v17 by decide), bif_mask]
    rfl
  · have a0' : m2.g .x0 = b + BitVec.ofNat 64 (8 * 0) := a0
    have e21 : m2.v .v21 = if z then x else y := M.vs _ _ _
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0' (2 * i + 1) (by omega) (by omega), e21]
  · have o (n : Nat) (hn : 2 * i ≤ n) (hn' : n < 24) : m'.w n = m.w n := (q n hn').trans (ite_eq_right (by omega))
    have o' (n : Nat) (hn' : n < 24) : m'.w (24 + n) = m.w (24 + n) := k.w _ (by omega)
    have e : ((m2.put (0 + 2 * i) (vdword (if z then x else y) 0)).put (0 + (2 * i + 1)) (vdword (if z then x else y) 1)).w j =
      if j = 2 * i + 1 then vdword (if z then x else y) 1 else if j = 2 * i then vdword (if z then x else y) 0 else m'.w j := by simp only [M.put, Nat.zero_add]; rfl
    rw [e]
    by_cases h1 : j = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
      rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
      by_cases hc : z
      · simp only [hc, ite_true, x, Nat.zero_add]; exact vdword_ofVDwords_1 _ _
      · simp only [hc, ite_false]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : j = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
        rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
        by_cases hc : z
        · simp only [hc, ite_true, x, Nat.zero_add]; exact vdword_ofVDwords_0 _ _
        · simp only [hc, ite_false]; exact vdword_ofVDwords_0 _ _
      · refine (ite_eq_right (by omega)).trans ((q j hj).trans (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl))
  · exact Eq.trans rfl v
  · refine ⟨k.g, fun r hr => ?_, fun j hj => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (k.w j hj))⟩
    have h := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (((M.vn _ _ h.2.2).trans (M.vn _ _ h.1)).trans (M.vn _ _ h.2.2)).trans (k.v r hr)

/-! ## A digit's point -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j)

/-- The next digit, and its selection started. -/
structure Hd (b : Addr) (S c : Nat) (m m' : M) : Prop where
  sp : Sp b (tau m.e (min (56 - c) 54)) (BitVec.ofNat 64 (mag (S % 256)) - 1) 4 m'
  p : m'.g .x16 = tau m.e (min (56 - c) 54) + BitVec.ofNat 64 (96 * 4)
  w : m'.w 96 = BitVec.ofNat 64 (S % 256)
  s : sw m' = S / 128
  e : m'.e = m.e
  kp : Kv nR (.v24 :: spV) dgW m m'

theorem sw_congr {m m' : M} (h : ∀ i, 84 ≤ i → i < 91 → m'.w i = m.w i) : sw m' = sw m := VG.Proof.P384.AArch64.wv_congr h

theorem head_ok {m : M} (h0 : m.g .x0 = b) (H : ∀ j < 55, Tn 6144 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b (.block (Comb.digit ++ index ++ table ++ Comb.start)) m (Hd b (sw m) c m) := by
  simp only [List.append_assoc]
  have hd : sw m % 256 < 256 := Nat.mod_lt _ (by decide)
  refine T.app (T.mono (T.env' (Comb.digit_ok h0)) fun m1 ⟨⟨b1, w1, s1, k1⟩, e1⟩ => ?_)
  refine T.app (T.mono (T.env' (index_ok hd b1)) fun m2 ⟨⟨b2, k2⟩, e2⟩ => ?_)
  have l2 : m2.ln 0 = BitVec.ofNat 64 c := (congrArg (BitVec.extractLsb' (64 * 0) 64) ((congrFun k2.v _).trans (congrFun k1.v _))).trans hl
  refine T.app (T.mono (T.env' (table_ok l2 hc)) fun m3 ⟨⟨t3, k3⟩, e3⟩ => ?_)
  have e3' : m3.e = m.e := e3.trans (e2.trans e1)
  have t3' : m3.g .x16 = tau m.e (min (56 - c) 54) := by rw [t3, e2, e1]
  refine T.mono (T.env' (Comb.start_ok (by rw [e3']; exact H _ (by omega)) t3' ((k3.g _ (by decide)).trans b2))) fun m4 ⟨⟨I, p4, k4⟩, e4⟩ => ?_
  have f1 := ((k1.mono (rs' := nR) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id).trans k3 (by decide) fun _ h => absurd h id
  exact ⟨I, p4, (k4.w _ id).trans ((k3.w _ id).trans ((k2.w _ id).trans w1)), (sw_congr fun i _ _ => (k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id))).trans s1, e4.trans e3',
    (f1.kv (.v24 :: spV)).trans k4 (by decide) (fun _ h => h) fun _ h => absurd h id⟩

abbrev ptR : List Reg := .x30 :: nR
abbrev ptW : Nat → Prop := fun j => entW j ∨ dgW j

/-- The digit's point, in slots 10 and 11. -/
structure Pt (b : Addr) (C : Curve) (S c : Nat) (m m' : M) : Prop where
  bd : Bd [10, 11] m'
  x : mag (S % 256) ≠ 0 → ev C.p m' 10 = Fin.ofNat C.p (tw m.e (tau m.e (min (56 - c) 54)) (96 * (mag (S % 256) - 1)))
  y : mag (S % 256) ≠ 0 → ev C.p m' 11 = sgn (decide (S % 256 / 128 = 1)) (Fin.ofNat C.p (tw m.e (tau m.e (min (56 - c) 54)) (96 * (mag (S % 256) - 1) + 48)))
  w : m'.w 96 = BitVec.ofNat 64 (S % 256)
  s : sw m' = S / 128
  e : m'.e = m.e
  kp : Kv ptR (.v24 :: spV) ptW m m'

/-- The other 60 entries. -/
theorem selL_ok {τ : Addr} {x : BitVec 64} {m2 : M} (hTn : Tn 6144 b m2.e τ) (t2 : m2.g .x2 = BitVec.ofNat 64 6) (p2 : m2.g .x16 = τ + BitVec.ofNat 64 (96 * 4)) (S2 : Se τ x 4 m2) :
    T b (.loop (.block (sel .x16 10 ++ ([.addImm .x .x16 .x16 960, .subImm .x .x2 .x2 1] : List Instr))) (.nonzero .x .x2)) m2 fun m' => Se τ x 64 m' ∧ m'.e = m2.e ∧ Kv [.x16, .x2] selV nW m2 m' := by
  refine T.loop (fun i m' => i ≤ 6 ∧ m'.g .x2 = BitVec.ofNat 64 i ∧ m'.g .x16 = τ + BitVec.ofNat 64 (96 * (64 - 10 * i)) ∧ Se τ x (64 - 10 * i) m' ∧ m'.e = m2.e ∧ Kv [.x16, .x2] selV nW m2 m')
    (n := 5) (fun i m' ⟨hi, t, p, I, e, k⟩ => ?_) (fun m3 ⟨_, _, _, S3, e3, k3⟩ => ⟨S3, e3, k3⟩) ⟨by decide, t2, p2, S2, rfl, Kv.refl _ _ _ _⟩
  refine T.app (T.mono (sel_ok (n := 10) (by rw [e]; exact hTn) (by omega) p I) fun m'' ⟨J, v⟩ => ?_)
  have t' : m''.g .x2 - 1#64 = BitVec.ofNat 64 i := by
    rw [v.g, t]
    exact (by decide : ∀ i < 6, BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i) i (by omega)
  obtain ⟨m4, hm⟩ : ∃ m4, (m''.set .x16 (m''.g .x16 + 960#64)).set .x2 (m''.g .x2 - 1#64) = m4 := ⟨_, rfl⟩
  refine T.run (m' := m4) (by rw [← hm]; rfl) ?_
  have g4 : m4.g .x2 = BitVec.ofNat 64 i := by rw [← hm]; exact t'
  have e5 : 64 - 10 * (i + 1) + 10 = 64 - 10 * i := by omega
  rw [e5] at J
  refine ⟨⟨by omega, g4, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hm]
    show m''.g .x16 + BitVec.ofNat 64 (96 * 10) = _
    rw [v.g, p, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, e5]
  · rw [← hm]; exact ⟨J.a, J.c, J.o, J.q⟩
  · rw [← hm]; exact v.e.trans e
  · refine k.trans (rs' := [.x16, .x2]) (vs' := selV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun j _ => ?_⟩ (fun _ h => h) (fun _ h => h) fun _ h => h
    · rw [← hm]; exact ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (congrFun v.g r)
    · rw [← hm]; exact v.v r hr
    · rw [← hm]; exact congrFun v.w j
  · rw [g4]
    exact (by decide : ∀ i < 6, BitVec.ofNat 64 i = 0 ↔ i = 0) i (by omega)

theorem point_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) (hT : ∀ j < 55, Tn 6144 b m.e (tau m.e j) ∧ Le m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b point m (Pt b C (sw m) c m) := by
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kp ptR nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), vn, fun _ _ => by rw [wn]⟩
  have es : sw n = sw m := by unfold sw; rw [wn]
  refine T.seq ?_
  rw [← es]
  have hd : sw n % 256 < 256 := Nat.mod_lt _ (by decide)
  have ln : n.ln 0 = BitVec.ofNat 64 c := by unfold M.ln; rw [vn]; exact hl
  refine T.app (T.mono (head_ok (c := c) ((k0.g _ (by decide)).trans h0) (by rw [en]; exact fun j hj => (hT j hj).1) hc ln) fun m1 h1 => ?_)
  generalize sw n = S at *
  generalize hτ : tau n.e (min (56 - c) 54) = τ at *
  have hm' : tau m.e (min (56 - c) 54) = τ := by rw [← hτ, en]
  have hTn : Tn 6144 b n.e τ ∧ Le n.e τ := by rw [en, ← hm']; exact hT _ (by omega)
  obtain ⟨x, hx⟩ : ∃ x, BitVec.ofNat 64 (mag (S % 256)) - 1 = x := ⟨_, rfl⟩
  obtain ⟨I, p1, w1, s1, e1, k1⟩ := h1
  rw [hτ] at p1
  rw [hτ, hx] at I
  refine T.run (m' := m1.set .x2 6#64) rfl ?_
  have S2 : Se τ x 4 (m1.set .x2 6#64) := ⟨I.s.a, I.s.c, I.s.o, I.s.q⟩
  have k2 : Kp [.x2] nW m1 (m1.set .x2 6#64) := kp_set m1 .x2 6#64
  refine T.seq (T.mono (selL_ok (by rw [show (m1.set .x2 6#64).e = n.e from e1]; exact hTn.1) rfl p1 S2) fun m3 ⟨S3, e3', k3⟩ => ?_)
  have e3 : m3.e = n.e := e3'.trans e1
  have f2 : Kv nR (.v24 :: spV) dgW n m3 := (k1.trans (k2.kv []) (by decide) (by simp) fun _ h => absurd h id).trans k3 (by decide) (fun _ h => .tail _ (.tail _ h)) fun _ h => absurd h id
  have w3 (j : Nat) : m3.w j = m1.w j := (k3.w _ id).trans (k2.w _ id)
  refine T.mono (T.env' (finish_ok H (d := S % 256) (τ := τ) ((f2.g _ (by decide)).trans ((k0.g _ (by decide)).trans h0)) (by rw [e3]; exact hTn.2) hd ((w3 _).trans w1) fun i hi => ?_)) fun m5 ⟨r, e5⟩ =>
    ⟨(r.kp.g _ (by decide)).trans (f2.g _ (by decide)), r.bd, ?_, ?_, (r.kp.w _ (by omega)).trans ((w3 _).trans w1),
    (sw_congr fun i _ _ => (r.kp.w _ (by omega)).trans (w3 _)).trans s1, e5.trans (e3.trans en), ?_⟩
  · rw [hx]; exact S3.q i hi
  · rw [hm']; intro h; have := r.x h; rwa [e3, en] at this
  · rw [hm']; intro h; have := r.y h; rwa [e3, en] at this
  · exact (((k0.kv (.v24 :: spV)).mono' (W' := ptW) (fun _ h => h) fun _ h => absurd h id).trans f2 (fun _ h => .tail _ h) (fun _ h => h) fun _ h => .inr h).trans (r.kp.kv []) (by decide) (by simp) fun _ h => .inl h

/-! ## The loop -/

/-- The comb's tables, with the entries `xy`. -/
structure Tbs (b : Addr) (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (E : Env) : Prop where
  tn : ∀ j < 55, Tn 6144 b E (tau E j) ∧ Le E (tau E j)
  x : ∀ j < 55, ∀ e < 64, Fin.ofNat C.p (tw E (tau E j) (96 * e)) = (xy j e).1
  y : ∀ j < 55, ∀ e < 64, Fin.ofNat C.p (tw E (tau E j) (96 * e + 48)) = (xy j e).2

/-- A digit's entry is the digit's multiple. -/
theorem ent_r {kmax k : Nat} {xy : Nat → Nat → Fe C × Fe C} (h : Hyp C 55 kmax xy k) {E : Env} (t : Tbs b C xy E) {j : Nat} (hj : j < 55) {X Y : Fe C}
    (hX : mag (dS (2 * k) j % 256) ≠ 0 → X = Fin.ofNat C.p (tw E (tau E j) (96 * (mag (dS (2 * k) j % 256) - 1))))
    (hY : mag (dS (2 * k) j % 256) ≠ 0 → Y = sgn (decide (dS (2 * k) j % 256 / 128 = 1)) (Fin.ofNat C.p (tw E (tau E j) (96 * (mag (dS (2 * k) j % 256) - 1) + 48)))) :
    bmag 7 k j ≠ 0 → Rep C X Y 1 (bentry C 7 k j) := fun h0 => by
  rw [mag_b] at hX hY
  have e := h.ent hj h0
  have ee : ei k j = bmag 7 k j - 1 := ite_eq_right h0
  have := ei_lt k j
  rw [ee] at e this
  rw [hX h0, t.x j hj _ this, hY h0, t.y j hj _ this, show dS (2 * k) j % 256 / 128 = bcar 7 k (j + 1) from (dbits_car k j).1.symm]
  exact e

theorem Acc.sm {n o : Nat} {A : J3 C.p} {m m' : M} (h : Acc n A m) (s : ∀ t < 4, sl m' (o + t) = sl m (n + t)) : Acc o A m' :=
  ⟨(ev_w (s 0 (by decide))).trans h.x, (ev_w (s 1 (by decide))).trans h.y, (ev_w (s 2 (by decide))).trans h.zz, (ev_w (s 3 (by decide))).trans h.zzz, fun j hj => s j hj ▸ h.le j hj⟩

abbrev bdV : List VReg := .v30 :: .v21 :: .v24 :: spV
abbrev bdW : Nat → Prop := fun j => j < 91 ∨ j = 96 ∨ j = 97

/-- With `i` rounds left. -/
structure LI (b : Addr) (C : Curve) (V : Prop) (S k : Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  x0 : m.g .x0 = b
  l0 : m.ln 0 = BitVec.ofNat 64 i
  l1 : m.ln 1 = m₀.ln 1
  hi : i ≤ 54
  e : m.e = m₀.e
  a : ∃ A : J3 C.p, Acc 0 A m ∧ (V → InvJ C A.X A.Y A.Z (zmul (bpart 7 k (55 - i)) (G C)))
  bd : Bd [10, 11] m
  r : V → 1 ≤ i → bmag 7 k (55 - i) ≠ 0 → Rep C (ev C.p m 10) (ev C.p m 11) 1 (bentry C 7 k (55 - i))
  z : m.w 97 = if mag (dS S (55 - i) % 256) = 0 then BitVec.allOnes 64 else 0
  s : sw m = dS S (56 - i)
  fr : Kv stepR bdV bdW m₀ m

theorem Bd.sm {m m' : M} (h : Bd [10, 11] m) (a : ∀ n, 10 ≤ n → n < 12 → sl m' n = sl m n) : Bd [10, 11] m' := fun n hn h8 => by
  rw [a n (by revert n; decide) (by revert n; decide)]
  exact h n hn h8

theorem body_ok (H : Crv C) {kmax S k : Nat} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} (hV : V → Hyp C 55 kmax xy k ∧ S = 2 * k) {m₀ m : M} (t : Tbs b C xy m₀.e) {i : Nat} (I : LI b C V S k m₀ (i + 1) m) :
    T b Comb.body m fun m' => LI b C V S k m₀ i m' ∧ (m'.g .x16 = 0 ↔ i = 0) := by
  have hi := I.hi
  refine T.seq (T.mono (head_ok (c := i + 1) I.x0 (by rw [I.e]; exact fun j hj => (t.tn j hj).1) (by omega) I.l0) fun m1 h1 => ?_)
  obtain ⟨A, hA, hP⟩ := I.a
  have x1 : m1.g .x0 = b := (h1.kp.g _ (by decide)).trans I.x0
  have s1 (n : Nat) (hn : n < 14) (h8 : n ≠ 8) : sl m1 n = sl m n := sl_w h8 fun i _ _ => h1.kp.w i (by omega)
  have hA1 : Acc 0 A m1 := hA.sm fun t _ => s1 _ (by omega) (by omega)
  have b1 : Bd [10, 11] m1 := Bd.sm I.bd fun n _ _ => s1 n (by omega) (by omega)
  refine T.seq (T.mono (T.env' (madd_ok H x1 h1.sp hA1 b1)) fun m2 ⟨⟨a2, I2, k2⟩, e2⟩ => ?_)
  rw [ev_w (q := C.p) (s1 10 (by decide) (by decide)), ev_w (q := C.p) (s1 11 (by decide) (by decide))] at a2
  simp only [List.append_assoc]
  have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans x1
  have hz : m2.w 97 = if mag (dS S (55 - (i + 1)) % 256) = 0 then BitVec.allOnes 64 else 0 := (k2.w _ (by omega)).trans ((h1.kp.w _ (by omega)).trans I.z)
  refine T.app (T.mono (T.env' (take_ok x2 _ hz)) fun m3 ⟨⟨a3, k3⟩, e3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans x2
  have w3 (j : Nat) (h1' : 84 ≤ j) : m3.w j = m1.w j := (k3.w _ (by omega)).trans (k2.w _ (by omega))
  have hS : sw m = dS S (55 - i) := by rw [I.s]; exact congrArg (dS S) (by omega)
  have hd : dS S (55 - i) % 256 < 256 := Nat.mod_lt _ (by decide)
  have w1 := h1.w
  have q3 := I2.s.q
  rw [hS] at w1 q3
  obtain ⟨m4, hm⟩ : ∃ m4, m3.set .x3 (BitVec.ofNat 64 (dS S (55 - i) % 256)) = m4 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := m4) ?_ (T.nil ?_))
  · simp only [ex, DG_ix x3, Option.map_some, w3 96 (by decide), w1, hm]
  have b4 : m4.g .x3 = BitVec.ofNat 64 (dS S (55 - i) % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k4 : Kp [.x3] nW m3 m4 := by rw [← hm]; exact kp_set m3 .x3 _
  have e4 : m4.e = m3.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b4)) fun m5 ⟨⟨b5, k5⟩, e5⟩ => ?_)
  have x5 : m5.g .x0 = b := (k5.g _ (by decide)).trans ((k4.g _ (by decide)).trans x3)
  refine T.app (T.mono (T.env' (zero_ok x5 (mag_le hd) b5)) fun m6 ⟨⟨z6, k6⟩, e6⟩ => ?_)
  have x6 : m6.g .x0 = b := (k6.g _ (by decide)).trans x5
  have e6' : m6.e = m2.e := e6.trans (e5.trans (e4.trans e3))
  have v6 : m6.v = m3.v := k6.v.trans (k5.v.trans k4.v)
  have w6 (j : Nat) (hj : j ≠ 97) : m6.w j = m3.w j := (k6.w _ hj).trans ((k5.w _ id).trans (k4.w _ id))
  have em : m6.e = m.e := e6'.trans (e2.trans h1.e)
  refine T.app (T.mono (T.env' (finish_ok H (τ := tau m.e (min (56 - (i + 1)) 54)) x6 (by rw [em, I.e]; exact (t.tn _ (by omega)).2) hd ((w6 _ (by decide)).trans ((w3 _ (by decide)).trans w1)) fun n hn => ?_)) fun m7 ⟨F, e7⟩ => ?_)
  · rw [v6, k3.v _ ((by decide : ∀ n < 6, Q n ∉ [VReg.v17, .v18, .v21]) n hn), e6']
    exact q3 n hn
  have x7 : m7.g .x0 = b := (F.kp.g _ (by decide)).trans x6
  have v7 : m7.v = m3.v := F.kp.v.trans v6
  have v30 : m7.v .v30 = m.v .v30 := (congrFun v7 _).trans ((k3.v _ (by decide)).trans ((k2.v _ (by decide)).trans (h1.kp.v _ (by decide))))
  have l7 : m7.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v30).trans I.l0
  refine T.mono (T.env' (next_ok m7 l7 (by omega))) fun m8 ⟨⟨n0, n1, nz, k8⟩, e8⟩ => ⟨?_, nz⟩
  have s8 (n : Nat) : sl m8 n = sl m7 n := sl_congr (funext fun i => k8.w i id)
  have w7 (j : Nat) (hj : ¬ entW j) (hj' : j ≠ 97) : m8.w j = m3.w j := (k8.w _ id).trans ((F.kp.w _ hj).trans (w6 _ hj'))
  have sum (v : V) : Sum C k (55 - i) (decide (mag (dS S (55 - (i + 1)) % 256) = 0)) A (A.Z * A.Z * A.Z * ev C.p m 11 - A.Y) (A.Z * A.Z * ev C.p m 10 - A.X) := by
    obtain ⟨h, rfl⟩ := hV v
    obtain ⟨t₀, ht, hn⟩ := h.ord
    have S := sum_next h.law h.am3 h.gen h.booth ht hn h.odd h.lt (j := 55 - (i + 1)) (by omega) (by omega) (hP v) (I.r v (by omega))
    rwa [show 55 - (i + 1) + 1 = 55 - i by omega, ← mag_b] at S
  refine ⟨(k8.g _ (by decide)).trans x7, n0, n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v30).trans I.l1), by omega, e8.trans (e7.trans (em.trans I.e)), ⟨_, ?_, sum⟩,
    Bd.sm F.bd fun n _ _ => s8 n, fun v h1i => ?_, ?_, ?_, ?_⟩
  · by_cases hz0 : mag (dS S (55 - (i + 1)) % 256) = 0
    · simp only [hz0, decide_true, ite_true]
      refine hA1.sm fun t ht => sl_w (by omega) fun i h1 h2 => ?_
      exact (w7 _ (by omega) (by omega)).trans ((a3 i (by omega)).trans ((ite_eq_left hz0).trans (k2.w _ (by omega))))
    · simp only [hz0, decide_false, Bool.false_eq_true, ite_false]
      refine a2.sm fun t ht => ?_
      rw [sl6 _ (by omega), sl6 _ (by omega)]
      exact wv_shift fun j hj => (w7 _ (by omega) (by omega)).trans ((a3 _ (by omega)).trans ((ite_eq_right hz0).trans (congrArg m2.w (by omega))))
  · have hj : min (56 - (i + 1)) 54 = 55 - i := by omega
    rw [ev_w (q := C.p) (s8 10), ev_w (q := C.p) (s8 11)]
    rw [hj] at F
    have F1 := F.x
    have F2 := F.y
    rw [em, I.e] at F1 F2
    obtain ⟨h, rfl⟩ := hV v
    exact ent_r h t (by omega) F1 F2
  · rw [k8.w _ id, F.kp.w _ (by omega), z6]
  · refine (sw_congr fun i _ _ => (w7 _ (by omega) (by omega)).trans (w3 _ (by omega))).trans (h1.s.trans ?_)
    rw [hS, dS_next]
    exact congrArg (dS S) (by omega)
  · have f1 := (((I.fr.trans h1.kp (by decide) (by decide) (by omega)).trans k2 (fun _ h => h) (by decide) (by omega)).trans k3 (by decide) (by decide) (by omega)).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact (((f1.trans (k5.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k6.kv []) (by decide) (by simp) (by omega)).trans (F.kp.kv []) (by decide) (by simp) (by omega)).trans k8 (by decide) (by decide) fun _ h => absurd h id

/-! ## The multiplication -/

theorem dif_arith {k n b h : Nat} (hk : k ≤ n) (e : h + k = n + 2 ^ 384 * b) (hh : h < 2 ^ 384) : h = n - k := by omega

/-- The registers before the parity's store. -/
theorem odd1_ok {m : M} (h0 : m.g .x0 = b) : T b (.block (lod tl 10 ++ (lod d6 11 ++ subs true th d6 tl))) m fun m' =>
    (rv m'.g tl = wv m.w 60 6 ∧ (wv m.w 60 6 ≤ wv m.w 66 6 → rv m'.g th = wv m.w 66 6 - wv m.w 60 6)) ∧ Kp nR nW m m' := by
  refine T.keep (W := nR) (P := fun g => rv g tl = wv m.w 60 6 ∧ (wv m.w 60 6 ≤ wv m.w 66 6 → rv g th = wv m.w 66 6 - wv m.w 60 6)) (by decide +kernel) fun s hs hm => ?_
  subst hm
  rw [WP.block_append_iff]
  refine WP.mono (lods_ok hs h0 tl (n := 10) (by decide)) fun s1 ⟨e1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (lods_ok (ar_keeps k1 hs) ((k1.gpr _ (by decide)).trans h0) d6 (n := 11) (by decide)) fun s2 ⟨e2, k2⟩ => ?_
  rw [look_keeps k1] at e2
  have e1' := (regsVal_keep k2 (rs := tl) (by decide)).trans e1
  refine WP.mono (sbn 384 th d6 tl) fun s3 ⟨e3, k3⟩ => ⟨⟨?_, fun h => ?_⟩, ((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))⟩
  · rw [← regsVal_rv]; exact (regsVal_keep k3 (by decide)).trans e1'
  · rw [e1', e2] at e3
    exact (regsVal_rv s3 th).symm.trans (dif_arith h e3 (rlt 384 s3 th))

/-- The rest, up to the stores. -/
theorem odd2_ok (m : M) (hx : 2 * (if 1 ≤ (m.g .x3).toNat then rv m.g th else rv m.g tl) < 2 ^ 448) : T b (.block (pick .x3 tl th ++ shl 1 ds tl)) m fun m' =>
    rv m'.g d6 + 2 ^ 384 * (m'.g .x24).toNat = 2 * (if 1 ≤ (m.g .x3).toNat then rv m.g th else rv m.g tl) ∧ Kp nR nW m m' := by
  refine T.keep (W := nR) (P := fun g => rv g d6 + 2 ^ 384 * (g .x24).toNat = 2 * (if 1 ≤ (m.g .x3).toNat then rv m.g th else rv m.g tl)) (by decide +kernel) fun s hs hm => ?_
  subst hm
  have e (rs : List Reg) : rv (look b s).g rs = regsVal s rs := (regsVal_rv s rs).symm
  rw [e, e] at hx ⊢
  rw [WP.block_append_iff]
  refine WP.mono (pick_ok .x3 tl th) fun s1 ⟨e1, k1⟩ => WP.mono (shl_ok (k := 1) (by decide) (by decide) (by decide) (.inr rfl) ?_) fun s2 ⟨e2, k2⟩ => ⟨?_, (k1.mono (by decide)).trans (k2.mono (by decide))⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (2 * ·) e1)) hx
  · refine Eq.trans ?_ (e2.trans (congrArg (2 * ·) e1))
    rw [show (Reg.x1 :: [.x2, .x8, .x9, .x10, .x16, .x24] : List Reg) = d6 ++ [.x24] from rfl, regsVal_append, regsVal_single, regsVal_rv]
    rfl

abbrev odW : Nat → Prop := fun j => 84 ≤ j ∧ j < 91 ∨ j = 98

/-- Twice the odd scalar, and whether the scalar is even. -/
theorem odd_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.odd) m fun m' => (wv m.w 60 6 ≤ wv m.w 66 6 → sw m' = 2 * OddWin.oddK (wv m.w 66 6) (wv m.w 60 6)) ∧
      m'.w 98 = BitVec.ofNat 64 (1 - wv m.w 60 6 % 2) ∧ Kp nR odW m m' := by
  unfold Comb.odd
  simp only [List.append_assoc]
  rw [← List.append_assoc (lod d6 11), ← List.append_assoc]
  refine T.app (T.mono (odd1_ok h0) fun m1 ⟨⟨a1, a2⟩, k1⟩ => ?_)
  have l1 := wv6 m.w 60
  have l2 := wv6 m.w 66
  generalize wv m.w 60 6 = K at *
  generalize wv m.w 66 6 = N at *
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have eB : m1.g .x17 &&& 1#64 = BitVec.ofNat 64 (K % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := K % 2) (by omega), ← a1]
    simp only [rv]
    omega
  have eC : 1#64 - (m1.g .x17 &&& 1#64) = BitVec.ofNat 64 (1 - K % 2) := by
    rw [eB]
    exact (by decide : ∀ d < 2, 1#64 - BitVec.ofNat 64 d = BitVec.ofNat 64 (1 - d)) _ (Nat.mod_lt _ (by decide))
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (1 - K % 2) = d := ⟨_, rfl⟩
  have dn : d.toNat = 1 - K % 2 := by rw [← hd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hd] at eC ⊢
  obtain ⟨m2, hm⟩ : ∃ m2, (((m1.set .x3 1#64).set .x2 (m1.g .x17 &&& 1#64)).set .x3 d).put 98 d = m2 := ⟨_, rfl⟩
  have o1 : m1.ix b .x0 OD = some 98 := ix_at (b := b) (n := .x0) (u := 0) (o := 784) (x1.trans (BitVec.add_zero b).symm) 98 rfl (by decide)
  refine T.app (T.cons (m' := m1.set .x3 1#64) rfl (T.cons (m' := (m1.set .x3 1#64).set .x2 (m1.g .x17 &&& 1#64)) rfl
    (T.cons (m' := ((m1.set .x3 1#64).set .x2 (m1.g .x17 &&& 1#64)).set .x3 d) (congrArg (fun x => some (((m1.set .x3 1#64).set .x2 (m1.g .x17 &&& 1#64)).set .x3 x)) eC)
    (T.cons (m' := m2) (by rw [← hm]; exact (congrArg (Option.map _) o1).trans rfl) (T.nil ?_)))))
  have k2 : Kp [.x2, .x3] (fun j => j = 98) m1 m2 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun i hi => ite_eq_right hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.put, M.set, hr, ite_false]
  have g3 : m2.g .x3 = d := by rw [← hm]; rfl
  have w2 : m2.w 98 = d := by rw [← hm]; rfl
  clear hm
  have r1 : rv m2.g tl = K := (rv_congr fun r hr => k2.g r ((by decide : ∀ r ∈ tl, r ∉ [.x2, .x3]) r hr)).trans a1
  have r2 : rv m2.g th = rv m1.g th := rv_congr fun r hr => k2.g r ((by decide : ∀ r ∈ th, r ∉ [.x2, .x3]) r hr)
  have l3 := rv6 m1.g th
  rw [← List.append_assoc]
  refine T.app (T.mono (odd2_ok m2 (by rw [r1, r2]; split <;> omega)) fun m3 ⟨a3, k3⟩ => ?_)
  rw [r1, r2, g3, dn] at a3
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1)
  refine T.app (T.mono (sto_ok x3 d6 (n := 14) (by decide)) fun m4 ⟨a4, k4⟩ => ?_)
  have x4 : m4.g .x0 = b := (k4.g _ (by decide)).trans x3
  have h90 : m4.ix b .x0 720 = some 90 := ix_at (b := b) (n := .x0) (u := 0) (o := 720) (x4.trans (BitVec.add_zero b).symm) 90 rfl (by decide)
  refine T.cons (m' := m4.put 90 (m4.g .x24)) (by simp only [ex, h90, Option.map_some]) (T.nil ⟨fun h => ?_, ?_, ?_⟩)
  · rw [sw_eq]
    have e1 : wv (m4.put 90 (m4.g .x24)).w 84 6 = rv m3.g d6 := (wv_congr fun i h1 h2 => ite_eq_right (by omega)).trans a4
    have e2 : (m4.put 90 (m4.g .x24)).w 90 = m3.g .x24 := (by simp only [M.put, ite_true] : _ = m4.g .x24).trans (k4.g _ (by decide))
    rw [e1, e2, a3, a2 h, OddWin.oddK]
    congr 1
    by_cases hk : K % 2 = 1
    · rw [ite_eq_left hk, ite_eq_right (by omega)]
    · rw [ite_eq_right hk, ite_eq_left (by omega)]
  · exact (by simp only [M.put, Nat.reduceEqDiff, ite_false] : _ = m4.w 98).trans ((k4.w _ (by omega)).trans ((k3.w _ id).trans w2))
  · have f := ((k1.mono (W' := odW) (fun _ h => h) fun _ h => absurd h id).trans k2 (by decide) fun _ h => .inr h).trans k3 (fun _ h => h) fun _ h => absurd h id
    have k5 : Kp [] (fun j => j = 90) m4 (m4.put 90 (m4.g .x24)) := ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
    exact (f.trans k4 (by decide) fun j hj => by omega).trans k5 (by simp) fun j hj => by omega

theorem one_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.one) m fun m' => sl m' 2 = 1 ∧ sl m' 3 = 1 ∧ Kp [PO, .x1, .x2] (fun j => 12 ≤ j ∧ j < 24) m m' := by
  let rs : List Reg := [.x1, .x2, .x2, .x2, .x2, .x2, .x1, .x2, .x2, .x2, .x2, .x2]
  rw [show Comb.one = .movz .x .x1 1 0 :: .movz .x .x2 0 0 :: at_ PO 2 :: st2 PO rs 0 from rfl]
  let m1 := ((m.set .x1 1#64).set .x2 0#64).set PO (m.g .x0 + BitVec.ofNat 64 96)
  refine T.cons rfl (T.cons rfl (T.cons (m' := m1) rfl (T.mono (st2_ok (b := b) (u := 12) rs (o := 0) (k := 0) (by decide) ?_ rfl (by decide) (by decide)) fun m' ⟨e, k⟩ => ?_)))
  · exact congrArg (· + _) h0
  · have l1 := wv6 m'.w 12
    have l2 := wv6 m'.w 18
    have e' : wv m'.w 12 12 = 1 + 2 ^ 384 := e.trans (by
      have g1 : m1.g .x1 = 1#64 := rfl
      have g2 : m1.g .x2 = 0#64 := rfl
      simp only [rs, rv, g1, g2]
      decide)
    have s : wv m'.w 12 12 = wv m'.w 12 6 + 2 ^ 384 * wv m'.w 18 6 := by simp only [wv, Nat.reduceAdd]; omega
    rw [sl6 _ (by decide), sl6 _ (by decide)]
    show wv m'.w 12 6 = 1 ∧ wv m'.w 18 6 = 1 ∧ _
    refine ⟨by omega, by omega, fun r hr => ?_, k.v, fun i hi => k.w i hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k.g r (by simp)).trans (by simp only [m1, M.set, hr, ite_false])

/-- What is before the loop. -/
theorem init_ok (H : Crv C) {kmax k : Nat} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {m : M} (h0 : m.g .x0 = b) (hV : V → Hyp C 55 kmax xy k ∧ sw m = 2 * k)
    (t : Tbs b C xy m.e) (l0 : m.ln 0 = BitVec.ofNat 64 56) {Q : M → Prop} {c : Prog isa} (hQ : ∀ m', LI b C V (sw m) k m 54 m' → T b c m' Q) :
    T b (.seq point <| .seq (.block (lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ Comb.one ++ next)) <| .seq point <|
      .seq (.block (([.ldr .x .x3 .x0 DG] : List Instr) ++ index ++ zero ++ next)) c) m Q := by
  refine T.seq (T.mono (point_ok H h0 t.tn (c := 56) (by decide) l0) fun m1 p1 => ?_)
  generalize sw m = S at *
  have x1 : m1.g .x0 = b := (p1.kp.g _ (by decide)).trans h0
  simp only [List.append_assoc]
  rw [← List.append_assoc (lod tl 10), ← List.append_assoc (lod tl 11)]
  refine T.seq (T.app (T.mono (T.env' (cp_ok x1 (n := 10) (o := 0) (by decide) (by decide))) fun m2 ⟨⟨s2, k2⟩, e2⟩ => ?_))
  have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans x1
  refine T.app (T.mono (T.env' (cp_ok x2 (n := 11) (o := 1) (by decide) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans x2
  refine T.app (T.mono (T.env' (one_ok x3)) fun m4 ⟨⟨s4, s5, k4⟩, e4⟩ => ?_)
  have x4 : m4.g .x0 = b := (k4.g _ (by decide)).trans x3
  have v4 : m4.v .v30 = m.v .v30 := (congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (p1.kp.v _ (by decide))))
  have w4 (j : Nat) (hj : 24 ≤ j) : m4.w j = m1.w j := (k4.w _ (by omega)).trans ((k3.w _ (by omega)).trans (k2.w _ (by omega)))
  have a0 : sl m4 0 = sl m1 10 := (sl_w (by decide) fun i _ _ => (k4.w _ (by omega)).trans (k3.w _ (by omega))).trans s2
  have a1 : sl m4 1 = sl m1 11 := (sl_w (by decide) fun i _ _ => k4.w _ (by omega)).trans (s3.trans (sl_w (by decide) fun i _ _ => k2.w _ (by omega)))
  have o1 : Fin.ofNat C.p 1 = (1 : Fe C) := rfl
  have A4 : Acc 0 ⟨ev C.p m1 10, ev C.p m1 11, 1⟩ m4 := by
    have u2 : ev C.p m4 2 = 1 := congrArg (Fin.ofNat C.p) s4
    have u3 : ev C.p m4 3 = 1 := congrArg (Fin.ofNat C.p) s5
    refine ⟨ev_w a0, ev_w a1, u2.trans (by grind), u3.trans (by grind), fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [a0]; exact p1.bd 10 (by decide) (by decide)
    · rw [a1]; exact p1.bd 11 (by decide) (by decide)
    · rw [s4]; decide
    · rw [s5]; decide
  refine T.mono (T.env' (next_ok m4 (k := 55) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v4).trans l0) (by decide))) fun m6 ⟨⟨n0, n1, _, k6⟩, e6⟩ => ?_
  have x6 : m6.g .x0 = b := (k6.g _ (by decide)).trans x4
  have em6 : m6.e = m.e := e6.trans (e4.trans (e3.trans (e2.trans p1.e)))
  have s6 : sw m6 = dS S 1 := (sw_congr fun i _ _ => (k6.w _ id).trans (w4 _ (by omega))).trans p1.s
  refine T.seq (T.mono (point_ok H x6 (by rw [em6]; exact t.tn) (c := 55) (by decide) n0) fun m7 p7 => ?_)
  rw [s6] at p7
  have x7 : m7.g .x0 = b := (p7.kp.g _ (by decide)).trans x6
  have hd : dS S 1 % 256 < 256 := Nat.mod_lt _ (by decide)
  obtain ⟨m8, hm⟩ : ∃ m8, m7.set .x3 (BitVec.ofNat 64 (dS S 1 % 256)) = m8 := ⟨_, rfl⟩
  refine T.seq (T.app (T.cons (m' := m8) ?_ (T.nil ?_)))
  · simp only [ex, DG_ix x7, Option.map_some, p7.w, hm]
  have b8 : m8.g .x3 = BitVec.ofNat 64 (dS S 1 % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k8 : Kp [.x3] nW m7 m8 := by rw [← hm]; exact kp_set m7 .x3 _
  have e8 : m8.e = m7.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b8)) fun m9 ⟨⟨b9, k9⟩, e9⟩ => ?_)
  have x9 : m9.g .x0 = b := (k9.g _ (by decide)).trans ((k8.g _ (by decide)).trans x7)
  refine T.app (T.mono (T.env' (zero_ok x9 (mag_le hd) b9)) fun m10 ⟨⟨z10, k10⟩, e10⟩ => ?_)
  have x10 : m10.g .x0 = b := (k10.g _ (by decide)).trans x9
  have v10 : m10.v .v30 = m6.v .v30 := (congrFun k10.v _).trans ((congrFun k9.v _).trans ((congrFun k8.v _).trans (p7.kp.v _ (by decide))))
  refine T.mono (T.env' (next_ok m10 (k := 54) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v10).trans n0) (by decide))) fun m11 ⟨⟨o0, o1, _, k11⟩, e11⟩ => hQ m11 ?_
  have w11 (j : Nat) (hj : j ≠ 97) : m11.w j = m7.w j := (k11.w _ id).trans ((k10.w _ hj).trans ((k9.w _ id).trans (k8.w _ id)))
  have s11 (n : Nat) (hn : n < 14) (h8 : n ≠ 8) : sl m11 n = sl m7 n := sl_w h8 fun i _ _ => w11 _ (by omega)
  have S4 (n : Nat) (hn : n < 4) : sl m11 n = sl m4 n := (s11 n (by omega) (by omega)).trans (sl_w (by omega) fun i _ _ => (p7.kp.w _ (by omega)).trans (k6.w _ id))
  refine ⟨(k11.g _ (by decide)).trans x10, o0, ?_, by decide, ?_, ⟨_, A4.sm fun t ht => S4 _ (by omega), fun v => ?_⟩, Bd.sm p7.bd fun n _ _ => s11 n (by omega) (by omega), fun v _ => ?_, ?_, ?_, ?_⟩
  · exact o1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v10).trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v4)))
  · exact e11.trans (e10.trans (e9.trans (e8.trans (p7.e.trans em6))))
  · obtain ⟨h, rfl⟩ := hV v
    exact h.fst' (ent_r h t (j := 0) (by decide) (by simpa [dS] using p1.x) (by simpa [dS] using p1.y))
  · obtain ⟨h, rfl⟩ := hV v
    have x := p7.x
    have y := p7.y
    rw [em6] at x y
    rw [ev_w (q := C.p) (s11 10 (by decide) (by decide)), ev_w (q := C.p) (s11 11 (by decide) (by decide))]
    exact ent_r h t (j := 1) (by decide) x y
  · exact (k11.w _ id).trans z10
  · exact (sw_congr fun i _ _ => w11 _ (by omega)).trans (p7.s.trans (dS_next S 1))
  · have f0 : Kv stepR bdV bdW m m1 := ⟨fun r hr => p1.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => p1.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => p1.kp.w j (by omega)⟩
    have f1 := ((f0.trans (k2.kv []) (fun _ h => h) (by simp) (by omega)).trans (k3.kv []) (fun _ h => h) (by simp) (by omega)).trans (k4.kv []) (by decide) (by simp) (by omega)
    have f2 := ((f1.trans k6 (by decide) (by decide) fun _ h => absurd h id).trans p7.kp (by decide) (fun _ h => .tail _ (.tail _ h)) (by omega)).trans (k8.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact ((f2.trans (k9.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k10.kv []) (by decide) (by simp) (by omega)).trans k11 (by decide) (by decide) fun _ h => absurd h id

abbrev muW : Nat → Prop := fun j => j < 91 ∨ 96 ≤ j ∧ j < 99

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  lt : ∀ n < 3, sl m' n < p
  r : 1 ≤ K → K < C.n → Rep C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) (mul K (G C))
  fr : Kv stepR bdV muW m m'

/-- The last steps. -/
abbrev proj : List Step := [⟨.mul, 0, 0, 3⟩, ⟨.mul, 1, 11, 2⟩, ⟨.mul, 2, 2, 3⟩]

theorem mult_ok (H : Crv C) {kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} (hH : ∀ k, k % 2 = 1 → k < C.n → Hyp C 55 kmax xy k) {m : M} (h0 : m.g .x0 = b) (hn : sl m 11 = C.n)
    (t : Tbs b C xy m.e) : T b Comb.mult m (Mu C (sl m 10) m) := by
  refine T.seq (T.app (T.mono (T.env' (odd_ok h0)) fun m2 ⟨⟨q2, w2, k2⟩, e2⟩ => ?_))
  rw [← sl6 _ (by decide : 11 ≠ 8), hn, ← sl6 _ (by decide : 10 ≠ 8)] at q2
  rw [← sl6 _ (by decide : 10 ≠ 8)] at w2
  generalize sl m 10 = K at *
  refine T.mono (T.env' (cnt_ok m2 (n := 56) (by decide))) fun m3 ⟨⟨n0, n1, k3⟩, e3⟩ => ?_
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans h0)
  have em : m3.e = m.e := e3.trans e2
  have hV (v : 1 ≤ K ∧ K < C.n) : Hyp C 55 kmax xy (OddWin.oddK C.n K) ∧ sw m3 = 2 * OddWin.oddK C.n K :=
    ⟨hH _ (OddWin.oddK_odd H.n2 (by omega)) (OddWin.oddK_lt v.1 v.2).2, (sw_congr fun i _ _ => k3.w _ id).trans (q2 (Nat.le_of_lt v.2))⟩
  refine init_ok H x3 hV (by rw [em]; exact t) n0 fun m4 I4 => ?_
  refine T.seq (T.mono (T.loop (LI b C (1 ≤ K ∧ K < C.n) (sw m3) (OddWin.oddK C.n K) m3) (fun i m' I => body_ok H hV (by rw [em]; exact t) I) (fun _ h => h) I4) fun m5 I => ?_)
  have w5 : m5.w 98 = BitVec.ofNat 64 (1 - K % 2) := (I.fr.w _ (by omega)).trans ((k3.w _ id).trans w2)
  obtain ⟨A, hA, hP⟩ := I.a
  refine T.seq ?_
  rw [List.append_assoc (lod tl 1 ++ sto tl 11)]
  refine T.app (T.mono (cp_ok I.x0 (n := 1) (o := 11) (by decide) (by decide)) fun m6 ⟨s6, k6⟩ => ?_)
  have x6 : m6.g .x0 = b := (k6.g _ (by decide)).trans I.x0
  obtain ⟨m7, hm⟩ : ∃ m7, m6.set .x3 (BitVec.ofNat 64 (1 - K % 2)) = m7 := ⟨_, rfl⟩
  have o6 : m6.ix b .x0 OD = some 98 := ix_at (b := b) (n := .x0) (u := 0) (o := 784) (x6.trans (BitVec.add_zero b).symm) 98 rfl (by decide)
  refine T.cons (m' := m7) (by simp only [ex, o6, Option.map_some, show m6.w 98 = _ from (k6.w _ (by omega)).trans w5, hm]) ?_
  have b7 : (m7.g .x3).toNat = 1 - K % 2 := by
    rw [← hm]
    simp only [M.set, ite_true, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have k7 : Kp [.x3] nW m6 m7 := by rw [← hm]; exact kp_set m6 .x3 _
  clear hm
  have x7 : m7.g .x0 = b := (k7.g _ (by decide)).trans x6
  have s7 (n : Nat) : sl m7 n = sl m6 n := sl_congr (funext fun i => k7.w i id)
  have y7 : sl m7 11 = sl m5 1 := (s7 11).trans s6
  refine T.mono (negY_ok x7 (by rw [← sl6 m7 (n := 11) (by decide), y7]; exact hA.le 1 (by decide))) fun m8 ⟨e8, k8⟩ => ?_
  rw [← sl6 m7 (n := 11) (by decide), ← sl6 m8 (n := 11) (by decide), y7, b7] at e8
  obtain ⟨l8, e8⟩ := neg_fe H (hA.le 1 (by decide)) e8
  have x8 : m8.g .x0 = b := (k8.g _ (by decide)).trans x7
  have s8 (n : Nat) (h : n < 4) : sl m8 n = sl m5 n := (sl_w (by omega) fun i _ _ => k8.w _ (by omega)).trans ((s7 n).trans (sl_w (by omega) fun i _ _ => k6.w _ (by omega)))
  refine T.mono (steps_lt H.p (half_ok H) proj (V := [0, 2, 3, 11]) x8 (fun n hn _ => ?_) (by decide)) fun m9 ⟨_, e9, l9, k9⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · rw [s8 0 (by decide)]; exact hA.le 0 (by decide)
    · rw [s8 2 (by decide)]; exact hA.le 2 (by decide)
    · rw [s8 3 (by decide)]; exact hA.le 3 (by decide)
    · exact l8
  have e0 : ev C.p m8 0 = A.X := (ev_w (s8 0 (by decide))).trans hA.x
  have e2 : ev C.p m8 2 = A.Z * A.Z := (ev_w (s8 2 (by decide))).trans hA.zz
  have e3 : ev C.p m8 3 = A.Z * A.Z * A.Z := (ev_w (s8 3 (by decide))).trans hA.zzz
  have e11 : ev C.p m8 11 = if 1 ≤ 1 - K % 2 then -A.Y else A.Y := by rw [← hA.y]; exact e8
  refine ⟨?_, fun n hn => l9 n (by revert n; decide), fun h1 h2 => ?_, ?_⟩
  · have v5 : m9.v = m5.v := k9.v.trans (k8.v.trans (k7.v.trans k6.v))
    exact (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun v5 _)).trans (I.l1.trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k2.v _))))
  · rw [e9 0 (by decide), e9 1 (by decide), e9 2 (by decide)]
    refine res_rep (hV ⟨h1, h2⟩).1 (c := 1) H.law.one_ne_zero H.n2 h1 h2 rfl (hP ⟨h1, h2⟩) (y := A.Y * (A.Z * A.Z)) ?_ ?_ ?_ ?_
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, e0, e3]
      grind
    · grind
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, e2, e3]
      grind
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, e2, e11]
      by_cases h : K % 2 = 1
      · simp only [h, show ¬ 1 ≤ 1 - 1 by decide, ite_true, ite_false]
      · simp only [h, show 1 ≤ 1 - K % 2 by omega, ite_true, ite_false]
        grind
  · have f1 := ((k2.kv bdV).mono' (rs' := stepR) (W' := muW) (by decide) (by omega)).trans k3 (by decide) (by decide) fun _ h => absurd h id
    have f2 := ((f1.trans I.fr (fun _ h => h) (fun _ h => h) (by omega)).trans (k6.kv []) (fun _ h => h) (by simp) (by omega)).trans (k7.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact (f2.trans (k8.kv []) (by decide) (by simp) (by omega)).trans (k9.kv []) (fun _ h => h) (by simp) fun j hj => .inl (Nat.lt_trans (wrSs_blw (n := 3) (by decide) j hj) (by decide))

end VG.Proof.P384.AArch64.Comb
