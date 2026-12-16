module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Area
public import VerifiedGarbage.Proof.P384.AArch64.Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P384Joint
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.AArch64
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.PubNafTiming
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Lit
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.JointChecks
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P384Joint
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.AllocatedPrefix
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.P384.GTable9Shape
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
meta import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
meta import VerifiedGarbage.Spec.Ecdsa.P384

/-!
# ECDSA verification over P-384 on AArch64

The sum `[u]G + [v]Q` is computed on plain residues, without Montgomery's form. Each of its parts
is proven correct and constant time for what is public in one go (`Proof/Fe58/AArch64/Det.lean`'s
`D`), from the state where the sum starts.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.P384.Joint

open VG VG.AArch64
open VG.Impl.P384.AArch64 (tback jmult)
open VG.Proof.Fe58.AArch64 (M look Ar Fr T Kv tR)
open VG.Proof.Fe58.AArch64.Joint (D fcD relD)
open VG.Proof.P384.AArch64 (Crv sl ev sl_w ev_w Tb tfW blw tback_ok)
open VG.Proof.P384.AArch64.Joint (Gen Dig qA gA J0 JR)
open VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 hiding D
open VG.Impl.Ecdsa.Verify.AArch64 (U V RM' P384Joint.K)
open VG.Impl.Ecdsa.Verify.AArch64.P384Joint (odds gpoints gwords KG prep points verify)
open VG.Impl.Ecdh.AArch64.P384Window (table at_)
open VG.Impl.Fe58.AArch64.Area (near enter leave)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdh.AArch64.Area VG.Proof.Ecdh.AArch64.P384.Window
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Proof.Ecdh.AArch64

set_option exponentiation.threshold 1024

abbrev C := p384.C

/-! ## The generator's table -/

theorem odds_getD {α : Type} (d : α) : ∀ (l : List α) (i : Nat), (odds l).getD i d = l.getD (2 * i) d
  | [], i => by simp [odds]
  | [a], 0 => rfl
  | [a], i + 1 => by simp [odds, Nat.mul_add]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, i + 1 => by simpa [odds, Nat.mul_add] using odds_getD d l i

theorem odds_length {α : Type} : ∀ l : List α, (odds l).length = (l.length + 1) / 2
  | [] => by simp [odds]
  | [a] => by simp [odds]
  | a :: b :: l => by simp only [odds, List.length_cons, odds_length l]; omega

theorem gpoints_rows : ∀ j < 1, (gpoints.getD j []).length = 128 := fun j hj => by
  rw [show j = 0 by omega]
  exact (odds_length _).trans (by rw [Proof.P384.p384G9_rows 0 (by decide)])

theorem gwords_length : gwords.length = 1536 :=
  tcombWords_length (n := 6) (R := 1) (p := C.p) (H := 128) (J := 1) rfl gpoints_rows

theorem gen_of (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) {base τ : Addr} {s : State} (ht : TblMem s τ gwords)
    (ho : ∀ i < gwords.length, ∀ b < 8, size ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) (hy : s.syms "VG_P384_GTAB" = τ) : Gen (base + 4096#64) τ (G C) s := by
  rw [gwords_length] at ho
  refine ⟨hy, fun i hi d hd => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨r, hr, hc⟩ := ht.rd
    rw [gwords_length] at hc
    rw [Offset.add_add]
    exact ⟨r, hr, Region.contains_off hc (by omega)⟩
  · have := ho (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    simp only [ofs, size] at this ⊢
    rw [sub_sub]
    generalize τ + BitVec.ofNat 64 i - base = y at *
    bv_omega
  · have h0 : 0 < C.p := by rw [H.p]; decide
    have hl := hT.lt 0 (by decide) (2 * i) (by omega)
    have e : combAt gpoints 0 i = combAt Impl.P384.p384G9 0 (2 * i) := odds_getD _ _ _
    have hx : (combAt gpoints 0 i).1 * 1 % C.p = (combAt Impl.P384.p384G9 0 (2 * i)).1 := by rw [e, Nat.mul_one, Nat.mod_eq_of_lt hl.1]
    have hy : (combAt gpoints 0 i).2 * 1 % C.p = (combAt Impl.P384.p384G9 0 (2 * i)).2 := by rw [e, Nat.mul_one, Nat.mod_eq_of_lt hl.2]
    have hp : C.p < 2 ^ (64 * 6) := by rw [H.p]; decide +kernel
    have q := tbl_entry (n := 6) (R := 1) (p := C.p) (H := 128) (J := 1) ht rfl gpoints_rows (j := 0) (m := i) (by decide) hi (by rw [hx]; exact Nat.lt_trans hl.1 hp) (by rw [hy]; exact Nat.lt_trans hl.2 hp)
    rw [hx, hy, Nat.zero_mul, BitVec.add_zero] at q
    have q1 := q.1
    have q2 := q.2
    rw [show 16 * 6 * i = 96 * i by omega] at q1 q2
    rw [wordsVal_addr, wordsVal_addr, Nat.add_zero, q1, q2]
    refine ⟨?_, ?_, ?_⟩
    · rw [← H.p]; exact Nat.le_of_lt hl.1
    · rw [← H.p]; exact Nat.le_of_lt hl.2
    · have := hT.entry 0 (by decide) (2 * i) (by omega)
      rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at this
      rw [this]
      exact InvJ.affine H.law _ _

/-! ## What every part keeps -/

/-- What the sum may write. -/
def sumW : List (Nat × Nat) := mulW p384 ++ [(3152, 770), (2704, 385)]

/-- The registers that the caller needs. -/
abbrev kept : List Reg := [.x0, .x26, .x27, .x28]

/-- A part, from `s` to `t`. -/
structure Kp (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∈ kept, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms
  mem : Unch base sumW s.mem t.mem

theorem Kp.refl (base : Addr) (s : State) : Kp base s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
theorem Kp.trans {base : Addr} {s t u : State} (h : Kp base s t) (k : Kp base t u) : Kp base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, k.syms.trans h.syms,
    (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

/-- A part that keeps the registers and what is outside `sumW`. -/
theorem wpK {base : Addr} {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Q t ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Unch base sumW s.mem t.mem) :
    WP isa c s fun t => Q t ∧ Kp base s t := by
  obtain ⟨l, t, he, hq, hg, hm⟩ := h
  exact ⟨l, t, he, hq, hg, (Exec.rdwr he).1, (Exec.rdwr he).2.1, (Exec.rdwr he).2.2, Exec.syms he, hm⟩

theorem wpP {base : Addr} {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s fun t => Part (mulW p384) base s t ∧ Q t) : WP isa c s fun t => Q t ∧ Kp base s t :=
  wpK (WP.mono h fun t ⟨p, q⟩ => ⟨q, fun r hr => p.gpr r (by revert r; decide), p.mem.mono fun _ h => List.mem_append_left _ h⟩)

/-- What the sum multiplies, and where: all of it is public. -/
structure In where
  base : Addr
  τ : Addr
  sp : BitVec 64
  P : Point p384.C
  u : Nat
  v : Nat

/-- The area. -/
abbrev In.b (p : In) : Addr := p.base + 4096#64

/-- What the sum starts from. -/
structure St (p : In) (s : State) : Prop where
  w : NafWinState p384 p.base p.P p.v s
  u : sv p384 p.base s U = p.u
  t : TblMem s p.τ gwords
  o : ∀ i < gwords.length, ∀ b < 8, size ≤ ofs p.base (p.τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)
  y : s.syms "VG_P384_GTAB" = p.τ
  sp : s.sp = p.sp

theorem sumW_apart : ∀ i ∈ [PX, PY, ONEP, U, V, RM', K], ∀ w ∈ sumW, p384.sl i + 48 ≤ w.1 ∨ w.1 + w.2 ≤ p384.sl i := by decide +kernel
theorem sumW_flag : ∀ w ∈ sumW, p384.sl FLAG + 8 ≤ w.1 ∨ w.1 + w.2 ≤ p384.sl FLAG := by decide +kernel
theorem sumW_fixed : FixedOk p384 sumW := by unfold FixedOk; decide +kernel
theorem sumW_le : ∀ w ∈ [(0, size)] ++ sumW, w.1 + w.2 ≤ size := by decide +kernel

section
variable {p : In} {base : Addr} {s t : State}

theorem Kp.sv (h : Kp base s t) {i : Nat} (hi : i ∈ [PX, PY, ONEP, U, V, RM', K]) : sv p384 base t i = sv p384 base s i :=
  h.mem.wordsVal (sumW_apart i hi) (by revert i; decide)

theorem Kp.scr (h : Kp base s t) (hs : Scr s base size) : Scr t base size :=
  ⟨(h.gpr _ (by simp)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

theorem St.keep (hc : CfgOk p384) (h : St p s) (k : Kp p.base s t) : St p t := by
  have tv {i : Nat} (hi : i ∈ [PX, PY, ONEP, U, V, RM', K]) : tmv C p384.n p.base t (p384.sl i) = tmv C p384.n p.base s (p384.sl i) := by
    show toM _ _ (Ecdsa.AArch64.sv p384 p.base t i) = toM _ _ (Ecdsa.AArch64.sv p384 p.base s i)
    rw [k.sv hi]
  obtain ⟨g, F⟩ := h.w.fixed
  refine ⟨⟨k.scr h.w.scr, ⟨g, F.unch hc.n10 h.w.scr.nowrap sumW_fixed k.mem⟩, ?_, ?_, ?_, ?_⟩, ?_, h.t.unch (by rw [k.rd, k.wr]) fun i hi b hb => k.mem _ fun w hw => ?_, h.o, by rw [k.syms]; exact h.y, k.sp.trans h.sp⟩
  · rw [k.sv (by simp)]; exact h.w.px
  · rw [k.sv (by simp)]; exact h.w.py
  · rw [tv (by simp), tv (by simp), tv (by simp)]; exact h.w.rep
  · rw [k.sv (by simp)]; exact h.w.scalar
  · rw [k.sv (by simp)]; exact h.u
  · exact .inr (Nat.le_trans (sumW_le w (List.mem_append_right _ hw)) (h.o i hi b hb))

end

/-! ## The parts -/

/-- The state `t`, from `x`. -/
structure At (p : In) (x t : State) : Prop where
  st : St p x
  k : Kp p.base x t

theorem At.now {p : In} {x t : State} (hc : CfgOk p384) (h : At p x t) : St p t := h.st.keep hc h.k
theorem At.then {p : In} {x s t : State} (h : At p x s) (k : Kp p.base s t) : At p x t := ⟨h.st, h.k.trans k⟩

theorem table_ct : FieldCT (table p384) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem table_D (hc : CfgOk p384) (H : Crv C) (p : In) (hP : onCurve C p.P = true) : D (table p384) (fun x s => s = x ∧ St p x) fun x t => At p x t ∧ Tab p.P (look p.b t) := by
  refine fcD (a := p.base) (S := p.sp) table_ct (fun x s ⟨e, h⟩ => e ▸ ⟨h.sp, h.w.scr.x0⟩) fun x s ⟨e, h⟩ => ?_
  subst e
  obtain ⟨g, F⟩ := h.w.fixed
  exact WP.mono (wpP (table_ok hc rfl (by decide +kernel) H h.w.scr F hP h.w.px h.w.py h.w.rep).2) fun t ⟨q, k⟩ => ⟨⟨h, k⟩, q⟩

theorem _root_.VG.Proof.Ecdh.AArch64.P384.Window.Tab.w {P : Point C} {m m' : M} (h : Tab P m) (k : ∀ i < 495, m'.w i = m.w i) : Tab P m' := by
  have g (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m' n = sl m n := sl_w h8 fun i _ _ => k i (by omega)
  obtain ⟨f, f1, e1⟩ := h.f
  exact ⟨pt_w h.pt fun n h1 h2 => g n (by omega) (by omega), ⟨f, fwd_w f1 fun n h1 h2 => g n h2 (by omega), by rw [ev_w (g 12 (by decide) (by decide))]; exact e1⟩, by rw [g 12 (by decide) (by decide)]; exact h.l⟩

/-- Both scalars' digits. -/
structure Dg (p : In) (t : State) : Prop where
  g : ∀ j < 770, t.mem (off p.base (3152 + j)) = FastNaf.wbyte p.u j
  q : ∀ j < 385, t.mem (off p.base (2704 + j)) = FastNaf.byte 5 p.v j

theorem regs6 : PubNaf.Regs 6 := PubNaf.regs_ok9 6 (by decide) (by decide)

theorem clobs_kept : ∀ r ∈ kept, r ∉ PubNaf.clobs 6 := by decide

theorem prep_D (hc : CfgOk p384) (p : In) : D prep (fun x t => At p x t ∧ Tab p.P (look p.b t)) fun x t => (At p x t ∧ Tab p.P (look p.b t)) ∧ Dg p t := by
  have out {s t : State} {d n : Nat} (o : Outside p.base d n s.mem t.mem) (hd : (d, n) ∈ [(3152, 770), (2704, 385)]) (h : d + n ≤ 4096) : Unch p.base sumW s.mem t.mem ∧
      ∀ i < 495, (look p.b t).w i = (look p.b s).w i :=
    ⟨o.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; exact List.mem_append_right _ hd,
      fun i hi => look_keep o.unch (by omega) fun w hw => .inr (by rw [List.mem_singleton.mp hw]; omega)⟩
  refine D.seq (J := fun x t => (At p x t ∧ Tab p.P (look p.b t)) ∧ ∀ j < 770, t.mem (off p.base (3152 + j)) = FastNaf.wbyte p.u j) (relD (PubNafWide.prep9_relCT (base := p.base) (size := size) KG regs6 (by decide) (by decide) (by decide) (by decide) prep9_checks)
    (fun x y s t hx hy => ?_) fun x s h => ?_) (relD (PubNaf.prep_relCT (base := p.base) (size := size) P384Joint.K regs6 (by decide) (by decide) (by decide) (by decide) prep5_checks) (fun x y s t hx hy => ?_) fun x s h => ?_)
  · have a := hx.1.now hc
    have b := hy.1.now hc
    exact ⟨a.w.scr, b.w.scr, a.sp.trans b.sp.symm, a.u.trans b.u.symm⟩
  · have a := h.1.now hc
    refine WP.mono (wpK (WP.mono (PubNafWide.prep9_ok KG regs6 a.w.scr (src := p384.sl U) (by decide) (by decide) (by decide) (by decide)) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d.digits, o⟩ : _ ∧ _), fun r hr => k.gpr r (clobs_kept r hr), (out (d := 3152) o (by decide) (by decide)).1⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨⟨h.1.then k, h.2.w (out (d := 3152) o (by decide) (by decide)).2⟩, fun j hj => ?_⟩
    rw [← a.u]; exact d j hj
  · have a := hx.1.1.now hc
    have b := hy.1.1.now hc
    exact ⟨a.w.scr, b.w.scr, a.sp.trans b.sp.symm, a.w.scalar.trans b.w.scalar.symm⟩
  · have a := h.1.1.now hc
    refine WP.mono (wpK (WP.mono (PubNaf.prep_ok P384Joint.K regs6 a.w.scr (src := p384.sl V) (by decide) (by decide) (by decide) (by decide)) fun t ⟨d, k, o⟩ =>
      ⟨(⟨d.digits, o⟩ : _ ∧ _), fun r hr => k.gpr r (clobs_kept r hr), (out (d := 2704) o (by decide) (by decide)).1⟩)) fun t ⟨⟨d, o⟩, k⟩ => ⟨⟨h.1.1.then k, h.1.2.w (out (d := 2704) o (by decide) (by decide)).2⟩, fun j hj => ?_, fun j hj => ?_⟩
    · refine (o.unch.byte (fun w hw => ?_) ?_).trans (h.2 j hj)
      · rw [List.mem_singleton.mp hw]
        exact .inr (show 2704 + 385 ≤ 3152 + j by omega)
      · have := a.w.scr.nowrap; omega
    · rw [← a.w.scalar]; exact d j hj

theorem dig_at (base : Addr) {d n k : Nat} (j : Nat) (h : d + n = 4096 + k) : base + 4096#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + k) = off base (n + j) := by
  have e : BitVec.ofNat 64 d + BitVec.ofNat 64 n = 4096#64 + BitVec.ofNat 64 k := by rw [← BitVec.ofNat_add, h, BitVec.ofNat_add]
  rw [off, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 d = x, BitVec.ofNat 64 n = y, BitVec.ofNat 64 j = z, BitVec.ofNat 64 k = w at *
  grind

theorem dig_of {base : Addr} {y s : State} (hs : Scr y base size) (hw : s.wr = y.wr) {d n k l : Nat} {f : Nat → BitVec 8} (h : d + n = 4096 + k) (hl : n + l ≤ 4096) (hd : ∀ j < l, s.mem (off base (n + j)) = f j) :
    Dig (base + 4096#64) (fun i => base + 4096#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 (i + k)) l f s := by
  intro j hj
  dsimp only
  rw [dig_at base j h]
  refine ⟨⟨_, List.mem_append_right _ (hw ▸ hs.wr), hs.contains (by simp only [size]; omega) (by decide)⟩, ?_, hd j hj⟩
  simp only [ofs, off]
  have e : n + j < 4096 := by omega
  generalize n + j = i at *
  bv_omega

/-- On the area, entered from `y`. -/
structure Nr (p : In) (x y t : State) : Prop where
  k : At p x y
  d : Dg p y
  f : Fr p.b y t
  e : t.syms = y.syms
  v : Sv p.b y.gpr (look p.b t)

/-- The sum, as the loop leaves it. -/
structure Out (p : In) (m : M) : Prop where
  x : sl m 0 < C.p
  z : sl m 2 < C.p
  e : Rep C (ev C.p m 0) (ev C.p m 1) (ev C.p m 2) (add (mul p.u (G C)) (mul p.v p.P))

theorem enter_ct : FieldCT (.block enter) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem tback_ct : FieldCT tback := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)
theorem leave_ct : FieldCT (.block leave) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem near_D (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) (p : In) (hP : onCurve C p.P = true) (hu : p.u < 2 ^ 384) (hv : p.v < 2 ^ 384) :
    D (near (.seq tback jmult)) (fun x t => (At p x t ∧ Tab p.P (look p.b t)) ∧ Dg p t) fun x t => At p x t ∧ Out p (look p.b t) := by
  refine D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Tab p.P (look p.b t)) (fcD (a := p.base) (S := p.sp) enter_ct (fun x s h => ?_) fun x s h => ?_) (D.seq (D.seq (J := fun x t => ∃ y, Nr p x y t ∧ Tb p.P (look p.b t))
    (fcD (a := p.b) (S := p.sp) tback_ct (fun x s ⟨y, h, _⟩ => ⟨?_, h.v.x0⟩) fun x s ⟨y, n, h⟩ => ?_) ((VG.Proof.P384.AArch64.Joint.jmult_D (b := p.b) (τ := p.τ) (S := p.sp) (G := G C) (Q := p.P) (u := p.u) (v := p.v) H hc.onG hP hu hv).ix fun x s ⟨y, n, h⟩ => ?_))
    (fcD (a := p.b) (S := p.sp) leave_ct (fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ⟨?_, ?_⟩) fun x t ⟨s, ⟨y, n, h⟩, ⟨j, f⟩, e⟩ => ?_))
  · have a := h.1.1.now hc
    exact ⟨a.sp, a.w.scr.x0⟩
  · have a := h.1.1.now hc
    exact WP.mono_syms (enter_ok (m := look p.b s) (congrArg (· + 4096#64) a.w.scr.x0) s (ar_at a.w.scr) rfl) fun t ⟨⟨v, w, _⟩, f⟩ e => ⟨s, ⟨h.1.1, h.2, f, e, v⟩, h.1.2.w w⟩
  · exact h.f.sp.trans (h.k.now hc).sp
  · have a := n.k.now hc
    obtain ⟨f, f1, e1⟩ := h.f
    refine WP.mono_syms (tback_ok H n.v.x0 f1 h.l e1 s ((ar_at a.w.scr).of n.f) rfl) fun t ⟨⟨q, k⟩, g⟩ e => ⟨y, ⟨n.k, n.d, n.f.trans g, e.trans n.e, n.v.kv (V := []) (by rw [M.ln, M.ln, k.v]) ?_⟩, q⟩
    exact (Kv.refl tR [] (fun j => j < 450) _).trans (k.kv []) (by decide) (fun _ h => h) fun i h => by simp only [tfW] at h; omega
  · have a := n.k.now hc
    have u := fr_mem n.f
    have m {d : Nat} (h : d + 1 ≤ 4096) : s.mem (off p.base d) = y.mem (off p.base d) := u.byte (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inl h) (by omega)
    refine ⟨rfl, ⟨(ar_at a.w.scr).of n.f, n.f.sp.trans a.sp, dig_of a.w.scr n.f.wr (k := 1) (n := 2704) (by decide) (by decide) fun j hj => (m (by omega)).trans (n.d.q j hj),
      dig_of a.w.scr n.f.wr (k := 2) (n := 3152) (by decide) (by decide) fun j hj => (m (by omega)).trans (n.d.g j hj), gen_of H hT (a.t.unch (by rw [n.f.rd, n.f.wr]) fun i hi b hb => u _ fun w hw => ?_) a.o (by rw [n.e]; exact a.y)⟩, n.v.x0, h⟩
    rw [List.mem_singleton.mp hw]
    exact .inr (a.o i hi b hb)
  · exact (n.f.trans f).sp.trans (n.k.now hc).sp
  · exact (j.fr.g _ (by decide)).trans n.v.x0
  · have a := n.k.now hc
    refine WP.mono_syms (leave_ok (n.v.kv j.l1 ((Kv.refl tR [.v30, .v31] (fun j => j < 450) _).trans j.fr (by decide) (fun _ h => h) fun i h => by simp only [blw] at h; omega)) t (((ar_at a.w.scr).of n.f).of f) rfl)
      fun z ⟨⟨x0, r, _, w⟩, g⟩ e' => ⟨n.k.then ⟨fun r' hr => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr
      · rw [a.w.scr.x0]
        have x0 : z.gpr .x0 + 4096#64 = p.base + 4096#64 := x0
        exact (BitVec.add_left_inj _).mp x0
      · exact r r' (List.mem_cons_of_mem _ (by simpa using hr))
    · exact ((n.f.trans f).trans g).rd
    · exact ((n.f.trans f).trans g).wr
    · exact ((n.f.trans f).trans g).sp
    · exact e'.trans (e.trans n.e)
    · exact (fr_mem ((n.f.trans f).trans g)).mono fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..
    · have s1 (n : Nat) (h : n ≠ 8) : sl (look p.b z) n = sl (look p.b t) n := sl_w h fun i _ _ => congrFun w i
      refine ⟨?_, ?_, ?_⟩
      · rw [s1 0 (by decide), H.p]; exact j.x
      · rw [s1 2 (by decide), H.p]; exact j.z
      · rw [ev_w (s1 0 (by decide)), ev_w (s1 1 (by decide)), ev_w (s1 2 (by decide))]; exact j.e

/-- The sum in the caller's slots. -/
structure Fi (p : In) (s t : State) : Prop where
  k : Kp p.base s t
  scr : Scr t p.base size
  x : sv p384 p.base t RX < C.p
  z : sv p384 p.base t RZ < C.p
  rep : Rep C (tmv C p384.n p.base t (p384.sl RX)) (tmv C p384.n p.base t (p384.sl RY)) (tmv C p384.n p.base t (p384.sl RZ)) (add (mul p.u (G C)) (mul p.v p.P))

/-- The sum's copies. -/
abbrev last : List Instr := copy 6 (p384.sl RX) (at_ 0) ++ copy 6 (p384.sl RY) (at_ 1) ++ copy 6 (p384.sl RZ) (at_ 2)

theorem last_ct : FieldCT (.block last) := LaneTaint.constantTime (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem sl_apart : ∀ i ∈ [RX, RY, RZ], p384.sl i + 48 ≤ 4096 ∧ ∀ j ∈ [RX, RY, RZ], i ≠ j → p384.sl j + 48 ≤ p384.sl i ∨ p384.sl i + 48 ≤ p384.sl j := by decide

theorem last_D (hc : CfgOk p384) (H : Crv C) (p : In) : D (.block last) (fun x t => At p x t ∧ Out p (look p.b t)) (Fi p) := by
  refine fcD (a := p.base) (S := p.sp) last_ct (fun x s ⟨h, _⟩ => ?_) fun x s ⟨h, o⟩ => ?_
  · have a := h.now hc
    exact ⟨a.sp, a.w.scr.x0⟩
  have a := h.now hc
  have kl {s t : State} {i n : Nat} (hi : i ∈ [RX, RY, RZ]) (u : Unch p.base (slW p384 [i]) s.mem t.mem) (hn : n < 48) (h8 : n ≠ 8) : sl (look p.b t) n = sl (look p.b s) n :=
    Part.look u (fun w hw => by rw [List.mem_singleton.mp hw]; exact (sl_apart i hi).1) (by omega) h8
  have ks {s t : State} {i j : Nat} (hi : i ∈ [RX, RY, RZ]) (hj : j ∈ [RX, RY, RZ]) (hij : i ≠ j) (u : Unch p.base (slW p384 [i]) s.mem t.mem) : sv p384 p.base t j = sv p384 p.base s j :=
    u.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact (sl_apart i hi).2 j hj hij) (by have := (sl_apart j hj).1; show p384.sl j + 48 ≤ _; omega)
  refine WP.mono (wpP (Q := fun t => sv p384 p.base t RX = sl (look p.b s) 0 ∧ sv p384 p.base t RY = sl (look p.b s) 1 ∧ sv p384 p.base t RZ = sl (look p.b s) 2) ?_) fun t ⟨⟨e0, e1, e2⟩, k⟩ => ⟨h.k.trans k, k.scr a.w.scr, ?_, ?_, ?_⟩
  · refine WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (out_ok (W := mulW p384) (c := p384) rfl a.w.scr (n := 0) (i := RX) (by decide) (by decide) (by simp)) fun t1 ⟨v1, p1, u1⟩ =>
      WP.mono (out_ok (W := mulW p384) (c := p384) rfl (p1.scr a.w.scr) (n := 1) (i := RY) (by decide) (by decide) (by simp)) fun t2 ⟨v2, p2, u2⟩ => ?_))
    refine WP.mono (out_ok (W := mulW p384) (c := p384) rfl ((p1.trans p2).scr a.w.scr) (n := 2) (i := RZ) (by decide) (by decide) (by simp)) fun t ⟨v3, p3, u3⟩ => ⟨(p1.trans p2).trans p3, ?_, ?_, ?_⟩
    · exact ((ks (by simp) (by simp) (by decide) u3).trans (ks (by simp) (by simp) (by decide) u2)).trans v1
    · exact ((ks (by simp) (by simp) (by decide) u3).trans v2).trans (kl (by simp) u1 (by decide) (by decide))
    · exact (v3.trans (kl (by simp) u2 (by decide) (by decide))).trans (kl (by simp) u1 (by decide) (by decide))
  · rw [e0]; exact o.x
  · rw [e2]; exact o.z
  · have t6 {i n : Nat} (h : sv p384 p.base t i = sl (look p.b s) n) : tmv C p384.n p.base t (p384.sl i) = ev C.p (look p.b s) n * rinv C.p (2 ^ (64 * 6)) := by
      show toM _ (2 ^ (64 * 6)) (Ecdsa.AArch64.sv p384 p.base t i) = _
      rw [h]; rfl
    rw [t6 e0, t6 e1, t6 e2]
    exact rep_scale H.law (fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind)) o.e

theorem points_D (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) (p : In) (hP : onCurve C p.P = true) (hu : p.u < 2 ^ 384) (hv : p.v < 2 ^ 384) :
    D points (fun x s => s = x ∧ St p x) (Fi p) :=
  (table_D hc H p hP).seq ((prep_D hc p).seq ((near_D hc H hT p hP hu hv).seq (last_D hc H p)))

/-! ## The verification -/

/-- What the sum starts from, after the verifier's first part. -/
def inOf (τ base : Addr) (P : Point C) (s : State) : In := ⟨base, τ, s.sp, P, sv p384 base s U, sv p384 base s V⟩

theorem sum_ok (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) {s₀ s : State} {base : Addr} {g : Reg → BitVec 64} (hm : Mid p384 s₀ base g s)
    (ht : TblPreW gwords s₀ (s₀.syms "VG_P384_GTAB") base) {P : Point C} (hP : onCurve C P = true)
    (hr : Rep C (tmv C p384.n base s (p384.sl PX)) (tmv C p384.n base s (p384.sl PY)) (tmv C p384.n base s (p384.sl ONEP)) P) :
    St (inOf (s₀.syms "VG_P384_GTAB") base P s) s ∧ D points (fun x t => t = x ∧ St (inOf (s₀.syms "VG_P384_GTAB") base P s) x) (Fi (inOf (s₀.syms "VG_P384_GTAB") base P s)) ∧
      WP isa points s (Fi (inOf (s₀.syms "VG_P384_GTAB") base P s) s) := by
  obtain ⟨t, o⟩ := tbl_of ht hm.rd hm.unch
  have w : St (inOf (s₀.syms "VG_P384_GTAB") base P s) s := ⟨⟨hm.scr, ⟨g, hm.fixed⟩, hm.px_lt, hm.py_lt, hr, rfl⟩, rfl, t, o, by rw [hm.syms]; rfl, rfl⟩
  have d := points_D hc H hT (inOf (s₀.syms "VG_P384_GTAB") base P s) hP (Nat.lt_trans hm.u_lt H.n4) (Nat.lt_trans hm.v_lt H.n4)
  exact ⟨w, d, d.ok s s ⟨rfl, w⟩⟩

/-- The sum keeps what the final check reads. -/
theorem final_of (hc : CfgOk p384) {s₀ s t : State} {base : Addr} {g : Reg → BitVec 64} {p : In} (h : Mid p384 s₀ base g s) (hp : p.base = base) (f : Fi p s t) :
    FinalState p384 s₀ base g t := by
  subst hp
  refine ⟨f.scr, f.k.wr.trans h.wr, f.k.rd.trans h.rd, h.fixed.unch hc.n10 h.scr.nowrap sumW_fixed f.k.mem, (f.k.mem.word sumW_flag (by decide)).trans h.flag, ?_, ?_, f.z, unch_whole (h.unch.trans f.k.mem) sumW_le,
    (f.k.sv (by simp)).trans h.k, f.x⟩
  · rw [f.k.sv (by simp)]; exact h.rm_lt
  · rw [f.k.sv (by simp)]; exact h.rm

theorem verify_ok (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) {s : State} (hp : VPreT p384 "VG_P384_GTAB" gwords s) :
    WP isa verify s fun t => (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384 s t :=
  verify_of_joint hc H.law points verify rfl (fun {_} {base} {_} {_} hm ht {P} hP hr => by
    obtain ⟨l, t, he, f⟩ := (sum_ok hc H hT hm ht hP hr).2.2
    exact ⟨l, t, he, final_of hc hm rfl f, f.rep⟩) hp

/-- Where the sum starts in two runs. -/
theorem points_relCT (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) {s₀ t₀ : State} (hs : VPreT p384 "VG_P384_GTAB" gwords s₀) (ht : VPreT p384 "VG_P384_GTAB" gwords t₀) :
    RelCT isa (JointBoundaryT p384 "VG_P384_GTAB" s₀ t₀) points (AArch64.Taint.Agree (Taint.ofRegs [.x0])) := by
  intro s t ts tt s' t' ⟨pub, ⟨gs, ms⟩, ⟨gt, mt⟩, sp⟩ es et
  have hb : s₀.gpr .x3 = t₀.gpr .x3 := pub.ptrs.2 .x3 (by decide)
  have tT : TblPreW gwords t₀ (t₀.syms "VG_P384_GTAB") (s₀.gpr .x3) := by rw [hb]; exact ht.tbl
  let P := peerPt p384 (s₀.mem (s₀.gpr .x0) = 4) (keyX p384 s₀) (keyY p384 s₀)
  have hP : onCurve C P = true := peerPt_onCurve hc _ _ _
  have rt : Rep C (tmv C p384.n (s₀.gpr .x3) t (p384.sl PX)) (tmv C p384.n (s₀.gpr .x3) t (p384.sl PY)) (tmv C p384.n (s₀.gpr .x3) t (p384.sl ONEP)) P := by
    change Rep _ _ _ _ (peerPt p384 _ _ _)
    rw [pub.peerPoint]
    exact mt.peer_rep hc H.law
  obtain ⟨a, d, wa⟩ := sum_ok hc H hT ms hs.tbl hP (ms.peer_rep hc H.law)
  obtain ⟨b, _, wb⟩ := sum_ok hc H hT mt tT hP rt
  have e : inOf (t₀.syms "VG_P384_GTAB") (s₀.gpr .x3) P t = inOf (s₀.syms "VG_P384_GTAB") (s₀.gpr .x3) P s := by
    simp only [inOf, In.mk.injEq, true_and]
    exact ⟨pub.table.symm, sp.symm, (mid_publicU mt).trans (pub.u.symm.trans (mid_publicU ms).symm), (mid_publicV mt).trans (pub.v.symm.trans (mid_publicV ms).symm)⟩
  rw [e] at b wb
  have q := d.ct _ _ _ _ _ _ ⟨⟨s, rfl, a⟩, t, rfl, b⟩ es et
  obtain ⟨_, _, xs, fs⟩ := wa
  obtain ⟨_, _, xt, ft⟩ := wb
  obtain ⟨_, rfl⟩ := Exec.det es xs
  obtain ⟨_, rfl⟩ := Exec.det et xt
  refine ⟨q.1, (Exec.sp es).trans (sp.trans (Exec.sp et).symm), fun r hr => ?_⟩
  rw [Taint.mem_ofRegs, List.mem_singleton] at hr
  rw [hr, fs.scr.x0, ft.scr.x0]

theorem verify_ct (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) : ConstantTime isa (VPreT p384 "VG_P384_GTAB" gwords) (JacPublicT p384 "VG_P384_GTAB") verify :=
  ct_of_points hc rfl before_ct (fun _ _ hs ht => points_relCT hc H hT hs ht) tail_ct

theorem around_keep : (CallsKeepN (jointPrefix p384) ∧ KeepsUntouched (jointPrefix p384)) ∧ CallsKeepN (Impl.Ecdsa.Verify.AArch64.Cfg.tail p384) ∧ KeepsUntouched (Impl.Ecdsa.Verify.AArch64.Cfg.tail p384) := by
  have h1 : abiK (jointPrefix p384) = true := by lit_decide
  have h2 : abiK (Impl.Ecdsa.Verify.AArch64.Cfg.tail p384) = true := by lit_decide
  exact ⟨⟨abiK_callsKeep h1, abiK_untouched h1⟩, abiK_callsKeep h2, abiK_untouched h2⟩

/-- The registers that the verifier's first and last parts do not save. -/
theorem verify_untouched (hc : CfgOk p384) (H : Crv C) (hT : CombOkW C 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) {s t : State} {l : List Leak} (hp : VPreT p384 "VG_P384_GTAB" gwords s) (he : Exec isa verify s l t) :
    ∀ r ∈ untouched, t.gpr r = s.gpr r := by
  obtain ⟨a, b, _, _, _, ea, eb, et, _⟩ := withPoints_cut he
  obtain ⟨_, _, wa, _, m⟩ := jointPrefix_ok hc hp
  obtain ⟨_, rfl⟩ := Exec.det ea wa
  obtain ⟨_, _, wb, f⟩ := (sum_ok hc H hT m hp.tbl (peerPt_onCurve hc _ _ _) (m.peer_rep hc H.law)).2.2
  obtain ⟨_, rfl⟩ := Exec.det eb wb
  exact fun r hr => (untouched_keepN et around_keep.2.1 around_keep.2.2 r hr).trans ((f.k.gpr r (List.mem_cons_of_mem _ hr)).trans (untouched_keepN ea around_keep.1.1 around_keep.1.2 r hr))

end VG.Proof.Ecdsa.Verify.AArch64.P384.Joint

/-! ## The contract -/

namespace VG.Proof.Ecdsa.Verify.AArch64.P384

open VG VG.AArch64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.AArch64 (p384)
open VG.Impl.Ecdsa.Verify.AArch64 (P384Joint.consts verifyP384)
open VG.Impl.Ecdsa.Verify.AArch64.P384Joint (gwords)
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P384
open Joint (gwords_length)

/-- The verifier's table at its static, held, not wrapping around, and apart from the regions
`wr`. -/
def TblHeldG (s : State) (wr : List Region) : Prop :=
  (∀ i < gwords.length,
    s.mem.readW (s.syms "VG_P384_GTAB" + BitVec.ofNat 64 (8 * i)) 64 =
      gwords.getD i 0) ∧
  (s.syms "VG_P384_GTAB").toNat + 8 * gwords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_GTAB", 8 * gwords.length⟩ r

theorem consts_eq : P384Joint.consts = [("VG_P384_GTAB", gwords)] := rfl

/-- The memory of the contract's witness: the table at `0x100000`. -/
@[irreducible] def satMemG : Mem := constMem 0x100000 gwords

theorem satMemG_held : ∀ i < gwords.length,
    satMemG.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = gwords.getD i 0 := by
  unfold satMemG
  exact constMem_held _ _ (by rw [gwords_length]; omega_using [])

/-- Whether the signature at `sig` of the hash at `digest` is valid for the
public key at `pk`, as the specification says. -/
abbrev vfG (m : Mem) (pk digest sig : Addr) : Bool :=
  verify Spec.P384.curve (bytesAt m pk 97) (hashToInt Spec.P384.curve (bytesAt m digest 48)) (bytesAt m sig 96)

def verifyGAArch64 : Contract AArch64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .x0, 97⟩
    let digest : Region := ⟨s.gpr .x1, 48⟩
    let sig : Region := ⟨s.gpr .x2, 96⟩
    let scratch : Region := ⟨s.gpr .x3, 8192⟩
    s.rd = [pk, digest, sig, ⟨s.syms "VG_P384_GTAB", 8 * gwords.length⟩] ∧
      s.wr = [scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧
      (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldG s [scratch]
  post s s' := (s'.gpr .x0).setWidth 32 = if vfG s.mem (s.gpr .x0) (s.gpr .x1) (s.gpr .x2) then 1 else 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp ∧ s₁.syms "VG_P384_GTAB" = s₂.syms "VG_P384_GTAB"

/-- The shared contract's precondition, from its facts. -/
theorem spec_preG {s : State}
    (hrd : s.rd = [⟨s.gpr .x0, 97⟩, ⟨s.gpr .x1, 48⟩, ⟨s.gpr .x2, 96⟩,
      ⟨s.syms "VG_P384_GTAB", 8 * gwords.length⟩])
    (hw : s.wr = [⟨s.gpr .x3, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .x0, 97⟩ ⟨s.gpr .x3, 8192⟩)
    (h2 : Region.Disjoint ⟨s.gpr .x1, 48⟩ ⟨s.gpr .x3, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .x2, 96⟩ ⟨s.gpr .x3, 8192⟩)
    (f0 : (s.gpr .x0).toNat + 97 ≤ 2 ^ 64) (f1 : (s.gpr .x1).toNat + 48 ≤ 2 ^ 64)
    (f2 : (s.gpr .x2).toNat + 96 ≤ 2 ^ 64) (f3 : (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblHeldG s [⟨s.gpr .x3, 8192⟩])
    (hal : (s.syms "VG_P384_GTAB").toNat % 64 = 0) :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)).pre s := by
  sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P384.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, consts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, fit, by rw [hw]; exact hdw, hal, by rw [hrd]; rfl, hw, h1, h2, h3, f0, f1, f2,
    f3⟩

/-- A state satisfying the precondition: the table at `0x100000`. -/
def satStateG : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x8000 | _ => 0
  sp := 0x20000
  mem := satMemG
  rd := [⟨0x1000, 97⟩, ⟨0x2000, 48⟩, ⟨0x3000, 96⟩, ⟨0x100000, 12288⟩]
  wr := [⟨0x8000, 8192⟩]
  syms _ := 0x100000

theorem sat_specG :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)).pre
      satStateG := by
  have hl := gwords_length
  have held : ∀ i < gwords.length, satStateG.mem.readW (satStateG.syms "VG_P384_GTAB" +
      BitVec.ofNat 64 (8 * i)) 64 = gwords.getD i 0 := satMemG_held
  refine spec_preG (by rw [hl]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide)) (by decide) (by decide)
    (by decide) (by decide) ⟨held, ?_, ?_⟩ (by decide)
  all_goals rw [hl]
  · decide
  · simp only [List.mem_singleton]
    rintro r rfl; exact Region.disjoint_of_sep (by decide)

theorem impliesG : verifyGAArch64.Implies
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)) where
  pre s h := by
    sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P384.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, consts_eq,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hfit, hdw, -, ht, hw, h1, h2, h3, -, -, -, h4⟩ := h
    refine ⟨?_, hw, h1, h2, h3, h4, hheld, hfit, by rw [hw] at hdw; exact hdw⟩
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
  post := by
    sig_implies_post [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, AArch64.abi,
      AArch64.argRegs, consts_eq, Abi.withConsts, verifyGAArch64, vfG]
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P384.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, consts_eq,
      Abi.withConsts] at h
    obtain ⟨hsp, hsy, -, h0, h1, h2, h3⟩ := h
    exact ⟨h0, h1, h2, h3, hsp, hsy⟩
  sat := ⟨satStateG, sat_specG⟩

theorem jacPublicG_of_spec {s₁ s₂ : State}
    (pub : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst
      (AArch64.abi.withConsts P384Joint.consts)).pub s₁ s₂) :
    JacPublicT p384 "VG_P384_GTAB" s₁ s₂ := by
  sig_pub [Spec.Ecdsa.P384.inst,Proof.Ecdsa.verifyContract,Proof.Ecdsa.verifySig,
    Spec.P384.curve,Spec.Ecdsa.scratchWords,AArch64.abi,AArch64.argRegs,consts_eq,
    Abi.withConsts] at pub
  obtain ⟨hsp,hsy,inputs,h0,h1,h2,h3⟩ := pub
  refine ⟨⟨hsp,fun r hr => ?_⟩,hsy,?_,?_,?_⟩
  · simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  all_goals
    have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
    have parts := List.append_inj eqBytes (by simp only [List.length_append,Weierstrass.length_bytesAt])
    have front := List.append_inj parts.1 (by simp only [Weierstrass.length_bytesAt])
  · exact front.1
  · exact front.2
  · exact parts.2

/-- The precondition the proofs are written against. -/
theorem vpreG_of {s : State} (h : verifyGAArch64.pre s) : VPreT p384 "VG_P384_GTAB" gwords s := by
  obtain ⟨h1,h2,h3,h4,h5,h6,held,fit,hdw⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,⟨by rw [h1]; simp,held,fit,hdw _ (by simp)⟩⟩

theorem verify_a64 (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (s : State) (hs : verifyGAArch64.pre s) :
    ∃ t s', Exec isa verifyP384 s t s' ∧ abiPreserved s s' ∧ verifyGAArch64.post s s' := by
  have hv : verifyP384.allInstrs keepsV = true := by lit_decide
  have hc := p384_ok hI
  have H := VG.Proof.Ecdh.AArch64.P384.Window.crv hL hO hc.am3
  obtain ⟨t, s', he, hsv, hpost⟩ := Joint.verify_ok hc H hT (vpreG_of hs)
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV he hv⟩, hpost⟩
  by_cases h : r ∈ untouched
  · exact Joint.verify_untouched hc H hT (vpreG_of hs) he r h
  · exact hsv r (by revert h; revert r; decide)

theorem verify_ct (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)).pub
      verifyP384 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  have hc := p384_ok hI
  exact Joint.verify_ct hc (VG.Proof.Ecdh.AArch64.P384.Window.crv hL hO hc.am3) hT _ _ _ _ _ _
    (vpreG_of (impliesG.pre _ pre₁)) (vpreG_of (impliesG.pre _ pre₂)) (jacPublicG_of_spec pub) e₁ e₂

theorem verify_verified (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    Verified AArch64.target verifyP384
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (AArch64.abi.withConsts P384Joint.consts)) := by
  refine ⟨fun s hs => ?_, verify_ct hL hO hI hT, impliesG.sat⟩
  obtain ⟨t, s', he, ha, hp⟩ := verify_a64 hL hO hI hT s (impliesG.pre _ hs)
  exact ⟨t, s', he, ha, impliesG.post s s' hs hp⟩


/-- `vg_ecdsa_p384_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash
(`Hash.verifyHash_verified_cons`). -/
theorem verifyHash_verified (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false verifyP384)
      (Spec.Ecdsa.P384.inst.verifyHashContract (AArch64.abi.withConsts P384Joint.consts) 80) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (verify_verified hL hO hI hT)
    (by taint_decide) (Hash.hashSat_cons (by decide) sat_specG (by decide) fun r hr => by
      simp only [satStateG, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

end VG.Proof.Ecdsa.Verify.AArch64.P384

end
