module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX2: `[k]G` by the comb

The addition's blocks are those of AVX512_IFMA's comb (`Comb.lean`), with the second factors of products in their slots and
`x + ((y - x) & mask)` for a selection by a mask, as P-521's (`P521CombAvx2.lean`): the same checks hold of them. The
accumulator's `ZZ` and `ZZZ` are times `ρ = R⁻¹`, so that an entry `(x R, y R)` of the table, in Montgomery's form, is
added as it is.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Avx2.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Comb (t1 a1O a2O a3O a4O mK kPar cX maX words_eq put_ok booth_ok sub_in Far z_sub)
open VG.Proof.Fe48.X86_64.P384.Comb (Tab table_ok rho top_zero MP tm tm_rho r2 slots6 unitR ops1)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The addition -/

/-- Where products take their second factors. -/
abbrev yp : Nat := Vec.avx2.yp 8

/-- The places of `Comb.lean`'s outputs, with the second factors in their slots. -/
def mo (l : List Out) : List Out := l.map fun o => if o.b = 8 then { o with b := yp } else o

theorem outX_mo {m : Nat} [NeZero m] (x : Nat → Fin m) (l : List Out) : outX x (mo l) = outX x l := by
  funext i
  unfold outX mo
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some o => simp only [Option.map_some, Option.getD_some]; split <;> rfl

/-- The accumulator's elements `[ZZ ρ, ZZZ ρ, Y, X]`, `R` and `P`, and an entry. -/
abbrev cK : List Ent := Fe48.X86_64.Comb.cK 8 102

def maB : List Blk := [.lin (mo (a1O 8 102)) (CombAvx2.madd1 8 SLOTS), .mul, .lin (mo (a2O 8 102)) (CombAvx2.madd2 8 SLOTS), .mul,
  .lin (mo (a3O 8 102)) (CombAvx2.madd3 8 SLOTS), .mul]

theorem run : Run (par0 .avx2) 8 yp (pz .avx2) cK maB (mK 8 102) := by decide +kernel
theorem a4 (k : Bool) : linChk (kPar (par0 .avx2) k) 8 (mK 8 102) (a4O 8 102 k) (CombAvx2.madd4 8 SLOTS 224) = some () := by cases k <;> decide +kernel
theorem le (k : Bool) : LeK (outK (mK 8 102) (a4O 8 102 k) (nn 8)) cK := by cases k <;> decide +kernel

theorem seqX_maB {m : Nat} [NeZero m] (x : Nat → Fin m) : seqX x maB = seqX x (Fe48.X86_64.Comb.maB 8 102 SLOTS) := by
  simp only [maB, Fe48.X86_64.Comb.maB, seqX, Blk.val, outX_mo]

theorem kPar_par {s : State} {k : Bool} (hc : Ctx (kPar (par0 .avx2) k) s) : Ctx (par0 .avx2) s :=
  have hk : (kPar (par0 .avx2) k).cst.length = 32 := by cases k <;> rfl
  have hl : (par0 .avx2).cst.length = 28 := rfl
  ⟨hc.win, hc.small, hc.rd, hc.sep, fun d hd => hc.crd d (by omega), fun d hd => hc.csep d (by omega), fun i hi => by
      refine (hc.cst i (by omega)).trans (congrArg _ ?_)
      show ((par0 .avx2).cst ++ _).getD i 0 = (par0 .avx2).cst.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi], hc.cb⟩

theorem a4_ok {s : State} {k : Bool} (hc : Ctx (kPar (par0 .avx2) k) s) {x y : Nat → Fin p} (hH : Holds 0 8 s (mK 8 102) x)
    (hy : ∀ i < 8, outX x (a4O 8 102 k) i = y i) : WP isa (.block (CombAvx2.madd4 8 SLOTS 224)) s fun t => Vs (par0 .avx2) s t ∧ Holds 0 8 t cK y := by
  refine WP.mono (lin_ok (P := kPar (par0 .avx2) k) (x := x) (by cases k <;> decide) hc hH (a4 k)) fun t ⟨⟨_, r⟩, h'⟩ => ?_
  have v := r.vs hc.small
  exact ⟨⟨v.eq, v.mem⟩, holds_le h' (le k) hy⟩

/-- An addition of the point for which `R` and `P` are, or none; and the next one's `R` and `P`. -/
theorem madd_ok {s : State} {k : Bool} (hc : Ctx (kPar (par0 .avx2) k) s) {A : J3 p} {R P' x y : Fin p} (hH : Holds 0 8 s cK (cX rho A R P' x y))
    {B : J3 p} (hB : B = if k then A else A.next R P') :
    WP isa (CombAvx2.madd 8 SLOTS 224 (mul4 .avx2)).inline s fun t => Vs (par0 .avx2) s t ∧
      ∃ x' y', Holds 0 8 t cK (cX rho B (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X) x' y') := by
  have e0 : (CombAvx2.madd 8 SLOTS 224 (mul4 .avx2)).inline = .seq (.block (CombAvx2.madd1 8 SLOTS)) (.seq (.block (mlC .avx2))
    (.seq (.block (CombAvx2.madd2 8 SLOTS)) (.seq (.block (mlC .avx2)) (.seq (.block (CombAvx2.madd3 8 SLOTS)) (.seq (.block (mlC .avx2))
      (.block (CombAvx2.madd4 8 SLOTS 224))))))) := rfl
  obtain ⟨x', y', hx⟩ := maX 8 102 SLOTS rho A R P' x y k B hB
  have h1 := run_ok prods0 (by decide) run (kPar_par hc) hH (fun _ _ => rfl)
  rw [e0]
  have h2 : WP isa (seqC (sqC .avx2) (mlC .avx2) maB) s fun t => WP isa (.block (CombAvx2.madd4 8 SLOTS 224)) t fun u =>
      Vs (par0 .avx2) s u ∧ ∃ x' y', Holds 0 8 u cK (cX rho B (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X) x' y') :=
    WP.mono h1 fun t ⟨v, _, ht⟩ => WP.mono (a4_ok (hc.vs (by show 4 ≤ ((par0 .avx2).cst ++ _).length; cases k <;> decide) ⟨v.eq, v.mem⟩) ht
      fun i hi => by rw [seqX_maB]; exact hx i hi) fun u ⟨v', hu⟩ => ⟨v.trans v', x', y', hu⟩
  exact WP.seq (WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq h)))))

/-! ## The working space -/

section
variable {base : Addr}

/-- What the loop's code writes: the entry selected, the slots and the products' zones. -/
def cW : List (Nat × Nat) := (3648, 96) :: lW .avx2

/-- What the loop's code keeps. -/
structure CK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW s.mem t.mem

theorem CK.trans {rs : List Reg} {s t u : State} (h : CK base rs s t) (h' : CK base rs t u) : CK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK.mono {rs rs' : List Reg} {s t : State} (h : CK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK.vs0 {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs (par0 .avx2) s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

theorem CK.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs (par .avx2) s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

/-- What the blocks need: the constants at `r10`. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KOk base s.mem .avx2
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx (par0 .avx2) s := ctx0_ok h.scr (by decide) h.r10 h.kok

theorem CR.ctxp {s : State} (h : CR base s) : Ctx (par .avx2) s := ctx_ok h.scr (by decide) h.r10 h.kok

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (3296 + 224 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar (par0 .avx2) z) s :=
  ctxG_ok (A := .avx2) hc.scr (cst := (par0 .avx2).cst ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) hc.r10 (fun i hi => by
    have hi : i < 32 := by cases z <;> exact hi
    by_cases h3 : i < 28
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3]; rfl)
    · have e := h (i - 28) (by omega)
      rw [show 3296 + 224 + 8 * (i - 28) = 3296 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with rfl | rfl | rfl | rfl <;> cases z <;> decide)
    (by decide) (by cases z <;> decide)

/-- Elements in slots between `lo` and `hi` are kept where nothing is written there. -/
theorem holds_un (lo hi : Nat) {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, hi ≤ w.1 ∨ w.1 + w.2 ≤ lo) {K : List Ent} (hK : ∀ a ∈ K, 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ lo ≤ 32 * (a.b - 32) ∧ 32 * (a.b - 32) + 256 ≤ hi ∧ a.k < 4)
    {x : Nat → Fin p} (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨h1, h2, h5⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

/-- Elements in the slots up to `ST` are kept where nothing is written there. -/
theorem cK_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 3008 ≤ w.1 ∨ w.1 + w.2 ≤ 2240) {x : Nat → Fin p} (h : Holds 0 8 s cK x) : Holds 0 8 t cK x :=
  holds_un 2240 3008 hs ht hU hW (by decide) h

end

/-! ## The entries -/

section
variable {base T : Addr}

/-- The magnitude into `r8`, and `r12` all ones for a digit of zero. -/
theorem index_ok {s : State} {m : Nat} (hm : m ≤ 64) (ha : s.gpr .rax = BitVec.ofNat 64 m) :
    WP isa (.block CombAvx2.index) s fun t => (t.gpr .r8 = BitVec.ofNat 64 m ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r8, .r12] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  unfold CombAvx2.index
  xrun [ha, e6]
  have e : ∀ m < 65, 0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 m).toNat < BitVec.toNat (1 : BitVec 64)))) = sg (decide (m = 0)) := by
    decide +kernel
  exact e m (by omega)

theorem wv_zero {m : Mem} {A : Addr} : ∀ (n a : Nat), (∀ i < n, Mont.word m A (a + 8 * i) = 0) → wordsVal m A a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    rw [wordsVal, wv_zero n (a + 8) fun i hi => by rw [Nat.add_assoc, show 8 + 8 * i = 8 * (i + 1) by omega]; exact h (i + 1) (by omega)]
    have h0 := h 0 (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
    rfl

theorem wv_off {m : Mem} {A : Addr} {a d n : Nat} : wordsVal m (A + BitVec.ofNat 64 a) d n = wordsVal m A (a + d) n :=
  words_eq n d (a + d) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

/-- The words of the entry that `selPassY` selects. -/
theorem sel_words {s t : State} {X : Addr} {m : Nat} (hm : m ≤ 64)
    (hv : ∀ c < 6, t.mem.readW (off base (3648 + 16 * c)) 128 = VG.Proof.Weierstrass.X86_64.accVal s.mem X 96 (16 * ·) m 64 c) :
    ∀ i < 12, Mont.word t.mem base (3648 + 8 * i) = if m = 0 then 0 else s.mem.readW (X + BitVec.ofNat 64 (96 * (m - 1) + 8 * i)) 64 := by
  intro i hi
  have h := congrArg (BitVec.extractLsb' (8 * (8 * (i % 2))) (8 * 8)) (hv (i / 2) (by omega))
  rw [readW_extract _ _ (by omega)] at h
  unfold off at h
  rw [Offset.add_add, show 3648 + 16 * (i / 2) + 8 * (i % 2) = 3648 + 8 * i by omega] at h
  show t.mem.readW (off base (3648 + 8 * i)) 64 = _
  unfold off
  rw [h, VG.Proof.Weierstrass.X86_64.accVal]
  by_cases h0 : m = 0
  · rw [ite_eq_right (by omega), ite_eq_left h0]
    exact BitVec.eq_of_toNat_eq (by simp)
  · rw [ite_eq_left ⟨by omega, hm⟩, ite_eq_right h0, readW_extract _ _ (by omega), Offset.add_add]
    congr 3
    omega

/-- The entry `(x, y)`, in Montgomery's form, is digit `j`'s if the digit is not zero. -/
def IsEnt (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (x y : Fin p) : Prop :=
  bmag 7 k j ≠ 0 → x * rho = (xy j (ei k j)).1 ∧ y * rho = sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2

/-- The registers that `point` changes. -/
def ptR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]

/-- What the code of `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (s g : State) : Prop where
  ck : CK base ptR s g
  r12 : g.gpr .r12 = sg (decide (bmag 7 k j = 0))
  ent : ∃ x y, Holds 0 8 g one4 (e4 x y) ∧ IsEnt xy k j x y
  ue : Unch base [(3648, 96)] s.mem g.mem

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3776 8 = 2 ^ 64 * k) {Q : State → Prop}
    (hQ : ∀ g, PG base xy k j s g → WP isa (.block (saveE .avx2)) g Q) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode) s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have he := ei_lt k j
  have hm := bmag_le (w := 7) (by decide) k j
  unfold Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 8) (by decide) (by omega) (by omega) hb hN) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (index_ok hm a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ sc => ?_
  have k0 : KeepRegs ptR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  rw [sb, sa, hT.sym] at cd
  rw [WP.block_append_iff]
  refine WP.mono (selPassYSt_ok hc' (X := T + BitVec.ofNat 64 (6144 * j)) (a := bmag 7 k j) (o := 3648) (n := 6) (st := 96) (H := 64)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by rw [kc.gpr _ (by decide)]; exact b8) cd
    (sub_in (by rw [k0.rd, k0.wr]; exact hT.rd) (by omega)) (by decide)) fun d ⟨hv, O, kd⟩ => ?_
  rw [m0] at hv
  have hw := sel_words hm hv
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.Comb.EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 3648 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.Comb.EN).signExtend 64 = BitVec.ofNat 64 3648 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : CK base ptR s f :=
    ⟨(k0.trans (kd.mono (by decide))).trans (kf.mono (by decide)), by rw [fm, ← m0]; exact O.unch.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 3648 := by rw [fd, hd.rdi]
  have tv := hT.val j hj _ he
  have wv (o : Nat) (ho : o = 0 ∨ o = 6) : wordsVal f.mem (f.gpr .rdx) (8 * o) 6 =
      if bmag 7 k j = 0 then 0 else wordsVal s.mem T (6144 * j + 96 * ei k j + 8 * o) 6 := by
    rw [fd', wv_off, fm]
    by_cases h0 : bmag 7 k j = 0
    · rw [ite_eq_left h0]
      exact wv_zero 6 _ fun i hi => by
        rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), ite_eq_left h0]
    · rw [ite_eq_right h0]
      refine words_eq 6 _ _ fun i hi => ?_
      rw [Nat.add_assoc, ← Nat.mul_add, hw _ (by omega), ite_eq_right h0]
      show _ = s.mem.readW (off T _) 64
      unfold off
      rw [Offset.add_add, show ei k j = bmag 7 k j - 1 by unfold ei; rw [ite_eq_right h0],
        show 6144 * j + (96 * (bmag 7 k j - 1) + 8 * (o + i)) = 6144 * j + 96 * (bmag 7 k j - 1) + 8 * o + 8 * i by omega]
  have w0 : wordsVal f.mem (f.gpr .rdx) 0 6 = if bmag 7 k j = 0 then 0 else wordsVal s.mem T (6144 * j + 96 * ei k j) 6 :=
    (wv 0 (Or.inl rfl)).trans (by rw [Nat.mul_zero, Nat.add_zero])
  have w1 : wordsVal f.mem (f.gpr .rdx) 48 6 = if bmag 7 k j = 0 then 0 else wordsVal s.mem T (6144 * j + 96 * ei k j + 48) 6 :=
    (wv 6 (Or.inr rfl)).trans (by rw [show 8 * 6 = 48 from rfl])
  rw [WP.block_append_iff]
  refine WP.mono (limbsV_ok (A := .avx2) hf.scr (by decide) hf.r10 hf.kok (b := decide (bcar 7 k (j + 1) = 1)) ?_ fun o n hon => ?_)
    fun g ⟨⟨gg, gm, gr, gw⟩, hl⟩ => ?_
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · rw [fd', Offset.add_add]
    exact ⟨_, List.mem_append_right _ hf.scr.wr, Offset.contains_base base (by omega) (by omega)⟩
  have lg : CK base [] f g := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  refine hQ g ⟨k1.trans (lg.mono (by simp)), ?_, ⟨_, _, limbs_hold hl, fun h0 => ?_⟩, by rw [gm, fm, ← m0]; exact O.unch.mono (by decide)⟩
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12
  · rw [w0, w1, ite_eq_right h0, ite_eq_right h0, sgn_mul, tv]
    exact ⟨rfl, rfl⟩

/-- The accumulator's elements but the entry. -/
def cS : List Ent := cK.take 6

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem sv_chk : linChk (par0 .avx2) 8 (one4 ++ cS) svO (saveE .avx2) = some () := by decide +kernel
theorem sv_le : LeK (outK (one4 ++ cS) svO (nn 8)) cK := by decide +kernel

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 3008 ≤ w.1 ∨ w.1 + w.2 ≤ 2496) {x : Nat → Fin p} (h : Holds 0 8 s cS x) : Holds 0 8 t cS x :=
  holds_un 2496 3008 hs ht hU hW (by decide) h

theorem save_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 8 s one4 (e4 x y)) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cS (cX rho A R P x₀ y₀)) : WP isa (.block (saveE .avx2)) s fun t => CK base [] s t ∧ Holds 0 8 t cK (cX rho A R P x y) := by
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hc.ctx (Holds.mk hE hA) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨.vs0 hc.scr.rdi (r.vs hc.ctx.small), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3776 8 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cS (cX rho A R P x₀ y₀)) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode) s fun t => CK base ptR s t ∧ t.gpr .r12 = sg (decide (bmag 7 k j = 0)) ∧
      ∃ x y, Holds 0 8 t cK (cX rho A R P x y) ∧ IsEnt xy k j x y :=
  pointG_ok hc hT hj hb hN fun _ h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, he⟩ := h.ent
    exact WP.mono (save_ok hg hE (cS_un hc.scr.rdi hg.scr.rdi h.ue (by decide) hA)) fun t ⟨lt, Ht⟩ =>
      ⟨h.ck.trans (lt.mono (by simp)), (lt.keep.gpr _ (by decide)).trans h.r12, x, y, Ht, he⟩

/-- The entry's elements. -/
def eK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩]
def s0O : List Out := [⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem s0_chk : linChk (par0 .avx2) 8 one4 s0O (saveE .avx2) = some () := by decide +kernel
theorem s0_le : LeK (outK one4 s0O (nn 8)) eK := by decide +kernel

theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 55)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 3776 8 = 2 ^ 64 * k) :
    WP isa (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode) s fun t => CK base ptR s t ∧ ∃ x y, Holds 0 8 t eK (e4 x y) ∧ IsEnt xy k j x y :=
  pointG_ok hc hT hj hb hN fun g h => by
    have hg := hc.ck h.ck (by decide)
    obtain ⟨x, y, hE, he⟩ := h.ent
    refine WP.mono (lin_ok (P := par0 .avx2) (by decide) hg.ctx hE s0_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
    refine ⟨h.ck.trans ((CK.vs0 (rs := []) hg.scr.rdi (r.vs hg.ctx.small)).mono (by simp)), x, y, holds_le ht s0_le fun i hi => ?_, he⟩
    have hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact one_term _ _
end

/-! ## The loop -/

section
variable {base T : Addr}

/-- The constants are kept where nothing is written there. -/
theorem kok_unch {m m' : Mem} (h : KOk base m .avx2) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 3520 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : KOk base m' .avx2 := fun i hi => by
  have : i < 28 := hi
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

/-- What the loop writes. -/
def lpW : List (Nat × Nat) := (3520, 32) :: cW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- The loop's invariant before digit `i + 1`, for a scalar that is valid if `V`. -/
structure LI (V : Prop) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  tab : Tab base T xy t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  dg : wordsVal t.mem base 3776 8 = 2 ^ 64 * k
  keep : KeepRegs lpR s t
  unch : Unch base lpW s.mem t.mem
  acc : ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), Holds 0 8 t cK (cX rho A R P x y) ∧ (i < 55 → t.gpr .r12 = sg z ∧ (V → Sum Cv k (i + 1) z A R P)) ∧
    (i = 55 → V → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k 55) (G Cv)))
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {k : Nat}

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 8 t cK (cX rho A R P x y)) : Holds 0 8 t cS (cX rho A R P x y) :=
  holds_le h (by decide) fun i _ => rfl

theorem ent_rep (H : Hyp Cv 55 (2 ^ (64 * 6)) xy k) {j : Nat} (hj : j < 55) {x y : Fin p} (he : IsEnt xy k j x y) :
    bmag 7 k j ≠ 0 → Rep Cv (x * rho) (y * rho) 1 (bentry Cv 7 k j) := fun h0 => by
  obtain ⟨e1, e2⟩ := he h0
  rw [e1, e2]
  exact H.ent hj h0

/-- The next sum, from any entry where the digit is zero. -/
theorem next' (H : Hyp Cv 55 (2 ^ (64 * 6)) xy k) {i : Nat} (hi : i + 1 < 55) {B : J3 p} (hB : InvJ Cv B.X B.Y B.Z (zmul (bpart 7 k (i + 1)) (G Cv)))
    {x y : Fin p} (he : IsEnt xy k (i + 1) x y) :
    Sum Cv k (i + 2) (decide (bmag 7 k (i + 1) = 0)) B (B.Z * B.Z * B.Z * (y * rho) - B.Y) (B.Z * B.Z * (x * rho) - B.X) := by
  obtain ⟨t, ht, hn⟩ := H.ord
  exact sum_next H.law H.am3 H.gen H.booth ht hn H.odd H.lt (by omega) hi hB (ent_rep H hi he)

/-- The next digit's entry, if there is one. -/
theorem next_ok {s : State} (hc : CR base s) (hT : Tab base T xy s) {i : Nat} (hi : i + 1 ≤ 55) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1))
    (hz : s.zf = some (decide (i + 1 = 55))) (hN : wordsVal s.mem base 3776 8 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p}
    (hA : Holds 0 8 s cK (cX rho A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode)) s fun t => CK base ptR s t ∧
      ∃ x y, Holds 0 8 t cK (cX rho A R P x y) ∧ (i + 1 < 55 → t.gpr .r12 = sg (decide (bmag 7 k (i + 1) = 0)) ∧ IsEnt xy k (i + 1) x y) := by
  refine WP.ite (decide (i + 1 = 55)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, _, _, hA, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hT (by omega) hb hN (cK_cS hA)) fun t ⟨kt, t12, x, y, Ht, he⟩ => ⟨kt, x, y, Ht, fun _ => ⟨t12, he⟩⟩

theorem cmp_ok (s : State) {i : Nat} (hi : i ≤ 55) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm 55)]) s fun t => (t.zf = some (decide (i = 55)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (55 : BitVec 32) = BitVec.ofNat 64 55 := by decide
  have e : ∀ i < 56, (BitVec.ofNat 64 i - BitVec.ofNat 64 55 == 0) = decide (i = 55) := by decide
  xrun [hb, e6, e i (by omega)]

theorem step_ok {V : Prop} (H : V → Hyp Cv 55 (2 ^ (64 * 6)) xy k) {s t : State} {i : Nat} (hi : i < 55) (I : LI V base T xy k s i t) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.Comb.step.inline t fun u => LI V base T xy k s (i + 1) u ∧ u.zf = some (decide (i + 1 = 55)) := by
  have e0 : Impl.Fe48.X86_64.P384.Avx2.Comb.step.inline = .seq (.block (CombAvx2.putKeep 224 ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 55)] : List Instr)))
    (.seq (.ite .e (.block []) (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode)) (.seq (CombAvx2.madd 8 SLOTS 224 (mul4 .avx2)).inline (.block [.alu .cmp .rbx (.imm 55)]))) := rfl
  obtain ⟨z, A, R, P, x, y, HA, hz, _⟩ := I.acc
  obtain ⟨h12, hS⟩ := hz hi
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs (o := 224) (by decide) (by decide) I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := 55) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(3520, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), kok_unch I.rdy.kok ub (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Tb := I.tab.next kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi => by rw [bm, wa i hi, h12]
  have db : wordsVal b.mem base 3776 8 = 2 ^ 64 * k := by rw [ub.wordsVal (by decide) (by omega)]; exact I.dg
  have Hb := cK_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Tb hi bb bz db Hb) fun c ⟨kc, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by
    rw [kc.unch.word (fun w hw => by have := (by decide : ∀ w ∈ cW, 3552 ≤ w.1 ∨ w.1 + w.2 ≤ 3520) w hw; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (madd_ok (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  have kd : CK base [] c d := .vs0 rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kbd.keep.gpr _ (by decide)]; exact bb
  refine WP.mono_syms (cmp_ok d hi db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base lpR b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  refine ⟨⟨re, Tb.next kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, ?_, (I.keep.trans (kab.mono (by decide))).trans kbe.keep, ?_,
    decide (bmag 7 k (i + 1) = 0), _, _, _, x'', y'',
    cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd, fun h => ?_, fun h => ?_⟩, ez⟩
  · rw [kbe.unch.wordsVal (by decide) (by omega)]; exact db
  · exact ((I.unch.trans ub).trans kbe.unch).mono (by decide)
  · obtain ⟨c12, he⟩ := hc h
    exact ⟨by rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12, fun v => next' (H v) h (hS v) he⟩
  · rw [← h]; exact hS
end


/-! ## The first entry -/

section
variable {base T : Addr}

def seK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 3, 1⟩]
def seX (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => x | 1 => y | _ => 1
def se1O : List Out := [⟨0, 0, t1 2⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 1⟩, ⟨0, 3, t1 0⟩, ⟨102, 0, t1 0⟩, ⟨102, 1, t1 1⟩]
theorem se1_chk : linChk (par0 .avx2) 8 seK se1O ((List.range 8).flatMap fun i => [Vec.avx2.lds 8 SLOTS i SE i, Vec.avx2.prm i i 3 3 1 0]) = some () := by
  decide +kernel
def s1K : List Ent := one4 ++ eK
theorem se1_le : LeK (outK seK se1O (nn 8)) s1K := by decide +kernel

/-- `[1, 1, y, x]` in the registers, and the entry. -/
def s1X (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => 1 | 1 => 1 | 2 => y | 3 => x | 4 => x | _ => y
/-- With `ρ` as the second factors. -/
def mX (x y : Fin p) (i : Nat) : Fin p := if i < 4 then s1X x y i else if i < 8 then rho else s1X x y (i - 4)

def mK : List Ent := one4 ++ ([⟨yp, 0, 1⟩, ⟨yp, 1, 1⟩, ⟨yp, 2, 1⟩, ⟨yp, 3, 1⟩] ++ eK)
theorem mK_args : Args (par0 .avx2).al 8 (Vec.avx2.yp 8) (pz .avx2) 8 mK := by decide

def se2O : List Out := [⟨110, 0, t1 0⟩, ⟨110, 1, t1 1⟩, ⟨110, 2, t1 2⟩, ⟨110, 3, t1 3⟩, ⟨118, 2, t1 2⟩, ⟨118, 3, t1 3⟩, ⟨102, 0, t1 4⟩, ⟨102, 1, t1 5⟩]
theorem se2_chk : linChk (par0 .avx2) 8 s1K se2O ((List.range 8).flatMap fun i => [Vec.avx2.sts 8 SLOTS SA i i, Vec.avx2.sts 8 SLOTS SB i i]) = some () := by
  decide +kernel
theorem se2_le : LeK (outK s1K se2O (nn 8)) cK := by decide +kernel

theorem ones_ok (s : State) : WP isa (.block [.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)]) s fun t =>
    (t.gpr .r12 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.r12] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem rInv_lt : rInv < p := by unfold VG.Spec.P384.p; decide +kernel

/-- The registers and the entry, after changes below the slots. -/
theorem s1_keep {s t : State} (hs : s.gpr .rdi = base) (hg : t.gpr = s.gpr) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240) (ho : ∀ r < 8, ∀ k, qv t (vreg r) k = qv s (vreg r) k) {f : Nat → Fin p}
    (h : Holds 0 8 s s1K f) : Holds 0 8 t s1K f := fun i hi => by
  have h' := h i hi
  have e : ∀ q k, k < 4 → (q < 8 ∨ 102 ≤ q ∧ q < 110) → pl 0 t q k = pl 0 s q k := fun q k hk hq => by
    rcases hq with hq | hq
    · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (ho q hq k)
    · rw [pl_slot (hg ▸ hs) (by omega), pl_slot hs (by omega), hU.word (fun w hw => by have := hW w hw; omega) (by omega)]
  have hb : ∀ i < 6, ((s1K.getD i .zero).b = 0 ∨ (s1K.getD i .zero).b = 102) ∧ (s1K.getD i .zero).k < 4 := by decide
  have hb' := hb i hi
  generalize s1K.getD i .zero = q at *
  have e' : ∀ j < 8, pl 0 t (q.b + j) q.k = pl 0 s (q.b + j) q.k := fun j hj => e _ _ hb'.2 (by omega)
  exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩

/-- `ρ` as the second factors. -/
theorem riH_ok {s : State} (hs : Scr s base 8192) (hR : RiOk base rInv s.mem) {f : Nat → Fin p} (h : Holds 0 8 s s1K f) :
    WP isa (.block (riY .avx2)) s fun t => CK base [] s t ∧ t.gpr = s.gpr ∧ Holds 0 8 t s1K f ∧ ∀ k < 4, Hd 0 8 t ⟨yp, k, 1⟩ rho := by
  refine WP.mono (riY2_ok hs (by decide) hR 8 (by decide)) fun t ⟨⟨tg, td, tw, tU⟩, hr, ho⟩ => ⟨⟨⟨fun r _ => by rw [tg], td, tw⟩, tU.cover (by decide)⟩, tg, ?_, fun k hk => ?_⟩
  · exact s1_keep hs.rdi tg tU (by decide) ho h
  · have hdi : t.gpr .rdi = base := by rw [tg]; exact hs.rdi
    have hv : ∀ j < 8, pl 0 t (63 + j) k = (rInv / 2 ^ (48 * j) % 2 ^ 48 : Nat) := fun j hj => by
      have hlt : rInv / 2 ^ (48 * j) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
      have e : (BitVec.ofNat 64 (rInv / 2 ^ (48 * j) % 2 ^ 48)).toNat = rInv / 2 ^ (48 * j) % 2 ^ 48 := by rw [BitVec.toNat_ofNat]; omega
      rw [pl_slot hdi (by omega), show 32 * (63 + j - 32) + 8 * k = 992 + 32 * j + 8 * k by omega, hr j hj k hk, toInt48 (by rw [e]; exact hlt), e]
    refine ⟨fun j hj => ?_, ?_⟩
    · show -(1 * (3 * 2 ^ 55) : Nat) ≤ pl 0 t (63 + j) k ∧ pl 0 t (63 + j) k ≤ (1 * (3 * 2 ^ 55) : Nat)
      rw [hv j hj]; have := Nat.mod_lt (rInv / 2 ^ (48 * j)) (show 0 < 2 ^ 48 by decide); omega
    · have hs' : numL (fun j => pl 0 t (63 + j) k) 8 = (rInv : Nat) := sum_limbs (Nat.lt_trans rInv_lt p_lt') _ hv
      show ofI p (numL (fun j => pl 0 t (63 + j) k) 8) = _
      rw [hs', ofI_natCast]; rfl

theorem set_ok {s : State} (hc : CR base s) (hR : RiOk base rInv s.mem) {x y : Fin p} (hE : Holds 0 8 s eK (e4 x y)) :
    WP isa Impl.Fe48.X86_64.P384.Avx2.Comb.set.inline s fun t => CK base [.rax, .r12] s t ∧ t.gpr .r12 = sg true ∧
      Holds 0 8 t cK (cX rho ⟨x * rho, y * rho, 1⟩ (y * rho) (x * rho) x y) := by
  have hn := hc.scr.nowrap
  have e0 : Impl.Fe48.X86_64.P384.Avx2.Comb.set.inline = .seq (.block Impl.Fe48.X86_64.P384.Avx2.Comb.set1)
    (.seq (.block (mlC .avx2)) (.block Impl.Fe48.X86_64.P384.Avx2.Comb.set2)) := rfl
  rw [e0]
  apply WP.seq
  unfold Impl.Fe48.X86_64.P384.Avx2.Comb.set1
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa (by decide) ax 7 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [← List.append_assoc, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (st3_ok sb (by decide) (Or.inl ⟨rfl, rfl⟩)) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have L3 : Lane base 3 (BitVec.ofNat 64 1) c.mem := ⟨c3, fun i hi h1 => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Uc.word (by simp; omega) (by omega)]; exact zb j (by omega)⟩
  have hW : ∀ w ∈ ((2264, 8) :: (List.range 7).map fun i => (2264 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 2496 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 c ⟨102, l, 1⟩ z :=
    hd_unch hc.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 8 c seK (seX x y) := by
    intro i hi
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact kl 0 (by decide) (hE 0 (by decide))
    · exact kl 1 (by decide) (hE 1 (by decide))
    · exact L3.hd sc'.rdi (by decide) (by decide)
  have lc : CK base [.rax] s c := ⟨(ka.trans (kb.mono (by simp))).trans kc, U.cover fun w hw => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := hc.ck lc (by decide)
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) rc.ctx Hc se1_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  have lf : CK base [] c f := .vs0 rc.scr.rdi (r.vs rc.ctx.small)
  have rf := rc.ck lf (by decide)
  have Hf : Holds 0 8 f s1K (s1X x y) := holds_le hf se1_le fun i hi => by
    have hi : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  have Rf : RiOk base rInv f.mem := fun i hi => by
    rw [(lc.trans (lf.mono (by simp))).unch.word (d := RI + 8 * i) (fun w hw => by
      simp only [cW, lW, xz, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold RI <;> omega) (by unfold RI; omega)]
    exact hR i hi
  refine WP.mono (riH_ok rf.scr Rf Hf) fun g ⟨lg, gg, Hg, hy⟩ => ?_
  have rg := rf.ck lg (by decide)
  have H : Holds 0 8 g mK (mX x y) := by
    intro i hi
    have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Hg 0 (by decide)
    · exact Hg 1 (by decide)
    · exact Hg 2 (by decide)
    · exact Hg 3 (by decide)
    · exact hy 0 (by decide)
    · exact hy 1 (by decide)
    · exact hy 2 (by decide)
    · exact hy 3 (by decide)
    · exact Hg 4 (by decide)
    · exact Hg 5 (by decide)
  have lcg : CK base [.rax] s g := (lc.trans (lf.mono (by simp))).trans (lg.mono (by simp))
  apply WP.seq
  refine WP.mono ((prods0 (A := .avx2)).mul_ok rg.ctx mK_args H) fun u ⟨vu, Hu⟩ => ?_
  have lu : CK base [] g u := .vs0 rg.scr.rdi vu
  have ru := rg.ck lu (by decide)
  unfold Impl.Fe48.X86_64.P384.Avx2.Comb.set2
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0 .avx2) (by decide) ru.ctx Hu se2_chk) fun v ⟨⟨_, r⟩, hv⟩ => ?_
  have lv : CK base [] u v := .vs0 ru.scr.rdi (r.vs ru.ctx.small)
  have rv := ru.ck lv (by decide)
  refine WP.mono (ones_ok v) fun t ⟨⟨t12, tm⟩, kt⟩ => ⟨(((lcg.trans (lu.mono (by simp))).trans (lv.mono (by simp))).mono (by decide)).trans (.regs (kt.mono (by decide)) tm), t12, ?_⟩
  refine cK_un rv.scr.rdi ((kt.gpr _ (by decide)).trans rv.scr.rdi) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp)
    (holds_le hv se2_le fun i hi => ?_)
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine (one_term _ _).trans ?_ <;> simp [Fe48.X86_64.Comb.cX, mX, s1X, Fin.mul_one, Fin.one_mul]
end


/-! ## The set-up -/

section
variable {base T : Addr}

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1024, 48), (3296, 224), (3776, 64), (6016, 64)]

theorem zero_ok {s : State} (hs : Scr s base 8192) :
    WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc Impl.Fe48.X86_64.P384.Avx2.Comb.KD) .rax, .store (sc (Impl.Fe48.X86_64.P384.Avx2.Comb.KD + 56)) .rax]) s
      fun t => (Mont.word t.mem base 3776 = 0 ∧ Mont.word t.mem base 3832 = 0 ∧ Unch base [(3776, 64)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc Impl.Fe48.X86_64.P384.Avx2.Comb.KD) = t.gpr .rdi + BitVec.ofNat 64 3776 := ea_sc t _
  have e' (t : State) : t.ea (sc (Impl.Fe48.X86_64.P384.Avx2.Comb.KD + 56)) = t.gpr .rdi + BitVec.ofNat 64 3832 := ea_sc t _
  have w := in_wr hs (d := 3776) (n := 8) (by decide) (by decide)
  have w' := in_wr hs (d := 3832) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, e', hdi, w, w']
  have u1 := (writeW_outside s.mem base (d := 3776) (0 : BitVec 64) (by omega)).unch
  have u2 := (writeW_outside (s.mem.writeW (base + BitVec.ofNat 64 3776) (0 : BitVec 64)) base (d := 3832) (0 : BitVec 64) (by omega)).unch
  exact ⟨(u2.word (by decide) (by omega)).trans (word_writeW_self ..), word_writeW_self .., (u1.trans u2).cover (by decide)⟩

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.Comb.KC)),
    .alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 Impl.Fe48.X86_64.P384.Avx2.Comb.KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P384.Avx2.Comb.init) s fun t => CR base t ∧ RiOk base rInv t.mem ∧
    t.gpr .rbx = 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ k', wordsVal t.mem base 3776 8 = 2 ^ 64 * k' ∧
      (0 < wordsVal s.mem base 1552 6 → wordsVal s.mem base 1552 6 < Cv.n → Od Cv.n (wordsVal s.mem base 1552 6) k') := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P384.Avx2.Comb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, az', Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 6 ha (o := 3784) (a := 1552) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 6) (nv := Cv.n) (k := 3784) (t := 1024) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 8) (o := RI) (x := limbWords rInv) (by unfold RI; decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hc.of_keepRegs kg (by decide)
  have Ug := Og.unch
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 28) (o := 3296) (x := knum .avx2) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e :=
    (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans
      (((kg.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide)))
  have Ugd := Ug.trans Ud
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kok_of dv, by rw [e10, hd.rdi]⟩, ?_, eb, K, ?_, wordsVal c.mem base 3784 6, ?_, fun h0 h1 => ?_⟩
  · intro i hi
    have Ra : Mont.word g.mem base (RI + 8 * i) = BitVec.ofNat 64 (rInv / 2 ^ (48 * i) % 2 ^ 48) := by
      apply BitVec.eq_of_toNat_eq
      rw [← wordsVal_word (o := RI) hi, gv, BitVec.toNat_ofNat]
      exact (by decide +kernel : ∀ i < 8, limbWords rInv / 2 ^ (64 * i) % 2 ^ 64 = rInv / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi
    rw [em, Ud.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; unfold RI; dsimp only; omega) (by unfold RI; omega)]; exact Ra
  · rw [em]; exact ((Ua.trans Ob.unch).trans (Uc.trans Ugd)).cover (by decide)
  · have z : Mont.word e.mem base 3776 = 0 := by
      rw [em, Ugd.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    have z' : Mont.word e.mem base 3832 = 0 := by
      rw [em, Ugd.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az'
    rw [top_zero (k := 7) z', wordsVal, z, em, Ugd.wordsVal (by decide) (by omega), cv]
    exact Nat.zero_add _
  · rw [cv]
    unfold Od
    split
    · rfl
    · rcases he with he | he <;> omega
end


/-! ## The conversion -/

section
variable {base T : Addr}

def ouO : List Out := [⟨0, 0, t1 3⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 0⟩, ⟨0, 3, t1 0⟩, ⟨yp, 0, t1 1⟩, ⟨yp, 1, t1 0⟩, ⟨yp, 2, t1 1⟩, ⟨yp, 3, t1 1⟩]
def ouB : List Blk := [.lin ouO (CombAvx2.out 8 SLOTS), .mul]

theorem ou_run : Run (par0 .avx2) 8 yp (pz .avx2) cK ouB one4 := by decide +kernel

theorem ouX {m : Nat} [NeZero m] (ρ : Fin m) (A : J3 m) (R P x y : Fin m) : seqX (cX ρ A R P x y) ouB 0 = A.X * (A.Z * A.Z * A.Z * ρ) ∧
    seqX (cX ρ A R P x y) ouB 1 = A.Y * (A.Z * A.Z * ρ) ∧ seqX (cX ρ A R P x y) ouB 2 = A.Z * A.Z * ρ * (A.Z * A.Z * A.Z * ρ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ouB, seqX, Blk.val, outX, ouO, t1, evF, ml4, Fe48.X86_64.Comb.cX, fin1, Fin.one_mul]

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(736, 192), (2240, 1056), (4048, 48)] ++ xz .avx2

theorem fr_trans {s t u : State} (h : Fr base 8192 oW s t) (h' : Fr base 8192 oW t u) : Fr base 8192 oW s u :=
  ⟨h'.scr, h.keep.trans h'.keep, (h.unch.trans h'.unch).cover fun w hw => ⟨w, by
    rcases List.mem_append.1 hw with hw | hw <;> exact hw, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- A lane of the last product into words. -/
theorem lane_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 oW s t) (hM : ModOkW M 8192 p s.mem base) {l o : Nat} (hl : l < 4)
    (ho : o = 736 ∨ o = 784 ∨ o = 832) (hb : ln base t.mem l < 2 * p) :
    WP isa (.block (pack M l o)) t fun u => wordsVal u.mem base o 6 = ln base t.mem l % p ∧ Fr base 8192 oW s u ∧
      Unch base [(o, 48), (4048, 48)] t.mem u.mem := by
  have hM' := hM.unch F.unch (by rw [h.n, h.mo]; decide) F.scr.nowrap
  refine WP.mono (pack_ok (m := p) F.scr (by decide) h.n hM' (by rw [h.tmp]; decide) hl (by omega) (by omega) (by rw [h.mo]; omega) hb) fun u ⟨v, k, U⟩ => ?_
  rw [h.tmp] at U
  refine ⟨v, F.next k (by decide) U fun w hw => ?_, U⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(736, 192), by simp [oW], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(4048, 48), by simp [oW], by decide, by decide⟩

theorem toR_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {x : Nat → Fin p} (hH : Holds 0 8 s one4 x) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.Comb.toR M).inline s fun t => Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧ tm base t.mem 736 = x 0 * rho ∧ tm base t.mem 784 = x 1 * rho ∧ tm base t.mem 832 = x 2 := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.Comb.toR M).inline = .seq (.block ((carE .avx2 ++ save Impl.Fe48.X86_64.ST .avx2) ++
      (([.vop .vzeroupper] : List Instr) ++ (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 832 832 880]).inline := by
    simp only [Impl.Fe48.X86_64.P384.Avx2.Comb.toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ln_ok (A := .avx2) hc.ctxp hc.scr.rdi (by decide) hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 oW s a := (Fr.refl hc.scr).vs va (mem_xz (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  rw [WP.block_append_iff]
  refine WP.mono (lane_ok h Fb hM (l := 0) (o := 736) (by decide) (by decide) (ha 0 (by decide)).1) fun c ⟨c1, Fc, Uc⟩ => ?_
  rw [WP.block_append_iff]
  have lc (l : Nat) (hl : l < 4) : ln base c.mem l = ln base b.mem l := ln_eq Uc (by decide) hl
  refine WP.mono (lane_ok h Fc hM (l := 1) (o := 784) (by decide) (by decide) (by rw [lc 1 (by decide)]; exact (ha 1 (by decide)).1)) fun d ⟨d1, Fd, Ud⟩ => ?_
  rw [lc 1 (by decide)] at d1
  rw [WP.block_append_iff]
  have ld (l : Nat) (hl : l < 4) : ln base d.mem l = ln base b.mem l := (ln_eq Ud (by decide) hl).trans (lc l hl)
  refine WP.mono (lane_ok h Fd hM (l := 2) (o := 832) (by decide) (by decide) (by rw [ld 2 (by decide)]; exact (ha 2 (by decide)).1)) fun e ⟨e1, Fe, Ue⟩ => ?_
  rw [ld 2 (by decide)] at e1
  obtain ⟨c2, hc2, hl2, hm2⟩ := r2
  refine WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 768 % Spec.P384.p) (by decide) (by decide +kernel)) fun f ⟨f1, kf, Of⟩ => ?_
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans c1
  have g1 := ((Ue.trans Uf).wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans d1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans e1
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 832 832 880] (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) (W' := [(832, 48), (4048, 48)]) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  have q0 : tm base f.mem 736 = x 0 * rho := by rw [tm_rho, g0, o, (ha 0 (by decide)).2]
  have q1 : tm base f.mem 784 = x 1 * rho := by rw [tm_rho, g1, o, (ha 1 (by decide)).2]
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops1 _).1.trans q0), (V 784 (by decide)).2.trans ((ops1 _).2.1.trans q1),
    (V 832 (by decide)).2.trans ((ops1 _).2.2.trans ?_)⟩
  unfold tm
  rw [g2, f1, hm2, o, (ha 2 (by decide)).2]

theorem conv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A : J3 p} {R P x y : Fin p}
    (hA : Holds 0 8 s cK (cX rho A R P x y)) :
    WP isa (.seq (.block (CombAvx2.out 8 SLOTS)) (.seq (.block (mlC .avx2)) (Impl.Fe48.X86_64.P384.Avx2.Comb.toR M).inline)) s fun t =>
      Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = rho * rho * (A.X * (A.Z * A.Z * A.Z)) ∧ tm base t.mem 784 = rho * rho * (A.Y * (A.Z * A.Z)) ∧
      tm base t.mem 832 = rho * rho * (A.Z * A.Z * (A.Z * A.Z * A.Z)) := by
  obtain ⟨o0, o1, o2⟩ := ouX rho A R P x y
  have h1 : WP isa (seqC (sqC .avx2) (mlC .avx2) ouB) s _ := run_ok prods0 (by decide) ou_run hc.ctx hA (fun _ _ => rfl)
  refine WP.seq (WP.mono (WP.seq_iff.1 h1) fun a ha => WP.seq (WP.mono ha fun b ⟨vb, _, Hb⟩ => ?_))
  have lb : CK base [] s b := .vs0 hc.scr.rdi vb
  have rb := hc.ck lb (by decide)
  have Fb : Fr base 8192 oW s b := (Fr.refl hc.scr).next (rs := []) lb.keep (by decide) (by have := vb.mem; rw [hc.scr.rdi] at this; exact this)
    (W' := (2240, 1056) :: xz .avx2) (by decide)
  refine WP.mono (toR_ok h rb (hM.unch Fb.unch (by rw [h.n, h.mo]; decide) hc.scr.nowrap) Hb) fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ?_
  refine ⟨fr_trans Fb Ft, Mt, lt, ?_, ?_, ?_⟩
  · rw [x0, o0]; grind
  · rw [x1, o1]; grind
  · rw [x2, o2]; grind
end


/-! ## The comb -/

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(640, 896), (1792, 96), (1952, 32), (2048, 64), (2240, 1312), (3648, 96), (3776, 64), (3968, 64), (4048, 48), (6016, 64), (7936, 256)]

theorem n_lt : Cv.n < 2 ^ (64 * 6) := by decide +kernel

theorem rho2 : rho * rho ≠ 0 := by decide +kernel

theorem ri_unch {m m' : Mem} (h : RiOk base rInv m) (hU : Unch base cW m m') : RiOk base rInv m' := fun i hi => by
  rw [hU.word (d := RI + 8 * i) (fun w hw => by
    simp only [cW, lW, xz, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold RI <;> omega) (by unfold RI; omega)]
  exact h i hi

/-- What the loop starts with, and then ends with. -/
structure St (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k k' i : Nat) (s t : State) : Prop where
  od : 0 < k → k < Cv.n → Od Cv.n k k'
  inv : ∃ a, KeepRegs (powClob 6) s a ∧ Unch base iW s.mem a.mem ∧ LI (0 < k ∧ k < Cv.n) base T xy k' a i t

theorem start_ok {s : State} (hs : Scr s base 8192) (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k')
    {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) {c : Prog isa} {Q : State → Prop} (hQ : ∀ k' t, St base T xy k k' 0 s t → WP isa c t Q) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P384.Avx2.Comb.init) (.seq (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode)
      (.seq Impl.Fe48.X86_64.P384.Avx2.Comb.set.inline c))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, k', dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ta (j := 0) (by decide) ab dk) fun b ⟨kb, x, y, Hb, he⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (set_ok rb (ri_unch Ra kb.unch) Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base lpR a c := (kb.mono (by decide)).trans (kc.mono (by decide))
  refine hQ k' c ⟨hk', a, ka.mono (by decide), Ua, rc, Ta.next kac.keep kac.unch (by decide) (sc.trans sb), by
    rw [kc.keep.gpr _ (by decide), kb.keep.gpr _ (by decide)]; exact ab,
    (kac.unch.wordsVal (by decide) (by omega)).trans dk, kac.keep, kac.unch.mono (by decide), true, _, _, _, _, _, Hc, fun _ => ⟨c12, fun v => ?_⟩,
    fun h => absurd h (by decide)⟩
  have V := (hk' v.1 v.2).odd (by decide) v
  have HV := H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact HV.fst' (ent_rep HV (by decide) he)

theorem loop_ok (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k k' : Nat} {s t : State} (h : St base T xy k k' 0 s t) :
    WP isa (.loop Impl.Fe48.X86_64.P384.Avx2.Comb.step.inline .ne) t fun u => St base T xy k k' 55 s u := by
  obtain ⟨a, ka, Ua, I⟩ := h.inv
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp Cv 55 (2 ^ (64 * 6)) xy k' := by
    have V := (h.od v.1 v.2).odd (by decide) v
    exact H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact WP.mono (countLoop_ok (Q := fun t => LI (0 < k ∧ k < Cv.n) base T xy k' a 55 t) (Inv := fun r t => LI (0 < k ∧ k < Cv.n) base T xy k' a (55 - r) t) (n := 55)
    (fun r t h1 h2 hi => WP.mono (step_ok HV (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show 55 - (r - 1) = 55 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) (by decide) I) fun u hu => ⟨h.od, a, ka, Ua, hu⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (Impl.Fe48.X86_64.P384.Avx2.Comb.comb M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (Impl.Fe48.X86_64.P384.Avx2.Comb.comb M).inline = .seq (.block Impl.Fe48.X86_64.P384.Avx2.Comb.init)
      (.seq (.block Impl.Fe48.X86_64.P384.Avx2.Comb.pointCode) (.seq Impl.Fe48.X86_64.P384.Avx2.Comb.set.inline
      (.seq (.loop Impl.Fe48.X86_64.P384.Avx2.Comb.step.inline .ne) (.seq (.block (CombAvx2.out 8 SLOTS)) (.seq (.block (mlC .avx2))
      (.seq (Impl.Fe48.X86_64.P384.Avx2.Comb.toR M).inline
        (.block (Impl.Mont.X86_64.sub M P384.Comb.S1 208 P384.Comb.RY ++ Impl.Fe48.X86_64.Comb.parity P384.Comb.KS ++
          Impl.Weierstrass.X86_64.sel 6 P384.Comb.RY P384.Comb.RY P384.Comb.S1)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine start_ok hs hT H hk fun k' c Sc => WP.seq (WP.mono (loop_ok H Sc) fun d Sd => ?_)
  obtain ⟨a, ka, Ua, Id⟩ := Sd.inv
  obtain ⟨z, A, R, P, x, y, HA, _, hA⟩ := Id.acc
  have hA := hA rfl
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.unch).cover (by decide)
  have kad : KeepRegs (powClob 6) s d := ka.trans (Id.keep.mono (by decide))
  have v (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal d.mem base o 6 = wordsVal s.mem base o 6 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (WP.seq_iff.1 (conv_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA)) fun _ h' => WP.seq (WP.mono (WP.seq_iff.1 h')
    fun _ h' => WP.seq (WP.mono h' fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)))
  have w (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal e.mem base o 6 = wordsVal s.mem base o 6 :=
    (Fe.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (P384.Comb.sign_ok' h Fe.scr Me ((w 208 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 1552 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 736 ∨ o = 832) : wordsVal t.mem base o 6 = wordsVal e.mem base o 6 := Ft.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 736 ∨ o = 832) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_, fun h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
  · have V := (Sd.od h0 h1).odd (by decide) ⟨h0, h1⟩
    exact res_rep (H k' V.1 (Nat.lt_trans V.2 n_lt)) rho2 (by decide) h0 h1 (Sd.od h0 h1) (hA ⟨h0, h1⟩) ((te _ (by simp)).trans ex) ey ((te _ (by simp)).trans ez) ty
end

end VG.Proof.Fe48.X86_64.P384.Avx2.Comb
