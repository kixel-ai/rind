module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
public import VerifiedGarbage.Proof.Weierstrass.CoZTable
import VerifiedGarbage.Proof.Mont.X86_64.CsubS
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Mont.X86_64.Chain
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: the window method for any working space, proved without the code of ECDH

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: the window method around its loop

The accumulator out of the vectors (`out_ok`, `pack_ok`), and the table of odd multiples (`vtab_ok`): co-Z additions of `2 P`
(`cz`) give the multiples in order with their `Z`s' ratios (`tfwd_ok`), and one inversion and the ratios, in the other order,
give their affine coordinates (`tback_ok`). Then the method itself (`vwindow_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Impl.Mont (Mod)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.MlKem.X86_64 (WP.keep)

/-- The word of limb `i` of lane `l` of slot `ST`. -/
def lw (base : Addr) (m : Mem) (l i : Nat) : BitVec 64 := word m base (3008 + 32 * i + 8 * l)

theorem packO_val (a b c d : BitVec 64) : (a <<< 48).toNat + 2 ^ 64 * ((a >>> 16).toNat + 2 ^ 64 * ((b <<< 16).toNat + 2 ^ 64 * ((c <<< 48 ||| b >>> 48).toNat +
    2 ^ 64 * ((c >>> 16).toNat + 2 ^ 64 * ((d <<< 16).toNat + 2 ^ 64 * (d >>> 48).toNat))))) =
    2 ^ 48 * a.toNat + 2 ^ 144 * b.toNat + 2 ^ 240 * c.toNat + 2 ^ 336 * d.toNat := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  rw [BitVec.toNat_or, Nat.or_comm]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [show c.toNat * 2 ^ 48 % 2 ^ 64 = c.toNat % 2 ^ 16 * 2 ^ 48 by omega, shl_or (by omega)]
  omega

theorem packE_val (a b c d : BitVec 64) : a.toNat + 2 ^ 64 * ((b <<< 32).toNat + 2 ^ 64 * ((b >>> 32).toNat + 2 ^ 64 * (c.toNat +
    2 ^ 64 * ((d <<< 32).toNat + 2 ^ 64 * (d >>> 32).toNat)))) =
    a.toNat + 2 ^ 96 * b.toNat + 2 ^ 192 * c.toNat + 2 ^ 288 * d.toNat := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem la_eq (l i : Nat) : la Impl.Fe48.X86_64.ST l i = 3008 + 32 * i + 8 * l := by unfold la Impl.Fe48.X86_64.ST SLOTS; omega

section
variable {base : Addr} {size : Nat} {s : State}

theorem packO_ok (hs : Scr s base size) (hz : 3536 ≤ size) {l : Nat} (hl : l < 4) :
    WP isa (.block (packO l)) s fun t => (regsVal t [.r8, .rax, .r9, .r10, .rdx, .r11] + 2 ^ 384 * (t.gpr .r14).toNat =
      2 ^ 48 * (lw base s.mem l 1).toNat + 2 ^ 144 * (lw base s.mem l 3).toNat + 2 ^ 240 * (lw base s.mem l 5).toNat + 2 ^ 336 * (lw base s.mem l 7).toNat ∧
      t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r14] s t := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (i : Nat) : t.ea (sc (la Impl.Fe48.X86_64.ST l i)) = t.gpr .rdi + BitVec.ofNat 64 (3008 + 32 * i + 8 * l) := by rw [la_eq]; exact ea_sc t _
  have r (i : Nat) (hi : i < 8) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (3008 + 32 * i + 8 * l)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  obtain r1 := r 1 (by decide); obtain r3 := r 3 (by decide); obtain r5 := r 5 (by decide); obtain r7 := r 7 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 1 <<< 48 ∧ t.gpr .rax = lw base s.mem l 1 >>> 16 ∧ t.gpr .r9 = lw base s.mem l 3 <<< 16 ∧
    t.gpr .r10 = (lw base s.mem l 5 <<< 48 ||| lw base s.mem l 3 >>> 48) ∧ t.gpr .rdx = lw base s.mem l 5 >>> 16) ∧
    (t.gpr .r11 = lw base s.mem l 7 <<< 16 ∧ t.gpr .r14 = lw base s.mem l 7 >>> 48) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packO]
    xrun [e, hdi, r1, r3, r5, r7]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine Eq.trans ?_ (packO_val (lw base s.mem l 1) (lw base s.mem l 3) (lw base s.mem l 5) (lw base s.mem l 7))
    simp only [regsVal, a1, a2, a3, a4, a5, a6, a7]
    omega

theorem packE_ok (hs : Scr s base size) (hz : 3536 ≤ size) {l : Nat} (hl : l < 4) :
    WP isa (.block (packE l)) s fun t => (regsVal t [.r8, .r9, .r10, .r11, .r12, .r13] =
      (lw base s.mem l 0).toNat + 2 ^ 96 * (lw base s.mem l 2).toNat + 2 ^ 192 * (lw base s.mem l 4).toNat + 2 ^ 288 * (lw base s.mem l 6).toNat ∧
      t.mem = s.mem) ∧ KeepRegs [.r8, .r9, .r10, .r11, .r12, .r13] s t := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (i : Nat) : t.ea (sc (la Impl.Fe48.X86_64.ST l i)) = t.gpr .rdi + BitVec.ofNat 64 (3008 + 32 * i + 8 * l) := by rw [la_eq]; exact ea_sc t _
  have r (i : Nat) (hi : i < 8) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (3008 + 32 * i + 8 * l)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  obtain r0 := r 0 (by decide); obtain r2 := r 2 (by decide); obtain r4 := r 4 (by decide); obtain r6 := r 6 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 0 ∧ t.gpr .r9 = lw base s.mem l 2 <<< 32 ∧ t.gpr .r10 = lw base s.mem l 2 >>> 32 ∧
    t.gpr .r11 = lw base s.mem l 4) ∧ (t.gpr .r12 = lw base s.mem l 6 <<< 32 ∧ t.gpr .r13 = lw base s.mem l 6 >>> 32) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packE]
    xrun [e, hdi, r0, r2, r4, r6]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine Eq.trans ?_ (packE_val (lw base s.mem l 0) (lw base s.mem l 2) (lw base s.mem l 4) (lw base s.mem l 6))
    simp only [regsVal, a1, a2, a3, a4, a5, a6]
    omega

/-- The number of a lane of slot `ST`. -/
def ln (base : Addr) (m : Mem) (l : Nat) : Nat :=
  (lw base m l 0).toNat + 2 ^ 48 * ((lw base m l 1).toNat + 2 ^ 48 * ((lw base m l 2).toNat + 2 ^ 48 * ((lw base m l 3).toNat +
    2 ^ 48 * ((lw base m l 4).toNat + 2 ^ 48 * ((lw base m l 5).toNat + 2 ^ 48 * ((lw base m l 6).toNat + 2 ^ 48 * (lw base m l 7).toNat))))))

theorem ln_unch {W : List (Nat × Nat)} {m m' : Mem} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1) {l : Nat} (hl : l < 4) :
    ∀ i < 8, lw base m' l i = lw base m l i := fun i hi =>
  hU.word (fun w hw => by have := hW w hw; omega) (by omega)

theorem ln_eq {W : List (Nat × Nat)} {m m' : Mem} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1) {l : Nat} (hl : l < 4) :
    ln base m' l = ln base m l := by
  have h := ln_unch hU hW hl
  unfold ln
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem pack_ok {M : Mod} {m : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) (h6 : M.n = 6) (hM : ModOkW M size m s.mem base)
    (ht : M.tmp + 48 ≤ 2240 ∨ 3536 ≤ M.tmp) {l o : Nat} (hl : l < 4) (ho : o + 48 ≤ size) (ho' : o + 48 ≤ 2240 ∨ 3536 ≤ o)
    (hmo : M.mo + 48 ≤ o ∨ o + 48 ≤ M.mo) (hb : ln base s.mem l < 2 * m) :
    WP isa (.block (pack M l o)) s fun t => wordsVal t.mem base o 6 = ln base s.mem l % m ∧
      KeepRegs [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ Unch base [(o, 48), (M.tmp, 48)] s.mem t.mem := by
  have hn := hs.nowrap
  simp only [pack, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (packO_ok hs hz hl) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok [.r8, .rax, .r9, .r10, .rdx, .r11] ha (o := o) (by simp only [List.length]; omega) (by decide)) fun b ⟨b1, kb, Ob⟩ => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have Ub : Unch base [(o, 48)] s.mem b.mem := by rw [← am]; exact Ob.unch
  have eb := ln_unch Ub (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ho') hl
  rw [WP.block_append_iff]
  refine WP.mono (packE_ok hb' hz hl) fun c ⟨⟨c1, cm⟩, kc⟩ => ?_
  have hc := hb'.of_keepRegs kc (by decide)
  rw [eb 0 (by decide), eb 2 (by decide), eb 4 (by decide), eb 6 (by decide)] at c1
  have c14 : c.gpr .r14 = a.gpr .r14 := by rw [kc.gpr _ (by decide), kb.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (chainAdd_ok hc (t := .r8) (ts := [.r9, .r10, .r11, .r12, .r13]) (b := o)
    (by simp only [List.length]; omega) (by unfold Fresh; decide)) fun d ⟨cy, dc, d1, kd⟩ => ?_
  have hd := hc.of_keeps kd (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adcZ_ok d .r14 dc) fun e ⟨cy', _, e1, ke⟩ => ?_
  have he := hd.of_keeps ke (by decide)
  have em : e.mem = b.mem := by rw [ke.2.1, kd.2.1, cm]
  have hmlt : m < 2 ^ 384 := by have := hM.val ▸ wordsVal_lt s.mem base M.mo M.n; rw [h6, show 64 * 6 = 384 from rfl] at this; exact this
  -- the sum
  have hV : regsVal e [.r8, .r9, .r10, .r11, .r12, .r13] + 2 ^ 384 * (e.gpr .r14).toNat = ln base s.mem l := by
    have r : regsVal e [.r8, .r9, .r10, .r11, .r12, .r13] = regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] := by
      simp only [regsVal, ke.1 .r8 (by decide), ke.1 .r9 (by decide), ke.1 .r10 (by decide), ke.1 .r11 (by decide), ke.1 .r12 (by decide), ke.1 .r13 (by decide)]
    have d1' : regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] + 2 ^ 384 * cy.toNat =
      regsVal c [.r8, .r9, .r10, .r11, .r12, .r13] + wordsVal c.mem base o 6 := by
      rw [show 64 * [Reg.r8, .r9, .r10, .r11, .r12, .r13].length = 384 from rfl] at d1; exact d1
    have b1' : wordsVal b.mem base o 6 = regsVal a [.r8, .rax, .r9, .r10, .rdx, .r11] := b1
    rw [cm, b1', c1] at d1'
    rw [kd.1 .r14 (by decide), c14] at e1
    rw [r]
    unfold ln at hb ⊢
    have l0 := regsVal_lt d [.r8, .r9, .r10, .r11, .r12, .r13]
    have l1 : regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] < 2 ^ 384 := by rw [show 64 * [Reg.r8, .r9, .r10, .r11, .r12, .r13].length = 384 from rfl] at l0; exact l0
    clear l0 r d1 b1 b1' c1 eb Ub Ob dc
    have hc1 : cy.toNat ≤ 1 := Bool.toNat_le _
    have hc2 : cy'.toNat ≤ 1 := Bool.toNat_le _
    omega
  have Ube : Unch base [(o, 48)] s.mem e.mem := by rw [em]; exact Ub
  have hmt := hM.mo; have htz := hM.tmp; have hsep := hM.sep; have hval := hM.val
  rw [h6] at hmt htz hsep hval
  rw [WP.block_append_iff]
  refine WP.mono (csub_ok he (M := M) (m := m) (ts := [.r8, .r9, .r10, .r11, .r12, .r13]) (top := .r14) (by rw [h6]; rfl) (by rw [h6]; decide)
    (by unfold Fresh; decide) hM.mo hM.tmp hM.sep (Mod.ok_sparse hM.red)
    (by rw [h6, Ube.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hmo) (by omega)]; exact hval)
    (by rw [h6, show 64 * 6 = 384 from rfl, hV]; exact hb)) fun f ⟨f1, kf, Of⟩ => ?_
  rw [h6, show 64 * 6 = 384 from rfl, hV] at f1
  rw [h6] at Of
  have hf := he.of_keepRegs kf (by decide)
  refine WP.mono (stores_ok [.r8, .r9, .r10, .r11, .r12, .r13] hf (o := o) (by simp only [List.length]; omega) (by decide)) fun t ⟨t1, kt, Ot⟩ => ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [← f1]; exact t1
  · exact ((((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans ((Keeps.regs kd).mono (by decide))).trans
      ((Keeps.regs ke).mono (by decide))).trans (kf.mono (by decide))).trans (kt.mono (by decide))
  · exact ((Ube.trans Of.unch).trans Ot.unch).mono (by simp)

end

/-! ## Out of the vectors -/

section
open VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64
open VG.Spec.P384 (p)

variable {A : Vec}

/-- The accumulator in its slots after an addition or a doubling. -/
abbrev accT : List Ent := accK.drop 4

theorem out1_chk : linChk (par A) 8 accT out1O (out1 8 SLOTS A) = some () := by cases A <;> decide +kernel

theorem carOut : check { par A with zs := [(2496, 800)] } p (bd 8 (-(31 * 2 ^ 57)) (-2 ^ 63)) (bd 8 (31 * 2 ^ 57) (2 ^ 63 - 1)) (linR (p - 1) (wds 8) (rg 0 8)) (wds 8) (rg 0 8)
    ivO (ivO + 2 ^ 48 + 2 ^ 16) (carE A) = some () := by cases A <;> decide +kernel

theorem save_chk : linChk (par A) 1 (saveK 8) (saveO 8 126) (save Impl.Fe48.X86_64.ST A) = some () := by cases A <;> decide +kernel

theorem ln_val {base : Addr} {m : Mem} {l : Nat} {v : Nat → Int} (h : ∀ i < 8, ((lw base m l i).toNat : Int) = v i) :
    ((ln base m l : Nat) : Int) = numL v 8 := by
  show _ = v 0 + 2 ^ 48 * (v 1 + 2 ^ 48 * (v 2 + 2 ^ 48 * (v 3 + 2 ^ 48 * (v 4 + 2 ^ 48 * (v 5 + 2 ^ 48 * (v 6 + 2 ^ 48 * (v 7 + 2 ^ 48 * 0)))))))
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide), ← h 6 (by decide), ← h 7 (by decide)]
  unfold ln
  omega

theorem p_lt : 2 ^ 384 - 2 ^ 130 < p := by decide +kernel

theorem ln_lt {base : Addr} {m : Mem} {l : Nat} (h : ∀ i < 8, (lw base m l i).toNat ≤ 2 ^ 48 + 2 ^ 16) : ln base m l < 2 * p := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  have := p_lt
  unfold ln
  omega

attribute [local irreducible] VG.Spec.P384.p

/-- The registers' elements, in slot `ST`. -/
theorem ln_ok {s : State} {base : Addr} (hc : Ctx (par A) s) (hdi : s.gpr .rdi = base) {x : Nat → Fin p} {K : List Ent}
    (hK : 4 ≤ K.length ∧ ∀ i < 4, (K.getD i .zero).b = 0 ∧ (K.getD i .zero).k = i ∧ (K.getD i .zero).u ≤ 41) (h : Holds 0 8 s K x) :
    WP isa (.block (carE A ++ save Impl.Fe48.X86_64.ST A)) s fun t => Vs (par A) s t ∧
      ∀ l < 4, ln base t.mem l < 2 * p ∧ Fin.ofNat p (ln base t.mem l) = x l := by
  have h4 : Holds 0 8 s [⟨0, 0, 41⟩, ⟨0, 1, 41⟩, ⟨0, 2, 41⟩, ⟨0, 3, 41⟩] x := holds_le h ⟨hK.1, fun i hi => by
    have hi : i < 4 := hi
    obtain ⟨a, b, c⟩ := hK.2 i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact ⟨a, b, c⟩⟩ fun _ _ => rfl
  refine WP.mono (lanes_ok (q := 126) (yb := 8) (P := par A) (zs := [(3264, 32)]) (ys := [(2496, 800)]) (H := 2 ^ 48 + 2 ^ 16) rfl (by decide) (by decide) (by cases A <;> decide) (by decide) (by decide) carOut save_chk cst4 hc hdi
    (by decide) h4) fun t ⟨vt, ht⟩ => ⟨vt, fun l hl => ?_⟩
  obtain ⟨hb, hx⟩ := ht l hl
  refine ⟨ln_lt fun i hi => hb i hi, ?_⟩
  rw [← hx, ← ofI_natCast, ln_val (v := fun i => ((laneW base t.mem 126 l i).toNat : Int)) fun _ _ => rfl]

theorem out_ok {s : State} {base : Addr} (hc : Ctx (par A) s) (hdi : s.gpr .rdi = base) {X Y Z : Fin p} (h : Holds 0 8 s accT fun i => accX X Y Z (i + 4)) :
    WP isa (.block (out1 8 SLOTS A ++ (carE A ++ save Impl.Fe48.X86_64.ST A))) s fun t => Vs (par A) s t ∧
      (∀ l < 4, ln base t.mem l < 2 * p) ∧ Fin.ofNat p (ln base t.mem 0) = 2 * X ∧ Fin.ofNat p (ln base t.mem 1) = 4 * Y ∧
        Fin.ofNat p (ln base t.mem 2) = Z := by
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (show (0 : Nat) < 32 by decide) hc h out1_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_
  have va := ra.vs hc.small
  have ca := hc.vs cst4 va
  refine WP.mono (ln_ok (base := base) ca (by rw [va.gpr]; exact hdi) (by decide) ha) fun t ⟨vt, ht⟩ => ?_
  have key (l : Nat) (hl : l < 4) : Fin.ofNat p (ln base t.mem l) = outX (fun i => accX X Y Z (i + 4)) out1O l := (ht l hl).2
  refine ⟨va.trans vt, fun l hl => (ht l hl).1, ?_, ?_, ?_⟩
  · rw [key 0 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, Bool.cond_true, fin2]; grind -lia
  · rw [key 1 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, fin2]; grind -lia
  · rw [key 2 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, fin1]; grind -lia

end

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

variable {A : Vec}

/-! ## The table of odd multiples: the blocks -/

abbrev stK (A : Vec := .ifma) : List Ent := Fe48.X86_64.stK 8 102 (A.yp 8)
abbrev sumK : List Ent := Fe48.X86_64.sumK 8 102
abbrev xyK : List Ent := Fe48.X86_64.xyK 102

theorem tz_chk : linChk (par A) 8 (stK.drop 8) tzO (tz 8 base A) = some () := by cases A <;> decide +kernel

/-- The double's blocks, with their products in place. -/
def tdblC (A : Vec := .ifma) : Prog isa := seqC (sqC A) (mlC A) (tdblB 8 102 base A)

/-- An addition's. -/
def taddC (A : Vec := .ifma) : Prog isa := seqC (sqC A) (mlC A) (taddB 8 102 base A)

theorem tdbl_ok {s₀ : State} (hc : Ctx (par A) s₀) {x y : Fin p}
    (hH : Holds 0 8 s₀ ([⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩] ++ xyK) fun i => xyX x y (if i < 4 then i else i - 4)) :
    WP isa (tdblC A) s₀ fun s => Vs (par A) s₀ s ∧ Holds 0 8 s (stK A) (stX (CoZ.dbl x y)) :=
  WP.mono (pts.tdbl_ok hc hH) fun _ ⟨v, _, h⟩ => ⟨v, h⟩

theorem tadd_ok {s₀ : State} (hc : Ctx (par A) s₀) {t : CoZ p} (hH : Holds 0 8 s₀ (stK A) (stX t)) :
    WP isa (taddC A) s₀ fun s => Vs (par A) s₀ s ∧ Holds 0 8 s (stK A) (stX t.next) ∧ Holds 0 8 s sumK (sumX t) :=
  WP.mono (pts.tadd_ok hc hH) fun _ ⟨v, _, h⟩ => ⟨v, h⟩

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)

attribute [local irreducible] VG.Spec.P384.p

variable {A : Vec}

/-! ## Between words and the vectors -/

/-- The number `R⁻¹` stands for `R⁻²`. -/
theorem toM_ri {m R ri : Nat} [NeZero m] (hR : UnitMod m R) (h : ri * R % m = 1 % m) : toM m R ri = toM m R 1 * toM m R 1 := by
  have hu := mul_rinv hR
  have h1 : Fin.ofNat m 1 = 1 := rfl
  have e : Fin.ofNat m ri * Fin.ofNat m R = 1 := by rw [← ofNat_mul', ← h1, ofNat_eq_ofNat]; exact h
  unfold toM
  rw [h1]
  grind

def zeroO : List Out := [⟨102, 2, []⟩, ⟨102, 3, []⟩]
theorem zero_chk : linChk (par0 A) 8 [] zeroO (zeroE A) = some () := by cases A <;> decide +kernel

/-- The first entry in the registers, and in its slot. -/
def fstK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩]
def fstO : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩]
theorem fst_chk : linChk (par A) 8 fstK fstO ((List.range 8).map fun i => A.lds 8 SLOTS i SE i) = some () := by cases A <;> decide +kernel

/-- Lane `l` of the entry's slot: `v` and zeros. -/
def Lane (base : Addr) (l : Nat) (v : BitVec 64) (m : Mem) : Prop :=
  word m base (2240 + 8 * l) = v ∧ ∀ i < 8, 1 ≤ i → word m base (2240 + 8 * l + 32 * i) = 0

theorem Lane.hd {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} (hl : l < 4) {v : Nat} (hv : v ≤ 1) (h : Lane base l (BitVec.ofNat 64 v) t.mem) :
    Hd 0 8 t ⟨102, l, 1⟩ (Fin.ofNat p v) := by
  have e0 : pl 0 t (102 + 0) l = (v : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + 0 - 32) + 8 * l = 2240 + 8 * l by omega, h.1]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  have e1 (j : Nat) (hj : j < 8) (h1 : 1 ≤ j) : pl 0 t (102 + j) l = 0 := by
    rw [pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega, h.2 j hj h1]; rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (102 + j) l ∧ pl 0 t (102 + j) l ≤ _
    rcases Nat.eq_zero_or_pos j with rfl | h
    · have := le_un 8; rw [e0]; dsimp only; omega
    · rw [e1 j hj h]; dsimp only; omega
  · have ev : numL (fun j => pl 0 t (102 + j) l) 8 = (v : Int) := by
      show pl 0 t (102 + 0) l + 2 ^ 48 * (pl 0 t (102 + 1) l + 2 ^ 48 * (pl 0 t (102 + 2) l + 2 ^ 48 * (pl 0 t (102 + 3) l +
        2 ^ 48 * (pl 0 t (102 + 4) l + 2 ^ 48 * (pl 0 t (102 + 5) l + 2 ^ 48 * (pl 0 t (102 + 6) l +
        2 ^ 48 * (pl 0 t (102 + 7) l + 2 ^ 48 * 0))))))) = _
      rw [e0, e1 1 (by decide) (by decide), e1 2 (by decide) (by decide), e1 3 (by decide) (by decide), e1 4 (by decide) (by decide),
        e1 5 (by decide) (by decide), e1 6 (by decide) (by decide), e1 7 (by decide) (by decide)]
      omega
    show ofI p (numL (fun j => pl 0 t (102 + j) l) 8) = _
    rw [ev, ofI_natCast]

theorem Lane.unch {base : Addr} {l : Nat} (hl : l < 4) {v : BitVec 64} {m m' : Mem} {W : List (Nat × Nat)} (h : Lane base l v m) (hU : Unch base W m m')
    (hW : ∀ w ∈ W, ∀ i < 8, 2240 + 8 * l + 32 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 2240 + 8 * l + 32 * i) : Lane base l v m' := by
  refine ⟨?_, fun i hi h1 => ?_⟩
  · rw [hU.word (fun w hw => by have := hW w hw 0 (by decide); omega) (by omega)]; exact h.1
  · rw [hU.word (fun w hw => hW w hw i hi) (by omega)]; exact h.2 i hi h1

/-- A lane of zeros, from an element that is zero. -/
theorem lane_zero {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} {x : Fin p} (h : Hd 0 8 t ⟨102, l, 0⟩ x) :
    Lane base l (BitVec.ofNat 64 0) t.mem := by
  have e (j : Nat) (hj : j < 8) : word t.mem base (2240 + 8 * l + 32 * j) = 0 := by
    have := h.bd j hj
    rw [Nat.zero_sub, Nat.zero_mul] at this
    rw [show ((⟨102, l, 0⟩ : Ent).b + j) = 102 + j from rfl, pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega] at this
    exact BitVec.eq_of_toInt_eq (by show _ = (0 : Int); omega)
  exact ⟨e 0 (by decide), fun i hi _ => e i hi⟩

/-- A word of the entry's slot's last lane. -/
theorem st3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) {l : List Instr} {v : Nat}
    (hl : l = [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ∧ v = 1 ∨ l = [.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax] ∧ v = 0) :
    WP isa (.block l) s fun t => (word t.mem base 2264 = BitVec.ofNat 64 v ∧ Unch base [(2264, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc (la SE 3 0)) = t.gpr .rdi + BitVec.ofNat 64 2264 := ea_sc t _
  have w : InRegions s.wr (base + BitVec.ofNat 64 2264) 8 := ⟨_, hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  have hdi := hs.rdi
  have fin (x : BitVec 64) : word (s.mem.writeW (base + BitVec.ofNat 64 2264) x) base 2264 = x ∧
      Unch base [(2264, 8)] s.mem (s.mem.writeW (base + BitVec.ofNat 64 2264) x) :=
    ⟨word_writeW_self .., (writeW_outside s.mem base x (by omega)).unch⟩
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine wpk _ ?_ rfl
    xrun [e, hdi, w]
    exact fin _
  · refine wpk _ ?_ rfl
    xrun [e, hdi, w]
    exact fin _

theorem eW_lane {l : Nat} (h2 : 2 ≤ l) (hl : l < 4) : ∀ w ∈ eW, ∀ i < 8, 2240 + 8 * l + 32 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 2240 + 8 * l + 32 * i := by
  intro w hw i hi
  simp only [eW, w4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;> dsimp only <;> omega

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

attribute [local irreducible] VG.Spec.P384.p

variable {A : Vec}

/-! ## The copies of a sum -/

open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma

/-! ## The sums -/

/-- What code keeps that writes the ranges `W`. -/
structure Fr (base : Addr) (size : Nat) (W : List (Nat × Nat)) (s t : State) : Prop where
  scr : Scr t base size
  keep : KeepRegs (powClob 6) s t
  unch : Unch base W s.mem t.mem

section
variable {base : Addr} {size : Nat} {W : List (Nat × Nat)}

theorem Fr.refl {s : State} (h : Scr s base size) : Fr base size W s s := ⟨h, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

theorem Fr.next {s t u : State} (h : Fr base size W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ powClob 6) ∧ .rdi ∉ rs) {W' : List (Nat × Nat)}
    (hU : Unch base W' t.mem u.mem) (hW : ∀ w ∈ W', ∃ w' ∈ W, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Fr base size W s u :=
  ⟨h.scr.of_keepRegs k hr.2, h.keep.trans (k.mono hr.1), (h.unch.trans hU).cover fun w hw => by
    rcases List.mem_append.1 hw with h' | h'
    · exact ⟨w, h', Nat.le_refl _, Nat.le_refl _⟩
    · exact hW w h'⟩

/-- Code that writes no memory. -/
theorem Fr.regs {s t u : State} (h : Fr base size W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ powClob 6) ∧ .rdi ∉ rs)
    (hm : u.mem = t.mem) : Fr base size W s u :=
  h.next k hr (W' := []) (by rw [hm]; exact Unch.refl _ _ _) (by simp)

theorem mem_xz {L : List (Nat × Nat)} (h : (2240, 1056) ∈ L) : (2240, 1056) ∈ L ++ xz A ∧ ∀ w ∈ xz A, w ∈ L ++ xz A :=
  ⟨List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩

theorem mem_xz' {L M : List (Nat × Nat)} (h : (2240, 1056) ∈ L) : (2240, 1056) ∈ L ++ (M ++ xz A) ∧ ∀ w ∈ xz A, w ∈ L ++ (M ++ xz A) :=
  ⟨List.mem_append_left _ h, fun _ h => List.mem_append_right _ (List.mem_append_right _ h)⟩

theorem cov_l {W L M : List (Nat × Nat)} (h : ∀ w ∈ W, ∃ w' ∈ L, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : ∀ w ∈ W, ∃ w' ∈ L ++ M, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 :=
  fun w hw => let ⟨w', a, b⟩ := h w hw; ⟨w', List.mem_append_left _ a, b⟩

theorem cov_xz {W L M : List (Nat × Nat)} (h : ∀ w ∈ W, ∃ w' ∈ L, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : ∀ w ∈ W ++ M, ∃ w' ∈ L ++ M, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact cov_l h w hw
  · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩

theorem Fr.vs {s t u : State} (h : Fr base size W s t) (v : Vs (par A) t u) (hW : (2240, 1056) ∈ W ∧ ∀ w ∈ xz A, w ∈ W) : Fr base size W s u :=
  h.next (rs := []) ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩ (by decide) (W' := (2496, 800) :: xz A) (by have := v.mem; rw [h.scr.rdi] at this; exact this)
    fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨_, hW.1, by decide⟩
      · exact ⟨w, hW.2 w hw, Nat.le_refl _, Nat.le_refl _⟩

theorem k_xz {L : List (Nat × Nat)} (h : ∀ w ∈ L, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : ∀ w ∈ L ++ xz A, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296 :=
  List.forall_mem_append.2 ⟨h, fun w hw => by have := xz_at w hw; omega⟩

/-- `rdx` at sum `i`. -/
theorem tptr_ok (s : State) {i o : Nat} (hi : i < 16) (ho : o < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block (tptr o)) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (o + 256 * i) ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  unfold tptr
  have e := VG.Proof.Mont.X86_64.se_imm ho
  have e2 : (BitVec.ofNat 64 i) <<< 8 = BitVec.ofNat 64 (256 * i) := by
    have : ∀ i < 16, (BitVec.ofNat 64 i) <<< 8 = BitVec.ofNat 64 (256 * i) := by decide
    exact this i hi
  xrun [e, hb]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (256 * i)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm o]

theorem sl_ea {s t : State} (hs : Scr s base size) (i : Nat) (ht : t.gpr = s.gpr) :
    t.ea (sl 8 SLOTS Impl.Fe48.X86_64.ST i) = base + BitVec.ofNat 64 (3008 + 32 * i) := by
  have e : sl 8 SLOTS Impl.Fe48.X86_64.ST i = sc (3008 + 32 * i) := by
    have : SLOTS + (256 * Impl.Fe48.X86_64.ST + 32 * i) = 3008 + 32 * i := by unfold SLOTS Impl.Fe48.X86_64.ST; omega
    rw [← this]; rfl
  rw [e, ea_sc, congrFun ht, hs.rdi]

/-- Slot `ST` into sum `i`. -/
theorem tput_ok {s : State} (hs : Scr s base size) {o : Nat} (hz : 3264 ≤ size) (ho : o + 256 ≤ size) (ho' : o + 256 ≤ 3008 ∨ 3264 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block (tput A)) s fun t => Cp s t A.cp ∧ Unch base [(o, 256)] s.mem t.mem ∧
      ∀ i < 8, ∀ k < 4, word t.mem base (o + 32 * i + 8 * k) = word s.mem base (3008 + 32 * i + 8 * k) :=
  vc_ok (A := A) hs (by omega) ho (by omega) (fun i => (sl 8 SLOTS Impl.Fe48.X86_64.ST i, at_ .rdx (32 * i))) (fun i hi t ht => ⟨sl_ea hs i ht, by
    show t.gpr .rdx + BitVec.ofInt 64 ((32 * i : Nat) : Int) = _
    rw [congrFun ht, hd, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]⟩) 8 (Nat.le_refl _)

/-- Sum `i` into slot `ST`. -/
theorem tget_ok {s : State} (hs : Scr s base size) {o : Nat} (hz : 3264 ≤ size) (ho : o + 256 ≤ size) (ho' : o + 256 ≤ 3008 ∨ 3264 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block (tget A)) s fun t => Cp s t A.cp ∧ Unch base [(3008, 256)] s.mem t.mem ∧
      ∀ i < 8, ∀ k < 4, word t.mem base (3008 + 32 * i + 8 * k) = word s.mem base (o + 32 * i + 8 * k) :=
  vc_ok (A := A) hs ho (by omega) (by omega) (fun i => (at_ .rdx (32 * i), sl 8 SLOTS Impl.Fe48.X86_64.ST i)) (fun i hi t ht => ⟨by
    show t.gpr .rdx + BitVec.ofInt 64 ((32 * i : Nat) : Int) = _
    rw [congrFun ht, hd, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add], sl_ea hs i ht⟩) 8 (Nat.le_refl _)

/-- The sums `j < i`, as the slot was. -/
def Sums (K : JacWinCfg) (base : Addr) (m : Mem) (t : Nat → CoZ p) (i : Nat) : Prop :=
  ∀ j < i, ∀ c < 4, MEnt 8 base m (K.tbl + 256 * j + 8 * c) 13 (sumX (t j) c)

theorem Sums.unch {K : JacWinCfg} {m m' : Mem} {t : Nat → CoZ p} {i : Nat} (h : Sums K base m t i) (hU : Unch base W m m')
    (hW : ∀ w ∈ W, K.tbl + 256 * i ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl) (hn : K.tbl + 256 * i ≤ 2 ^ 64) : Sums K base m' t i := fun j hj c hc =>
  (h j hj c hc).congr fun k hk => hU.word (fun w hw => by have := hW w hw; omega) (by omega)

/-- Where the table is. -/
structure TPl (K : JacWinCfg) (size : Nat) (A : Vec := .ifma) : Prop where
  sz : 3536 ≤ size
  le : K.tbl + 3840 ≤ size
  imm : K.tbl + 240 < 2 ^ 31
  v : K.tbl + 3840 ≤ 2240 ∨ 3536 ≤ K.tbl
  wz : wz A ≤ size
  xt : ∀ w ∈ xz A, K.tbl + 3840 ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl

end

open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma

/-- Elements in the registers of the products and in slots, after a copy. -/
theorem holds_cp {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {c : Nat} (hc : c ≤ 32)
    (hv : ∀ r < c, ∀ k, (envOf t).v r k = (envOf s).v r k) (hU : Unch base W s.mem t.mem)
    {K : List Ent} (hK : ∀ a ∈ K, (a.b + 8 ≤ c ∨ 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧ ∀ w ∈ W, 32 * (a.b - 32) + 256 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b - 32)) ∧ a.k < 4) {x : Nat → Fin p} (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h3⟩ := hK _ ha
  rcases h1 with h1 | h1
  · have e (j : Nat) (hj : j < 8) : pl 0 t ((K.getD i .zero).b + j) (K.getD i .zero).k = pl 0 s ((K.getD i .zero).b + j) (K.getD i .zero).k := by
      rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega), hv _ (by omega)]
    have h' := h i hi
    exact ⟨fun j hj => by rw [e j hj]; exact h'.bd j hj, by
      rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))⟩
  · exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := h1.2.2 w hw; omega) (h i hi)

theorem stK_at {K : JacWinCfg} {size : Nat} (hT : TPl K size A) (i : Nat) {n : Nat} (hi : i < n) (hn : n ≤ 15) : ∀ a ∈ stK A, (a.b + 8 ≤ A.cp ∨ 32 ≤ a.b ∧ a.b + 8 ≤ 2 ^ 20 ∧
    ∀ w ∈ [(K.tbl + 256 * i, 256)], 32 * (a.b - 32) + 256 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b - 32)) ∧ a.k < 4 := by
  have hv := hT.v
  have key : ∀ a ∈ stK A, (a.b + 8 ≤ A.cp ∨ 110 ≤ a.b ∧ a.b ≤ 118 ∨ a.b = 63 ∧ (832, 704) ∈ xz A) ∧ a.k < 4 := by cases A <;> decide
  intro a ha
  obtain ⟨h, hk⟩ := key a ha
  refine ⟨?_, hk⟩
  rcases h with h | h | ⟨h, hx⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, by omega, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    dsimp only; omega
  · have := hT.xt _ hx
    refine Or.inr ⟨by omega, by omega, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    dsimp only at this ⊢; omega

/-- What the forward pass writes. -/
def fW (K : JacWinCfg) (A : Vec := .ifma) : List (Nat × Nat) := [(2240, 1056), (K.tbl, 3840)] ++ xz A

/-- After `i` sums. -/
structure FInv (K : JacWinCfg) (base : Addr) (size : Nat) (x y : Fin p) (s₀ : State) (i : Nat) (t : State) (A : Vec := .ifma) : Prop where
  fr : Fr base size (fW K A) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 3296
  st : Holds 0 8 t (stK A) (stX (cz x y i))
  sums : Sums K base t.mem (cz x y) i

theorem tfwd_ok {K : JacWinCfg} {base : Addr} {size : Nat} (hT : TPl K size A) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) {s : State} (hs : Scr s base size)
    (hk : KOk base s.mem A) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {x y : Fin p} (hH : Holds 0 8 s fstK (xyX x y)) :
    WP isa (tfwd K n A).inline s fun t => FInv K base size x y s n t A := by
  have hz := hT.sz; have hle := hT.le; have hv := hT.v; have hw := hs.nowrap
  have hk' {t : State} (h : Fr base size (fW K A) s t) : KOk base t.mem A := hk.unch h.unch (k_xz (by simp; omega))
  have hc {t : State} (h : Fr base size (fW K A) s t) (h10 : t.gpr .r10 = base + BitVec.ofNat 64 3296) : Ctx (par A) t := ctx_ok h.scr hT.wz h10 (hk' h)
  have e0 : (tfwd K n A).inline = .seq (.block ((List.range 8).map fun i => A.lds 8 SLOTS i SE i)) (.seq (tdblC A) (.seq (.block [.alu32 .xor .rbx (.reg .rbx)])
    (.loop (.seq (taddC A) (.block (tptr K.tbl ++ (tput A ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))])))) .ne))) := by cases A <;> rfl
  rw [e0]
  refine WP.seq (WP.mono (lin_ok (show (0 : Nat) < 32 by decide) (hc (Fr.refl hs) h10) hH fst_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_)
  have va := ra.vs (hc (Fr.refl hs) h10).small
  have Fa := (Fr.refl (W := fW K A) hs).vs va (mem_xz (by simp))
  refine WP.seq (WP.mono (tdbl_ok (x := x) (y := y) (hc Fa (by rw [va.gpr]; exact h10)) (holds_le ha (by decide) ?_)) fun b ⟨vb, hb⟩ => ?_)
  · intro i hi
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  have Fb := Fa.vs vb (mem_xz (by simp))
  refine WP.seq (WP.mono (vk rfl (xrbx_ok b)) fun c ⟨⟨⟨c0, cm⟩, kc⟩, cv⟩ => ?_)
  have Fc := Fb.regs kc (by decide) cm
  refine countLoop_ok (Inv := fun j t => FInv K base size x y s (n - j) t A) (n := n) (fun j t h1 hj I => ?_) (fun t h => h) h1
    ⟨Fc, by rw [Nat.sub_self]; exact c0, by rw [kc.gpr _ (by decide), vb.gpr, va.gpr]; exact h10,
      by rw [Nat.sub_self]; exact holds_vk cv cm (kc.gpr _ (by decide)) hb, fun j hj => absurd hj (by omega)⟩
  rw [show n - (j - 1) = n - j + 1 by omega]
  generalize hi : n - j = i at I
  have hin : i < n := by omega
  have ez : (decide (j - 1 = 0)) = decide (n - (i + 1) = 0) := decide_eq_decide.2 (by omega)
  rw [ez]
  clear ez hi hj h1
  refine WP.seq (WP.mono (tadd_ok (hc I.fr I.ptr) I.st) fun d ⟨vd, hst, hsum⟩ => ?_)
  have Fd := I.fr.vs vd (mem_xz (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl (tptr_ok d (i := i) (o := K.tbl) (by omega) (by have := hT.imm; omega) (by rw [vd.gpr]; exact I.rbx))) fun e ⟨⟨⟨e1, em⟩, ke⟩, ev⟩ => ?_
  have Fe := Fd.regs ke (by decide) em
  rw [Fd.scr.rdi] at e1
  rw [WP.block_append_iff]
  refine WP.mono (tput_ok Fe.scr (o := K.tbl + 256 * i) (by omega) (by omega) (by omega) e1) fun f ⟨cf, Uf, ef⟩ => ?_
  have Ff := Fe.next cf.keep (by simp) Uf (by simp [fW]; omega)
  refine WP.mono (vk rfl (cnt_ok f hin hn (by rw [cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.rbx))) fun t ⟨⟨⟨⟨t1, tz⟩, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Ff.regs kt (by decide) tm
  have hv' : ∀ r < A.cp, ∀ k, (envOf t).v r k = (envOf d).v r k := fun r hr k => by rw [tv, cf.v r hr, ev]
  have Udt : Unch base [(K.tbl + 256 * i, 256)] d.mem t.mem := by rw [tm, ← em]; exact Uf
  have Uid := vd.mem
  rw [I.fr.scr.rdi] at Uid
  refine ⟨⟨Ft, t1, by rw [kt.gpr _ (by decide), cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.ptr,
    holds_cp Fd.scr.rdi Ft.scr.rdi (by cases A <;> decide) hv' Udt (stK_at hT i hin hn) hst, fun j hj c hc => ?_⟩, tz⟩
  by_cases hji : j = i
  · subst hji
    have h := (ment_hd Fd.scr.rdi (b := 126) (k := c) (u := 13) (by decide)).1 (show Hd 0 8 d ⟨126, c, 13⟩ (sumX (cz x y j) c) by
      have := hsum c hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact this)
    refine h.congr fun k hk => ?_
    rw [tm]
    have := ef k hk c hc
    rw [em] at this
    rw [show K.tbl + 256 * j + 8 * c + 32 * k = K.tbl + 256 * j + 32 * k + 8 * c by omega, this]
    exact congrArg _ (by omega)
  · refine (I.sums j (by omega) c hc).congr fun k hk => ?_
    rw [Udt.word (by simp; omega) (by omega)]
    exact Unch.word Uid (List.forall_mem_cons.2 ⟨by dsimp only; omega, fun w hw => by have := hT.xt w hw; omega⟩) (by omega)

/-! ## Affine coordinates -/

/-- A sum's blocks, with their products in place. -/
def taffC (A : Vec := .ifma) : Prog isa := seqC (sqC A) (mlC A) (taffB 8 102 VG.Proof.Fe48.X86_64.P384.base A)

theorem aff_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : wz A ≤ size) (hk : KOk base s.mem A)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {w : Fin p} {q : Nat → Fin p} (hw : Hd 0 8 s ⟨102, 0, 1⟩ w) (hS : Holds 0 8 s sumK q) :
    WP isa (taffC A) s fun t => KeepRegs [] s t ∧ Unch base ((2240, 1056) :: xz A) s.mem t.mem ∧ Hd 0 8 t ⟨102, 0, 1⟩ (w * q 2) ∧
      ∃ r, Holds 0 8 t one4 r ∧ r 0 = q 0 * (w * w) ∧ r 1 = w * q 1 * (w * w) :=
  WP.mono (pts.aff_ok (ctx0_ok hs hz h10 hk) hw hS) fun t ⟨v, _, h⟩ => ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by
    have := v.mem
    rw [hs.rdi] at this; exact this, h⟩

/-! ## Out of the vectors -/

section
variable {base : Addr} {size : Nat}

/-- Words to where `rdx` is. -/
theorem cw_ok {s : State} (hs : Scr s base size) {a b N : Nat} (ha : a + 8 * N ≤ size) (hb : b + 8 * N ≤ size) (hab : a + 8 * N ≤ b ∨ b + 8 * N ≤ a)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 b) :
    ∀ n ≤ N, WP isa (.block ((List.range n).flatMap fun i => [.mov .rax (.mem (sc (a + 8 * i))), .store (at_ .rdx (8 * i)) .rax])) s fun t =>
      KeepRegs [.rax] s t ∧ Unch base [(b, 8 * N)] s.mem t.mem ∧ ∀ i < n, word t.mem base (b + 8 * i) = word s.mem base (a + 8 * i)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    have hw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cw_ok hs ha hb hab hd n (by omega)) fun t ⟨kt, Ut, et⟩ => ?_
    have ht := hs.of_keepRegs kt (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e (u : State) : u.ea (sc (a + 8 * n)) = u.gpr .rdi + BitVec.ofNat 64 (a + 8 * n) := ea_sc u _
    have e' (u : State) : u.ea (at_ .rdx (8 * n)) = u.gpr .rdx + BitVec.ofNat 64 (8 * n) := by
      show u.gpr .rdx + BitVec.ofInt 64 ((8 * n : Nat) : Int) = _
      rw [BitVec.ofInt_natCast]
    have r1 : InRegions (t.rd ++ t.wr) (base + BitVec.ofNat 64 (a + 8 * n)) 8 := ⟨_, List.mem_append_right _ ht.wr, Offset.contains_base base (by omega) (by omega)⟩
    have r2 : InRegions t.wr (base + BitVec.ofNat 64 (b + 8 * n)) 8 := ⟨_, ht.wr, Offset.contains_base base (by omega) (by omega)⟩
    have hdi := ht.rdi
    have hdx : t.gpr .rdx + BitVec.ofNat 64 (8 * n) = base + BitVec.ofNat 64 (b + 8 * n) := by
      rw [kt.gpr _ (by decide), hd, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hw : WP isa (.block [.mov .rax (.mem (sc (a + 8 * n))), .store (at_ .rdx (8 * n)) .rax]) t fun u =>
        u.mem = t.mem.writeW (base + BitVec.ofNat 64 (b + 8 * n)) (word t.mem base (a + 8 * n)) ∧ KeepRegs [.rax] t u := by
      refine wpk _ ?_ rfl
      xrun [e, e', hdi, r1, r2, hdx]
    refine WP.mono hw fun u ⟨um, ku⟩ => ?_
    have Uu : Unch base [(b + 8 * n, 8)] t.mem u.mem := by rw [um]; exact (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨kt.trans ku, (Ut.trans Uu).cover (by simp; omega), fun i hi => ?_⟩
    by_cases h : i = n
    · subst h
      rw [um]
      refine (word_writeW_self ..).trans (Ut.word (by simp; omega) (by omega))
    · rw [Uu.word (by simp; omega) (by omega), et i (by omega)]

end

/-! ## The entries -/

section
variable {base : Addr} {size : Nat}

/-- `rdx` at entry `i + 2`. -/
theorem tentp_ok (s : State) {i o : Nat} (hi : i < 16) (ho : o < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
      .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 o))]) s fun t =>
      (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (o + 240 * i) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx] s t := by
  refine wpk _ ?_ rfl
  have e := VG.Proof.Mont.X86_64.se_imm ho
  have e2 : (BitVec.ofNat 64 i) <<< 8 - (BitVec.ofNat 64 i) <<< 4 = BitVec.ofNat 64 (240 * i) := by
    have : ∀ i < 16, (BitVec.ofNat 64 i) <<< 8 - (BitVec.ofNat 64 i) <<< 4 = BitVec.ofNat 64 (240 * i) := by decide
    exact this i hi
  xrun [e, hb]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (240 * i)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm o]

end

/-- Entry `m`, in affine coordinates and not in Montgomery's form, is `[2 m - 1]P`. -/
def EntA (K : JacWinCfg) (base : Addr) (P : Point Cv) (mem : Mem) (m : Nat) : Prop :=
  wordsVal mem base (K.tbl + 240 * (m - 1)) 6 < p ∧ wordsVal mem base (K.tbl + 240 * (m - 1) + 48) 6 < p ∧
    InvJ Cv (Fin.ofNat p (wordsVal mem base (K.tbl + 240 * (m - 1)) 6)) (Fin.ofNat p (wordsVal mem base (K.tbl + 240 * (m - 1) + 48) 6)) 1 (mul (2 * m - 1) P)

theorem EntA.congr {K : JacWinCfg} {base : Addr} {P : Point Cv} {m m' : Mem} {i : Nat} (h : EntA K base P m i)
    (e0 : wordsVal m' base (K.tbl + 240 * (i - 1)) 6 = wordsVal m base (K.tbl + 240 * (i - 1)) 6)
    (e1 : wordsVal m' base (K.tbl + 240 * (i - 1) + 48) 6 = wordsVal m base (K.tbl + 240 * (i - 1) + 48) 6) : EntA K base P m' i := by
  unfold EntA; rw [e0, e1]; exact h

/-- What the backward pass writes. -/
def bW (K : JacWinCfg) (A : Vec := .ifma) : List (Nat × Nat) := [(2240, 1056), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48)] ++ xz A

/-- Where its slots are. -/
structure BPl (K : JacWinCfg) (size : Nat) (A : Vec := .ifma) : Prop extends TPl K size A where
  n6 : K.M.n = 6
  dy : K.D.y = K.D.x + 48
  dle : K.D.x + 96 ≤ size
  dv : K.D.x + 96 ≤ 2240 ∨ 3536 ≤ K.D.x
  dt : K.D.x + 96 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.D.x
  dmo : K.M.mo + 48 ≤ K.D.x ∨ K.D.x + 96 ≤ K.M.mo
  tv : K.M.tmp + 48 ≤ 2240 ∨ 3536 ≤ K.M.tmp
  tt : K.M.tmp + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.tmp
  td : K.M.tmp + 48 ≤ K.D.x ∨ K.D.x + 96 ≤ K.M.tmp
  mv : K.M.mo + 48 ≤ 2240 ∨ 3536 ≤ K.M.mo
  mt : K.M.mo + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.mo
  xmo : ∀ w ∈ xz A, K.M.mo + 48 ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo

/-- Before the sums `j - 1`, …: the inverse of the `Z` of the last of them, and the entries of the others. -/
structure BInv (K : JacWinCfg) (base : Addr) (size : Nat) (P : Point Cv) (x y : Fin p) (n : Nat) (s₀ : State) (j : Nat) (t : State) (A : Vec := .ifma) : Prop where
  fr : Fr base size (bW K A) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  w : ∃ w : Fin p, Hd 0 8 t ⟨102, 0, 1⟩ w ∧ w * (cz x y j).Z = 1
  sums : Sums K base t.mem (cz x y) j
  ent : ∀ m, j + 2 ≤ m → m ≤ n + 1 → EntA K base P t.mem m

theorem tback_ok {K : JacWinCfg} {base : Addr} {size : Nat} (hT : BPl K size A) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) {s : State} (hs : Scr s base size)
    (hk : KOk base s.mem A) (hM : ModOkW K.M size Cv.p s.mem base) (hC : Law Cv) {P : Point Cv} {x y : Fin p} (hz : ∀ k ≤ 15, CzOk P k (cz x y k))
    (hwz : ∃ w : Fin p, Hd 0 8 s ⟨102, 0, 1⟩ w ∧ w * (cz x y n).Z = 1) (hS : Sums K base s.mem (cz x y) n) :
    WP isa (tback K n A).inline s fun t => Fr base size (bW K A) s t ∧ ∀ m, 2 ≤ m → m ≤ n + 1 → EntA K base P t.mem m := by
  have hsz := hT.sz; have hle := hT.le; have hv := hT.v; have hw := hs.nowrap
  have hk' {t : State} (h : Fr base size (bW K A) s t) : KOk base t.mem A := hk.unch h.unch (k_xz (by have := hT.dv; have := hT.tv; simp; omega))
  have e0 : (tback K n A).inline = .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) (.loop (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ ptr ++ tptr K.tbl ++ tget A)) (.seq (taffC A)
    (.block (carE A ++ save Impl.Fe48.X86_64.ST A ++ [.vop .vzeroupper] ++ pack K.M 0 K.D.x ++ pack K.M 1 K.D.y ++ tent K ++ [.alu .test .rbx (.reg .rbx)])))) .ne) := by cases A <;> rfl
  have hn6 := hT.n6; have hdy := hT.dy; have hdle := hT.dle; have hdv := hT.dv; have hdt := hT.dt; have hdmo := hT.dmo
  have htv := hT.tv; have htt := hT.tt; have htd := hT.td; have hmv := hT.mv; have hmt := hT.mt
  have hM' {t : State} (h : Fr base size (bW K A) s t) : ModOkW K.M size Cv.p t.mem base :=
    hM.unch h.unch (by rw [hn6]; have := hM.sep; rw [hn6] at this; exact List.forall_mem_append.2 ⟨by simp; omega, hT.xmo⟩) hw
  rw [e0]
  refine WP.seq (WP.mono (mov32Rbx_ok s (j := n) (by omega)) fun a ⟨a1, ka⟩ => ?_)
  have Fa := (Fr.refl (W := bW K A) hs).regs (Keeps.regs ka) (by decide) ka.2.1
  have wa : ∃ w : Fin p, Hd 0 8 a ⟨102, 0, 1⟩ w ∧ w * (cz x y n).Z = 1 := by
    obtain ⟨w, hw, e⟩ := hwz
    exact ⟨w, (ment_hd Fa.scr.rdi (by decide)).2 (by rw [ka.2.1]; exact (ment_hd hs.rdi (by decide)).1 hw), e⟩
  refine countLoop_ok (Inv := fun j t => BInv K base size P x y n s j t A) (n := n) (fun j t h1 hj I => ?_) (fun t I => ⟨I.fr, fun m h2 hm => I.ent m h2 hm⟩) h1
    ⟨Fa, a1, wa, fun j hj c hc => by rw [ka.2.1]; exact hS j hj c hc, fun m h2 hm => absurd hm (by omega)⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨w, hw, ew⟩ := I.w
  simp only [List.append_assoc]
  -- the sum into its slot
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (drbx_ok t (j := i + 1) (by omega) I.rbx) fun b ⟨⟨b1, bm⟩, kb⟩ => ?_
  rw [Nat.add_sub_cancel] at b1
  have Fb := I.fr.regs kb (by decide) bm
  refine ptr_ok b _ _ fun c c10 cm kc _ => ?_
  have Fc := Fb.regs kc (by decide) cm
  rw [Fb.scr.rdi] at c10
  rw [WP.block_append_iff]
  refine WP.mono (tptr_ok c (i := i) (o := K.tbl) (by omega) (by have := hT.imm; omega) (by rw [kc.gpr _ (by decide)]; exact b1)) fun d ⟨⟨d1, dm⟩, kd⟩ => ?_
  have Fd := Fc.regs kd (by decide) dm
  rw [Fc.scr.rdi] at d1
  have tm : d.mem = t.mem := by rw [dm, cm, bm]
  refine WP.mono (tget_ok Fd.scr (o := K.tbl + 256 * i) (by omega) (by omega) (by omega) d1) fun e ⟨ce, Ue, ee⟩ => ?_
  have Fe := Fd.next ce.keep (by simp) Ue (by simp [bW])
  rw [tm] at Ue ee
  have hSe : Holds 0 8 e sumK (sumX (cz x y i)) := fun c hc => by
    have hc : c < 4 := hc
    have h := (ment_hd Fe.scr.rdi (b := 126) (k := c) (u := 13) (by decide)).2 ((I.sums i (Nat.lt_succ_self i) c hc).congr fun k hk => by
      have := ee k hk c hc
      rw [show K.tbl + 256 * i + 8 * c + 32 * k = K.tbl + 256 * i + 32 * k + 8 * c by omega, ← this]
      exact congrArg _ (by omega))
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact h
  have hwe : Hd 0 8 e ⟨102, 0, 1⟩ w := hd_unch I.fr.scr.rdi Fe.scr.rdi Ue (by decide) (by simp; omega) hw
  -- its coordinates
  apply WP.seq
  refine WP.mono (aff_ok Fe.scr hT.wz (hk' Fe) (by rw [ce.keep.gpr _ (by simp), kd.gpr _ (by decide)]; exact c10) hwe hSe) fun f ⟨kf, Uf, wf, r, hr, r0, r1⟩ => ?_
  have Ff := Fe.next kf (by simp) Uf (cov_xz (W := [(2240, 1056)]) (by simp))
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kf.gpr _ (by simp), ce.keep.gpr _ (by simp), kd.gpr _ (by decide)]; exact c10
  rw [← List.append_assoc (carE A), WP.block_append_iff]
  refine WP.mono (ln_ok (ctx_ok Ff.scr hT.wz f10 (hk' Ff)) Ff.scr.rdi (by decide) hr) fun g ⟨vg, hg⟩ => ?_
  have Fg := Ff.vs vg (mem_xz (by simp))
  have Ug := vg.mem
  rw [Ff.scr.rdi] at Ug
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok g) fun h ⟨hm, kh⟩ => ?_
  have Fh := Fg.regs kh (by simp) hm
  rw [← hm] at hg
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok (M := K.M) (m := p) Fh.scr hsz hn6 (hM' Fh) htv (l := 0) (o := K.D.x) (by decide) (by omega) (by omega) (by omega) (hg 0 (by decide)).1)
    fun k ⟨k1, kk, Uk⟩ => ?_
  have Fk := Fh.next kk (by decide) Uk (by simp [bW])
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok (M := K.M) (m := p) Fk.scr hsz hn6 (hM' Fk) htv (l := 1) (o := K.D.y) (by decide) (by omega) (by omega) (by omega)
    (by rw [ln_eq Uk (by simp; omega) (by decide)]; exact (hg 1 (by decide)).1)) fun l ⟨l1, kl, Ul⟩ => ?_
  rw [ln_eq Uk (by simp; omega) (by decide)] at l1
  have Fl := Fk.next kl (by decide) Ul (by simp [bW]; omega)
  have l0 : wordsVal l.mem base K.D.x 6 = ln base h.mem 0 % p := by
    rw [← k1]; exact Ul.wordsVal (by simp; omega) (by omega)
  have lb : l.gpr .rbx = BitVec.ofNat 64 i := by
    rw [kl.gpr _ (by decide), kk.gpr _ (by decide), kh.gpr _ (by simp), vg.gpr, kf.gpr _ (by simp), ce.keep.gpr _ (by simp), kd.gpr _ (by decide), kc.gpr _ (by decide)]
    exact b1
  -- the entry
  have et : tent K = [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
      .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (K.tbl + 240)))] ++
      (List.range 12).flatMap fun i => [.mov .rax (.mem (sc (K.D.x + 8 * i))), .store (at_ .rdx (8 * i)) .rax] := by
    have : K.ent 2 0 = K.tbl + 240 := by rw [ent_eq]; unfold jg; rw [hn6]
    rw [tent, this]
  rw [et, List.append_assoc, WP.block_append_iff]
  have himm := hT.imm
  refine WP.mono (tentp_ok l (i := i) (o := K.tbl + 240) (by omega) (by omega) lb) fun q ⟨⟨q1, qm⟩, kq⟩ => ?_
  have Fq := Fl.regs kq (by decide) qm
  rw [Fl.scr.rdi] at q1
  rw [WP.block_append_iff]
  refine WP.mono (cw_ok Fq.scr (a := K.D.x) (N := 12) (by omega) (by omega) (by omega) q1 12 (Nat.le_refl _)) fun u ⟨ku, Uu, eu⟩ => ?_
  have Fu := Fq.next ku (by decide) Uu (by simp [bW]; omega)
  refine WP.mono (testRbx_ok u (j := i) (by omega) (by rw [ku.gpr _ (by decide), kq.gpr _ (by decide)]; exact lb)) fun v ⟨vz, kv⟩ => ?_
  have Fv := Fu.regs (Keeps.regs kv) (by simp) kv.2.1
  have Ufv : Unch base ([(2496, 800), (K.D.x, 96), (K.M.tmp, 48), (K.tbl + 240 + 240 * i, 96)] ++ xz A) f.mem v.mem := by
    rw [hm] at Uk
    rw [qm] at Uu
    rw [kv.2.1]
    refine ((Ug.trans Uk).trans (Ul.trans Uu)).cover ?_
    have e1 : (par A).zs = [(2496, 800)] ++ xz A := rfl
    rw [e1]
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨cov_xz (by simp), cov_l (by simp)⟩, cov_l (by simp; omega)⟩
  have Utv : Unch base ([(2240, 1056), (K.D.x, 96), (K.M.tmp, 48), (K.tbl + 240 + 240 * i, 96)] ++ xz A) t.mem v.mem :=
    ((Ue.trans Uf).trans Ufv).cover (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨cov_l (by simp), cov_xz (W := [(2240, 1056)]) (by simp)⟩, cov_xz (by simp)⟩)
  have hx' (o : Nat) {L : List (Nat × Nat)} (h : ∀ w ∈ L, o + 8 * 6 ≤ w.1 ∨ w.1 + w.2 ≤ o) (h1 : K.tbl ≤ o) (h2 : o + 48 ≤ K.tbl + 3840) :
      ∀ w ∈ L ++ xz A, o + 8 * 6 ≤ w.1 ∨ w.1 + w.2 ≤ o := List.forall_mem_append.2 ⟨h, fun w hw => by have := hT.xt w hw; omega⟩
  refine ⟨⟨Fv, ?_, ⟨w * (cz x y i).u, hd_unch Ff.scr.rdi Fv.scr.rdi Ufv (by decide) (List.forall_mem_append.2 ⟨fun w hw j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;> omega,
      fun w hw j hj => by have := xz_at w hw; dsimp only; omega⟩) wf, ?_⟩,
    Sums.unch (fun j hj => I.sums j (by omega)) Utv (List.forall_mem_append.2 ⟨by simp; omega, fun w hw => by have := hT.xt w hw; omega⟩) (by omega), fun m h2 hm => ?_⟩, vz⟩
  · rw [kv.1 _ (by simp), ku.gpr _ (by decide), kq.gpr _ (by decide)]; exact lb
  · have e : (cz x y (i + 1)).Z = (cz x y i).Z * (cz x y i).u := rfl
    rw [e] at ew
    rw [← ew]; grind -lia
  · by_cases hmi : m = i + 2
    · subst hmi
      have hp0 : 0 < p := by unfold VG.Spec.P384.p; decide
      have ev (d : Nat) (hd : d + 48 ≤ 96) (h8 : d % 8 = 0) : wordsVal v.mem base (K.tbl + 240 * (i + 2 - 1) + d) 6 = wordsVal l.mem base (K.D.x + d) 6 := by
        refine wordsVal_congr₂ _ _ _ fun k hk => ?_
        have := eu (d / 8 + k) (by omega)
        rw [kv.2.1, ← qm, show K.tbl + 240 * (i + 2 - 1) + d + 8 * k = K.tbl + 240 + 240 * i + 8 * (d / 8 + k) by omega, this]
        exact congrArg _ (by omega)
      have v0 := (ev 0 (by decide) (by decide)).trans l0
      have v1 := (ev 48 (by decide) (by decide)).trans ((congrArg (fun o => wordsVal l.mem base o 6) hdy.symm).trans l1)
      rw [Nat.add_zero] at v0
      refine ⟨by rw [v0]; exact Nat.mod_lt _ hp0, by rw [v1]; exact Nat.mod_lt _ hp0, ?_⟩
      rw [v0, v1, ofNat_mod, ofNat_mod, (hg 0 (by decide)).2, (hg 1 (by decide)).2, r0, r1]
      have J := (hz (i + 1) (by omega)).odd
      rw [show 2 * (i + 2) - 1 = 2 * (i + 1) + 1 by omega]
      exact aff_pt hC J ew
    · exact (I.ent m (by omega) hm).congr (Utv.wordsVal (hx' _ (by simp; omega) (by omega) (by omega)) (by omega)) (Utv.wordsVal (hx' _ (by simp; omega) (by omega) (by omega)) (by omega))

/-! ## The table -/

/-- The point `(x, y)` at `a` into the entry's slot, as `(x, y, 0, 1)`. -/
theorem ent1_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) (hwz : wz A ≤ size) (hk : KOk base s.mem A) {a : Nat} (ha : a + 96 ≤ size)
    (ha' : a + 96 ≤ 2240 ∨ 3536 ≤ a) (hx : ∀ w ∈ xz A, a + 96 ≤ w.1 ∨ w.1 + w.2 ≤ a) :
    WP isa (.block (ptr ++ (zeroE A ++ (entry a ++ ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr))))) s fun t => Fr base size ((2240, 1056) :: xz A) s t ∧
      t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧ Lane base 3 (BitVec.ofNat 64 1) t.mem ∧
      Holds 0 8 t fstK (xyX (Fin.ofNat p (wordsVal s.mem base a 6)) (Fin.ofNat p (wordsVal s.mem base (a + 48) 6))) := by
  have hn := hs.nowrap
  refine ptr_ok s _ _ fun b b10 bm kb _ => ?_
  have Fb : Fr base size ((2240, 1056) :: xz A) s b := (Fr.refl hs).regs kb (by decide) bm
  rw [hs.rdi] at b10
  have kkb : KOk base b.mem A := by rw [bm]; exact hk
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (m := p) (x := fun _ => 0) (by cases A <;> decide) (ctx0_ok Fb.scr hwz b10 kkb) (holds_nil _ _) zero_chk) fun c ⟨⟨_, rc⟩, hc⟩ => ?_
  have vc := rc.vs (ctx0_ok Fb.scr hwz b10 kkb).small
  have Uc : Unch base ((2240, 1056) :: xz A) b.mem c.mem := by have := vc.mem; rw [Fb.scr.rdi] at this; exact this
  have Fc := Fb.next (rs := []) ⟨fun r _ => by rw [vc.gpr], vc.rd, vc.wr⟩ (by decide) Uc (fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩)
  have c2 : Lane base 2 _ c.mem := lane_zero Fc.scr.rdi (hc 0 (by decide))
  have c3 : Lane base 3 _ c.mem := lane_zero Fc.scr.rdi (hc 1 (by decide))
  have e (d : Nat) (hd : d = a ∨ d = a + 48) : wordsVal c.mem base d 6 = wordsVal s.mem base d 6 := Fc.unch.wordsVal (List.forall_mem_cons.2 ⟨by dsimp only; omega, fun w hw => by have := hx w hw; omega⟩) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (entry_ok Fc.scr hz (a := a) (by omega) (by omega)) fun d ⟨⟨dx, dy, Ud⟩, kd⟩ => ?_
  rw [e _ (Or.inl rfl)] at dx
  rw [e _ (Or.inr rfl)] at dy
  have Fd := Fc.next kd (by decide) Ud (by simp [eW, w4])
  have d2 := c2.unch (by decide) Ud (eW_lane (by decide) (by decide))
  have d3 := c3.unch (by decide) Ud (eW_lane (by decide) (by decide))
  refine WP.mono (st3_ok Fd.scr hz (Or.inl ⟨rfl, rfl⟩)) fun t ⟨⟨e3, Ue⟩, ke⟩ => ?_
  have Fe := Fd.next ke (by decide) Ue (by simp)
  have k3 (l : Nat) (hl : l < 4) (h3 : l ≠ 3) {z : Fin p} (h : Hd 0 8 d ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch Fd.scr.rdi Fe.scr.rdi Ue ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), hl⟩ (fun w hw j hj => by
      simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) h
  have e3' : Lane base 3 (BitVec.ofNat 64 1) t.mem := ⟨e3, fun i hi h1 => by
    rw [Ue.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]; exact d3.2 i hi h1⟩
  refine ⟨Fe, by rw [ke.gpr _ (by decide), kd.gpr _ (by decide), vc.gpr]; exact b10, e3', ?_⟩
  exact lt4 (k3 0 (by decide) (by decide) dx) (k3 1 (by decide) (by decide) dy)
    (k3 2 (by decide) (by decide) (d2.hd Fd.scr.rdi (by decide) (by decide))) (e3'.hd Fe.scr.rdi (by decide) (by decide))

/-- The number at `a` into the entry's slot. -/
theorem limbs6_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) {a : Nat} (ha : a + 48 ≤ size)
    (ha' : a + 48 ≤ 2240 ∨ 3296 ≤ a) :
    WP isa (.block (limbs6 a 0)) s fun t => Fr base size [(2240, 1056)] s t ∧ Hd 0 8 t ⟨102, 0, 1⟩ (Fin.ofNat p (wordsVal s.mem base a 6)) := by
  have hn := hs.nowrap
  have sp {t : State} (ht : Scr t base size) (h9 : t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) (b o : Nat) (hb : b + 24 ≤ size)
      (ho : o + 104 ≤ size) := wpk [.rax, .rcx, .rdx, .r8] (split3_ok ht hb ho h9) rfl
  have e0 : limbs6 a 0 = [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ (split3 a 2240 ++ split3 (a + 24) 2368) := rfl
  rw [e0, WP.block_append_iff]
  have hd : WP isa (.block [.mov .r9 (.imm (-1)), .shift .shr .r9 16]) s fun t =>
      (t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hd fun t₀ ⟨⟨h9, hm⟩, k₀⟩ => ?_
  have F0 := (Fr.refl (W := [(2240, 1056)]) hs).regs k₀ (by decide) hm
  rw [WP.block_append_iff]
  refine WP.mono (sp F0.scr h9 a 2240 (by omega) (by omega)) fun t₁ ⟨⟨l1, u1, h9⟩, k1⟩ => ?_
  have F1 := F0.next k1 (by decide) u1 (by simp [w4])
  refine WP.mono (sp F1.scr h9 (a + 24) 2368 (by omega) (by omega)) fun t₂ ⟨⟨l2, u2, h9⟩, k2⟩ => ?_
  have F2 := F1.next k2 (by decide) u2 (by simp [w4])
  have kw (d : Nat) (hd : a ≤ d ∧ d + 8 ≤ a + 48) : word t₁.mem base d = word s.mem base d := F1.unch.word (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
  refine ⟨F2, hd_ent F2.scr.rdi (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [u2.word (by simp [w4]; omega) (by omega), ← hm]
    exact l1 i hi
  · rw [l2 i hi, kw _ (by omega), kw _ (by omega), kw _ (by omega)]

theorem VLay.bpl {K : JacWinCfg} {size : Nat} (h : VLay K size A) : BPl K size A := by
  have hJ := h.lay
  have h6 := h.n6
  have Dx : K.D.x ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have dy := h.dy
  have a1 := hJ.le (other_mem Dx); have a2 := hJ.le (other_mem Dy)
  have b1 := h.sl _ (other_mem Dx); have b2 := h.sl _ (other_mem Dy)
  have c1 := hJ.tbl _ (List.mem_append_right _ Dx); have c2 := hJ.tbl _ (List.mem_append_right _ Dy)
  have d1 := hJ.lay.mo _ (other_mem Dx); have d2 := hJ.lay.mo _ (other_mem Dy)
  have e1 := hJ.lay.tmp _ (other_mem Dx); have e2 := hJ.lay.tmp _ (other_mem Dy)
  have g := hJ.grid_le
  have := h.sz; have := h.imm; have := h.tv; have := h.tt; have := h.mt; have := h.tmp; have := h.mo; have := h.wz
  rw [h6] at a1 a2 c1 c2 d1 d2 e1 e2 g
  constructor <;> first | omega | exact h.xmo | (constructor <;> first | omega | exact h.xtbl)

/-- What the table's code writes besides the slots (`V`), and the inversion of it (`IW`). -/
structure VW (K : JacWinCfg) (V IW : List (Nat × Nat)) (A : Vec := .ifma) : Prop where
  v : VV V A
  t : (K.tbl, 3840) ∈ V
  d : (K.D.x, 96) ∈ V
  i : ∀ w ∈ IW, w ∈ V
  mo : ∀ w ∈ V, K.M.mo + 48 ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo
  ro : ∀ x ∈ jwRo K, ∀ w ∈ V, x + 48 ≤ w.1 ∨ w.1 + w.2 ≤ x
  bits : ∀ w ∈ V, K.bits + 5 * K.J ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  it : ∀ w ∈ IW, K.tbl + 3840 ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl

/-- What the code writes once it has `P`'s coordinates. -/
def aW (K : JacWinCfg) (IW : List (Nat × Nat)) (A : Vec := .ifma) : List (Nat × Nat) :=
  [(2240, 1296), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48), (K.R.z, 48), (K.E.x, 48)] ++ (IW ++ xz A)

theorem aW_l {K : JacWinCfg} {IW W : List (Nat × Nat)}
    (h : ∀ w ∈ W, ∃ w' ∈ [(2240, 1296), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48), (K.R.z, 48), (K.E.x, 48)], w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) :
    ∀ w ∈ W, ∃ w' ∈ aW K IW A, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
  obtain ⟨w', h1, h2⟩ := h w hw
  exact ⟨w', List.mem_append_left _ h1, h2⟩

theorem aW_x {K : JacWinCfg} {IW L : List (Nat × Nat)}
    (h : ∀ w ∈ L, ∃ w' ∈ [(2240, 1296), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48), (K.R.z, 48), (K.E.x, 48)], w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) :
    ∀ w ∈ L ++ xz A, ∃ w' ∈ aW K IW A, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 :=
  List.forall_mem_append.2 ⟨aW_l h, fun w hw => ⟨w, List.mem_append_right _ (List.mem_append_right _ hw), Nat.le_refl _, Nat.le_refl _⟩⟩

theorem aW_mo {K : JacWinCfg} {size : Nat} (hL : VLay K size A) {base : Addr} {inv : Prog isa} {IW : List (Nat × Nat)} (hI : InvSpecJ K Cv base size inv IW)
    {mem : Mem} (hM : ModOkW K.M size Cv.p mem base) : ∀ w ∈ aW K IW A, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
  have hJ := hL.lay
  have hB := hL.bpl
  rcases List.mem_append.1 hw with hw | hw
  · have mz := hJ.lay.mo K.R.z (other_mem (by jw_mem))
    have me := hJ.lay.mo K.E.x (by rw [hJ.Tx]; exact jg_mem (by decide))
    have h1 := hL.mo; have h2 := hB.mt; have h3 := hB.dmo; have h4 := hM.sep
    rw [hL.n6] at mz me h4 ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · exact (List.mem_append.1 hw).elim (hI.mo hJ hM w) fun hw => by rw [hL.n6]; exact hL.xmo w hw

theorem aW_r {K : JacWinCfg} {size : Nat} (hL : VLay K size A) {base : Addr} {inv : Prog isa} {IW : List (Nat × Nat)} (hI : InvSpecJ K Cv base size inv IW) :
    ∀ w ∈ aW K IW A, ∀ x ∈ [K.R.x, K.R.y], x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := fun w hw x hx => by
  have hJ := hL.lay
  have hne := fun i j hi hj h => hJ.ap_oth (K := K) (i := i) (j := j) hi hj h
  have hxr : K.R.x ≤ x ∧ x ≤ K.R.x + 48 := by
    have := hL.ry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  obtain ⟨hx, rz, rx, ry⟩ : x ∈ jwOther K ∧ (x + 8 * K.M.n ≤ K.R.z ∨ K.R.z + 8 * K.M.n ≤ x) ∧ (x + 8 * K.M.n ≤ K.D.x ∨ K.D.x + 8 * K.M.n ≤ x) ∧
      (x + 8 * K.M.n ≤ K.D.y ∨ K.D.y + 8 * K.M.n ≤ x) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by jw_mem, hne 0 2 (by decide) (by decide) (by decide), hne 0 3 (by decide) (by decide) (by decide), hne 0 4 (by decide) (by decide) (by decide)⟩
    · exact ⟨by jw_mem, hne 1 2 (by decide) (by decide) (by decide), hne 1 3 (by decide) (by decide) (by decide), hne 1 4 (by decide) (by decide) (by decide)⟩
  have re := hJ.jg_apart (List.mem_append_right _ hx) (i := 80) (by decide)
  rw [← hJ.Tx] at re
  have rt := hJ.lay.tmp x (other_mem hx)
  rcases List.mem_append.1 hw with hw | hw
  · have rg := hJ.tbl x (List.mem_append_right _ hx)
    have rs := hL.sl x (other_mem hx)
    have dy := hL.dy
    rw [hL.n6] at rz rx ry re rt rg ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rcases List.mem_append.1 hw with hw | hw
    swap
    · have := hL.xr w hw
      rw [hL.n6]; omega
    rcases hI.w w hw with rfl | rfl | ⟨-, h⟩ | rfl | rfl
    · exact re
    · exact rt
    · exact h x (other_mem hx)
    · exact rx
    · exact ry

section
variable {K : JacWinCfg} {size : Nat} {V IW : List (Nat × Nat)} (hL : VLay K size A) (hV : VW K V IW A) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv)
  {base : Addr}
include hL hp

/-- `P`'s coordinates out of Montgomery's form. -/
theorem xyP_ok {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) {P : Point Cv}
    (hF : JacWinPt K Cv base s P) {rest : Prog isa} {Q : State → Prop}
    (hr : ∀ c, Scr c base size → ModOkW K.M size Cv.p c.mem base → KeepRegs (powClob 6) s c → Unch base (jwW K) s.mem c.mem →
      wordsVal c.mem base K.R.x 6 < p → wordsVal c.mem base (K.R.x + 48) 6 < p →
      InvJ Cv (Fin.ofNat p (wordsVal c.mem base K.R.x 6)) (Fin.ofNat p (wordsVal c.mem base (K.R.x + 48) 6)) 1 P → WP isa rest.inline c Q) :
    WP isa (Code.seq (.block (setConst K.M.n K.D.y 1)) (.seq (fprogB K.M [.mul K.R.x K.P.x K.D.y, .mul K.R.y K.P.y K.D.y]) rest)).inline s Q := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hn := hs.nowrap
  have h1p : 1 < Cv.p := by decide +kernel
  have hD := (DE_ws hJ).2.1
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Px : K.P.x ∈ jwRo K := by jw_mem
  have Py : K.P.y ∈ jwRo K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have ro {x y : Nat} (hx : x ∈ jwRo K) (hy : y ∈ jwOther K) : x ≠ y := fun e => hJ.ro x hx (e ▸ hy)
  have nxy : K.R.x ≠ K.R.y := hJ.oth_ne (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have nxd : K.R.x ≠ K.D.y := hJ.oth_ne (i := 0) (j := 4) (by decide) (by decide) (by decide)
  simp only [Code.inline]
  refine WP.seq (WP.mono (setConst_ok hs (hJ.le (ws_mem hD)) (x := 1) (by rw [h6]; decide)) fun a ⟨a1, ka, Oa⟩ => ?_)
  have Ua : Unch base (jwW K) s.mem a.mem := Oa.unch.mono fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact mem_jwW_ws hD
  have sa := hs.of_keepRegs ka (by decide)
  have ea {x : Nat} (hx : x ∈ jwRo K) : wordsVal a.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    Oa.wordsVal (hJ.lay.apart _ _ (ro_mem hx) (ws_mem hD) (ro hx Dy)) (by have := hJ.le (ro_mem hx); omega)
  have la {x : Nat} (hx : x ∈ jwRo K) (h : x ∈ [K.P.x, K.P.y, K.P.z]) : wordsVal a.mem base x K.M.n < Cv.p := by rw [ea hx]; exact hF.ro_lt x h
  apply WP.seq
  rw [fprogB_cons_iff]
  refine WP.mono (slotMulJ_ok hJ hp sa (hM.unch Ua (hJ.w_mo hM) hn) (other_ws Rx) (ro_mem Px) (ws_mem hD) (la Px (by simp)) (by rw [a1]; exact h1p))
    fun b ⟨sb, kb, Ub, Mb, lb, vb, eb⟩ => ?_
  rw [fprogB_single]
  refine WP.mono (slotMulJ_ok hJ hp sb Mb (other_ws Ry) (ro_mem Py) (ws_mem hD) (by rw [eb _ (ro_mem Py) (ro Py Rx)]; exact la Py (by simp))
    (by rw [eb _ (ws_mem hD) nxd.symm, a1]; exact h1p)) fun c ⟨sc, kc, Uc, Mc, lc, vc, ec⟩ => ?_
  have e1 : tmv Cv K.M.n base a K.D.y = toM Cv.p (2 ^ (64 * K.M.n)) 1 := by unfold tmv; rw [a1]
  rw [tmv_congr (eb _ (ro_mem Py) (ro Py Rx)), tmv_congr (eb _ (ws_mem hD) nxd.symm), e1, tmv_congr (ea Py)] at vc
  rw [e1, tmv_congr (ea Px), ← tmv_congr (ec _ (other_mem Rx) nxy)] at vb
  have px := toM_out hp vb
  have py := toM_out hp vc
  rw [← ec _ (other_mem Rx) nxy] at lb
  have J : InvJ Cv (tmv Cv K.M.n base s K.P.x) (tmv Cv K.M.n base s K.P.y) (tmv Cv K.M.n base s K.P.z) P := InvJ.of_rep01 hF.pt (Or.inl hF.pz)
  rw [hF.pz, ← px, ← py] at J
  rw [h6] at kb kc lb lc J
  rw [hL.ry] at lc J
  exact hr c sc Mc (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide)))
    (((Ua.trans Ub).trans Uc).mono fun w hw => by simpa only [List.mem_append, or_self] using hw) lb lc J

include hC

omit hC in
/-- A product on the slots, and all that it writes. -/
theorem sMul_ok {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) {o b : Nat} (ho : o ∈ jwSlots K) (hb : b ∈ jwSlots K)
    (hlo : wordsVal s.mem base o K.M.n < Cv.p) (hlb : wordsVal s.mem base b K.M.n < Cv.p) :
    WP isa (opProg K.M (.mul o o b)).inline s fun t => KeepRegs (clob K.M.n) s t ∧ Unch base [(o, 48), (K.M.tmp, 48)] s.mem t.mem ∧
      tmv Cv K.M.n base t o = tmv Cv K.M.n base s o * tmv Cv K.M.n base s b ∧ wordsVal t.mem base o K.M.n < Cv.p := by
  have h2 {x : Nat} {q : Nat → Prop} (h0 : q o) (h1 : q b) (hx : x ∈ [o, b]) : q x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have I : VG.Proof.Weierstrass.X86_64.Inv K.M base size Cv.p (· ∈ jwSlots K) [o, b] (tmv Cv K.M.n base s) s :=
    ⟨hs, hM, fun x hx => h2 (q := fun x => x ∈ jwSlots K) ho hb hx, fun x hx => h2 (q := fun x => wordsVal s.mem base x K.M.n < Cv.p) hlo hlb hx, fun _ _ => rfl⟩
  refine WP.mono (opProg_ok hL.lay.lay hp I (op := .mul o o b) (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ho
    · exact h2 (q := fun x => x ∈ jwSlots K) ho hb hx) fun x hx => hx) fun t ⟨k, I'⟩ => ⟨⟨k.gpr, k.rd, k.wr⟩, fun x hx => ?_, ?_⟩
  · rw [show 48 = 8 * K.M.n by rw [hL.n6]] at hx
    exact k.mem x (hx _ (List.mem_cons_self ..)) (hx (K.M.tmp, 8 * K.M.n) (by simp))
  · have v := I'.val o (List.mem_cons_self ..)
    simp only [FOp.run, Fun.update_self] at v
    exact ⟨v, I'.lt o (List.mem_cons_self ..)⟩

omit hL hp hC in
/-- The inverse of `z`, from that of `z R⁻¹` by `R⁻²`. -/
theorem inv_arith {C : Curve} (hC : Law C) {R v ri : Nat} (hR : UnitMod C.p R) {z u : Fe C} (hz : z ≠ 0)
    (hu : u = (z * toM C.p R 1) ^ (C.p - 2)) (hri : toM C.p R ri = toM C.p R 1 * toM C.p R 1) (h : toM C.p R v = u * toM C.p R ri) :
    (Fin.ofNat C.p v : Fe C) * z = 1 := by
  have r0 : toM C.p R 1 ≠ 0 := fun e => by
    have h1 := mul_rinv hR
    have : Fin.ofNat C.p 1 = (1 : Fe C) := rfl
    unfold toM at e
    rw [this] at e
    refine hC.one_ne_zero ?_
    rw [← h1]
    generalize (Fin.ofNat C.p R : Fe C) = a at e ⊢
    generalize (rinv C.p R : Fe C) = b at e ⊢
    grind
  have hf := hC.fermat (hC.mul_ne_zero hz r0)
  rw [← hu] at hf
  rw [hri] at h
  have e : toM C.p R v = (u * toM C.p R 1) * toM C.p R 1 := by rw [h]; grind
  rw [toM_out hR e]
  generalize (toM C.p R 1 : Fe C) = r at hf ⊢
  grind

omit hL hp hC in
theorem kw_len (A : Vec) : (kw A).length ≤ 30 := by cases A <;> decide

omit hL hp hC in
/-- What `tinv_ok` writes. -/
def iW (K : JacWinCfg) (IW : List (Nat × Nat)) (A : Vec := .ifma) : List (Nat × Nat) := [(2240, 1056), (3296, 240), (K.R.z, 48), (K.D.y, 48), (K.E.x, 48), (K.M.tmp, 48)] ++ (IW ++ xz A)

/-- The inverse of the last sum's `Z`, into the entry's slot. -/
theorem tinv_ok {inv : Prog isa} (hI : InvSpecJ K Cv base size inv IW) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem A) {z : CoZ p} (hH : Holds 0 8 s (stK A) (stX z))
    (hZ : z.Z ≠ 0) {ri : Nat} (hri : ri < Cv.p) (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1)
    {rest : Prog isa} {Q : State → Prop}
    (hr : ∀ t, Fr base size (iW K IW A) s t → KOk base t.mem A → (∃ w : Fin p, Hd 0 8 t ⟨102, 0, 1⟩ w ∧ w * z.Z = 1) → WP isa rest.inline t Q) :
    WP isa (Code.seq (.block (tz 8 SLOTS A ++ carE A ++ save Impl.Fe48.X86_64.ST A ++ ([.vop .vzeroupper] : List Instr) ++ pack K.M 0 K.R.z)) <|
      .seq inv <| .seq (.block (setConst K.M.n K.D.y ri)) <| .seq (fprogB K.M [.mul K.E.x K.E.x K.D.y]) <| .seq (consts A) <|
      .seq (.block (limbs6 K.E.x 0)) rest).inline s Q := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hz := hL.sz
  have hn := hs.nowrap
  have Rz : K.R.z ∈ jwSlots K := other_mem (by jw_mem)
  have Dy : K.D.y ∈ jwSlots K := other_mem (by jw_mem)
  have Ex : K.E.x ∈ jwSlots K := by rw [hJ.Tx]; exact jg_mem (by decide)
  have nED : K.E.x ≠ K.D.y := by rw [hJ.Tx]; exact (hJ.jg_ne (List.mem_append_right _ (by jw_mem)) (by decide)).symm
  have hap := hJ.lay.apart _ _ Ex Dy nED
  have et := hJ.lay.tmp _ Ex
  have lz := hJ.le Rz; have ld := hJ.le Dy; have le := hJ.le Ex
  have sz := hL.sl _ Rz; have sd := hL.sl _ Dy; have se := hL.sl _ Ex
  have mz := hJ.lay.mo _ Rz; have md := hJ.lay.mo _ Dy; have me := hJ.lay.mo _ Ex
  have ht := hL.tmp
  have hmv := hL.mo
  have hms := hM.sep
  rw [h6] at lz ld le mz md me hap et hms
  have hWm : ∀ w ∈ iW K IW A, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · rw [h6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · exact (List.mem_append.1 hw).elim (hI.mo hJ hM w) fun hw => by rw [h6]; exact hL.xmo w hw
  have hm {t : State} (F : Fr base size (iW K IW A) s t) : ModOkW K.M size Cv.p t.mem base := hM.unch F.unch hWm hn
  simp only [Code.inline]
  apply WP.seq
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hl8 : ((stK A).drop 8).length + 8 = (stK A).length := by cases A <;> rfl
  have hH' : Holds 0 8 s ((stK A).drop 8) fun i => stX z (i + 8) := fun i hi => hH (i + 8) (by omega)
  refine WP.mono (lin_ok (show (0 : Nat) < 32 by decide) (ctx_ok hs hL.wz h10 hk) hH' tz_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_
  have va := ra.vs (ctx_ok hs hL.wz h10 hk).small
  have Fa := (Fr.refl (W := iW K IW A) hs).vs va (mem_xz' (by simp))
  have Ua : Unch base ((2496, 800) :: xz A) s.mem a.mem := by have := va.mem; rw [hs.rdi] at this; exact this
  rw [← List.append_assoc (carE A), WP.block_append_iff]
  refine WP.mono (ln_ok (ctx_ok Fa.scr hL.wz (by rw [va.gpr]; exact h10) (hk.unch Ua (k_xz (L := [(2496, 800)]) (by simp)))) Fa.scr.rdi (by cases A <;> decide) ha) fun b ⟨vb, hb⟩ => ?_
  have Fb := Fa.vs vb (mem_xz' (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok b) fun c ⟨cm, kc⟩ => ?_
  have Fc := Fb.regs kc (by simp) cm
  rw [← cm] at hb
  refine WP.mono (pack_ok (M := K.M) (m := p) Fc.scr hz h6 (hm Fc) ht (l := 0) (o := K.R.z) (by decide) (by omega) (by omega) (by omega) (hb 0 (by decide)).1)
    fun d ⟨d1, kd, Ud⟩ => ?_
  have Fd := Fc.next kd (by decide) Ud (by simp [iW])
  have hp0 : 0 < Cv.p := by decide +kernel
  obtain ⟨Z, hZe⟩ : ∃ Z : Fin Cv.p, Z = z.Z := ⟨z.Z, rfl⟩
  have dz : tmv Cv K.M.n base d K.R.z = Z * toM Cv.p (2 ^ (64 * K.M.n)) 1 := by
    have e : Fin.ofNat Cv.p (wordsVal d.mem base K.R.z K.M.n) = Z := by
      rw [h6, d1, hZe]
      exact (ofNat_mod _).trans ((hb 0 (by decide)).2.trans (one_term (fun i => stX z (i + 8)) 3))
    have h1 : Fin.ofNat Cv.p 1 = 1 := rfl
    unfold tmv toM
    rw [e, h1, Lean.Grind.Semiring.one_mul]
  apply WP.seq
  refine WP.mono (hI.ok d Fd.scr (hm Fd) (by rw [h6, d1]; exact Nat.mod_lt _ hp0)) fun e ⟨ke, Ue, le', ve⟩ => ?_
  rw [h6] at ke
  have Fe := Fd.next ke (by decide) Ue fun w hw => ⟨w, List.mem_append_right _ (List.mem_append_left _ hw), Nat.le_refl _, Nat.le_refl _⟩
  apply WP.seq
  refine WP.mono (setConst_ok Fe.scr (hJ.le Dy) (Nat.lt_trans hri (by rw [h6]; decide +kernel))) fun f ⟨f1, kf, Of⟩ => ?_
  have Ff := Fe.next kf (by decide) Of.unch (by rw [h6]; simp [iW])
  have fe : wordsVal f.mem base K.E.x K.M.n = wordsVal e.mem base K.E.x K.M.n := Of.wordsVal (by rw [h6]; exact hap) (by rw [h6]; omega)
  apply WP.seq
  rw [fprogB_single]
  refine WP.mono (sMul_ok hL hp Ff.scr (hm Ff) Ex Dy (by rw [fe]; exact le') (by rw [f1]; exact hri)) fun g ⟨kg, Ug, vg, _⟩ => ?_
  rw [h6] at kg
  have Fg := Ff.next kg (by decide) Ug (by simp [iW])
  apply WP.seq
  simp only [consts, Code.inline]
  refine WP.mono (setConst_ok Fg.scr (n := (kw A).length) (o := KB) (x := knum A) (by have := kw_len A; unfold KB; omega) (by cases A <;> decide +kernel))
    fun i ⟨i1, ki, Oi⟩ => ?_
  have hi : KOk base i.mem A := kok_of i1
  have Ui : Unch base [(3296, 240)] g.mem i.mem := Oi.unch.cover (by have := kw_len A; unfold KB; simp; omega)
  have Fi := Fg.next ki (by decide) Ui (by simp [iW])
  apply WP.seq
  refine WP.mono (limbs6_ok Fi.scr hz (a := K.E.x) (by omega) (by omega)) fun t ⟨Ft, ht⟩ => ?_
  rw [Ui.wordsVal (by simp; omega) (by omega)] at ht
  refine hr t (Fi.next Ft.keep ⟨fun _ h => h, by decide⟩ Ft.unch (by simp [iW])) (hi.unch Ft.unch (by simp)) ⟨_, ht, ?_⟩
  rw [dz] at ve
  rw [tmv_congr fe] at vg
  have e1 : tmv Cv K.M.n base f K.D.y = toM Cv.p (2 ^ (64 * K.M.n)) ri := by unfold tmv; rw [f1]
  rw [e1] at vg
  have := inv_arith hC hp (by rw [hZe]; exact hZ) ve hri' vg
  rw [h6, hZe] at this
  exact this

include hV

/-- The table of `P`, `3 P`, …, in affine coordinates and not in Montgomery's form. -/
theorem vtab_ok (hO : PrimeOrder Cv) (hM3 : AM3 Cv) {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {inv : Prog isa}
    (hI : InvSpecJ K Cv base size inv IW) {n : Nat} (h1 : 1 ≤ n) (hn15 : n ≤ 15) {ri : Nat} (hri : ri < Cv.p)
    (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size Cv.p s.mem base) (hF : JacWinPt K Cv base s P) :
    WP isa (vtab K n inv ri A).inline s fun t => Scr t base size ∧ ModOkW K.M size Cv.p t.mem base ∧ KeepRegs (powClob 6) s t ∧
      Unch base (jwW K ++ V) s.mem t.mem ∧ KOk base t.mem A ∧ ∀ m, 1 ≤ m → m ≤ n + 1 → EntA K base P t.mem m := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hz := hL.sz
  have hn := hs.nowrap
  have hB := hL.bpl
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Rz : K.R.z ∈ jwOther K := by jw_mem
  have Dx : K.D.x ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  unfold vtab
  refine xyP_ok hL hp hs hM hF fun c sc Mc kc Uc lx ly J => ?_
  generalize hx : (Fin.ofNat p (wordsVal c.mem base K.R.x 6)) = x at J
  generalize hy : (Fin.ofNat p (wordsVal c.mem base (K.R.x + 48) 6)) = y at J
  have hcz := cz_ok hC hO hM3 (by decide +kernel) hP hP0 J
  simp only [consts, Code.inline]
  apply WP.seq
  refine WP.mono (setConst_ok sc (n := (kw A).length) (o := KB) (x := knum A) (by have := kw_len A; unfold KB; omega) (by cases A <;> decide +kernel))
    fun d ⟨d1, kd, Od⟩ => ?_
  have hkd : KOk base d.mem A := kok_of d1
  have Ud : Unch base [(3296, 240)] c.mem d.mem := Od.unch.cover (by have := kw_len A; unfold KB; simp; omega)
  have F0 : Fr base size (aW K IW A) c c := Fr.refl sc
  have Fd := F0.next kd (by decide) Ud (aW_l (by simp))
  have hWm := aW_mo hL hI Mc
  have hm {t : State} (F : Fr base size (aW K IW A) c t) : ModOkW K.M size Cv.p t.mem base := Mc.unch F.unch hWm hn
  have hR {t : State} (F : Fr base size (aW K IW A) c t) : wordsVal t.mem base K.R.x 6 = wordsVal c.mem base K.R.x 6 ∧
      wordsVal t.mem base (K.R.x + 48) 6 = wordsVal c.mem base (K.R.x + 48) 6 := by
    have l1 := hJ.le (other_mem Rx); have l2 := hJ.le (other_mem Ry)
    rw [h6] at l1 l2; rw [hL.ry] at l2
    have r := fun w hw => aW_r hL hI w hw
    rw [h6, hL.ry] at r
    exact ⟨F.unch.wordsVal (fun w hw => r w hw _ (by simp)) (by omega), F.unch.wordsVal (fun w hw => r w hw _ (by simp)) (by omega)⟩
  have ry := hL.ry
  have l1 := hJ.le (other_mem Rx); have l2 := hJ.le (other_mem Ry)
  have s1 := hL.sl _ (other_mem Rx); have s2 := hL.sl _ (other_mem Ry)
  rw [h6] at l1 l2
  apply WP.seq
  rw [List.append_assoc, List.append_assoc]
  refine WP.mono (ent1_ok Fd.scr hz hL.wz hkd (a := K.R.x) (by omega) (by omega) hL.xr) fun e ⟨Fe, e10, _, He⟩ => ?_
  rw [(hR Fd).1, (hR Fd).2, hx, hy] at He
  have Fe' := Fd.next Fe.keep ⟨fun _ h => h, by decide⟩ Fe.unch (aW_x (L := [(2240, 1056)]) (by simp))
  have hke := hkd.unch Fe.unch (k_xz (L := [(2240, 1056)]) (by simp))
  apply WP.seq
  refine WP.mono (tfwd_ok hB.toTPl h1 hn15 Fe.scr hke e10 He) fun f If => ?_
  have tv := hB.v
  have Ff := Fe'.next If.fr.keep ⟨fun _ h => h, by decide⟩ If.fr.unch (aW_x (by simp))
  have hkf := hke.unch If.fr.unch (k_xz (by simp; omega))
  refine tinv_ok hL hp hC hI Ff.scr (hm Ff) If.ptr hkf If.st (hcz n hn15).z hri hri' (rest := .seq (tback K n A) (.block (Impl.Weierstrass.X86_64.copy 12 (K.ent 1 0) K.R.x)))
    fun g Fg hkg hw => ?_
  have rt := hJ.tbl _ (List.mem_append_right _ Rx)
  have rt' := hJ.tbl _ (List.mem_append_right _ Ry)
  have zt := hJ.tbl _ (List.mem_append_right _ Rz)
  have dt := hB.dt; have tt := hB.tt; have dy := hB.dy
  have eT : K.E.x = K.tbl + 3840 := by rw [hJ.Tx]; unfold jg; rw [h6]
  have gl := hJ.grid_le
  rw [h6] at rt rt' zt gl
  have hSg : Sums K base g.mem (cz x y) n := If.sums.unch Fg.unch (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · rcases List.mem_append.1 hw with hw | hw
      · have := hV.it w hw; omega
      · have := hL.xtbl w hw; omega) (by omega)
  have Fg' := Ff.next Fg.keep ⟨fun _ h => h, by decide⟩ Fg.unch fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact aW_l (W := [(2240, 1056), (3296, 240), (K.R.z, 48), (K.D.y, 48), (K.E.x, 48), (K.M.tmp, 48)]) (by simp; omega) w hw
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
  simp only [Code.inline]
  apply WP.seq
  refine WP.mono (tback_ok hB h1 hn15 Fg'.scr hkg (hm Fg') hC hcz hw hSg) fun h ⟨Fh, eh⟩ => ?_
  have Fh' := Fg'.next Fh.keep ⟨fun _ h => h, by decide⟩ Fh.unch (aW_x (by simp))
  have hkh := hkg.unch Fh.unch (k_xz (by have := hB.dv; have := hB.tv; simp; omega))
  -- the first entry
  have ce : Impl.Weierstrass.X86_64.copy 12 (K.ent 1 0) K.R.x = Impl.Weierstrass.X86_64.copy 6 K.tbl K.R.x ++ Impl.Weierstrass.X86_64.copy 6 (K.tbl + 48) (K.R.x + 48) := by
    have : K.ent 1 0 = K.tbl := by rw [ent_eq]; unfold jg; omega
    rw [this]; rfl
  rw [ce, WP.block_append_iff]
  refine WP.mono (copy_ok 6 Fh'.scr (o := K.tbl) (a := K.R.x) (by omega) (by omega) (by omega)) fun i ⟨i1, ki, Oi⟩ => ?_
  have Fi := Fh'.next ki (by decide) Oi.unch (aW_l (by simp))
  refine WP.mono (copy_ok 6 Fi.scr (o := K.tbl + 48) (a := K.R.x + 48) (by omega) (by omega) (by omega)) fun t ⟨t1, kt, Ot⟩ => ?_
  have Ft := Fi.next kt (by decide) Ot.unch (aW_l (by simp))
  have Uht := Oi.unch.trans Ot.unch
  rw [(hR Fh').1, ← (hR F0).1] at i1
  rw [(hR Fi).2] at t1
  have t0 : wordsVal t.mem base K.tbl 6 = wordsVal c.mem base K.R.x 6 := by
    rw [← i1]; exact Ot.wordsVal (by omega) (by omega)
  refine ⟨Ft.scr, hm Ft, kc.trans Ft.keep, (Uc.trans Ft.unch).cover fun w hw => ?_, hkh.unch Uht (by simp; omega), fun m h1 hm => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · rcases List.mem_append.1 hw with hw | hw
      · have m1 := mem_jwW_ws (other_ws Rz)
        have m2 := mem_jwW_ws (DE_ws hJ).2.2.2
        have m3 := mem_jwW_tmp (K := K)
        rw [h6] at m1 m2 m3
        refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_append_right _ hV.v.1
        · exact List.mem_append_right _ hV.t
        · exact List.mem_append_right _ hV.d
        · exact List.mem_append_left _ m3
        · exact List.mem_append_left _ m1
        · exact List.mem_append_left _ m2
      · exact ⟨w, List.mem_append_right _ ((List.mem_append.1 hw).elim (hV.i w) (hV.v.2 w)), Nat.le_refl _, Nat.le_refl _⟩
  · by_cases h2 : m = 1
    · subst h2
      unfold EntA
      rw [show K.tbl + 240 * (1 - 1) = K.tbl by omega, t0, t1, hx, hy, show 2 * 1 - 1 = 1 from rfl, mul_one_pt]
      exact ⟨lx, ly, J⟩
    · exact (eh m (by omega) hm).congr (Uht.wordsVal (by simp; omega) (by omega)) (Uht.wordsVal (by simp; omega) (by omega))

end

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64

attribute [local irreducible] VG.Spec.P384.p

variable {A : Vec}

/-! ## The first entry -/

open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)

theorem set1_chk : linChk (par A) 8 (one4 ++ fstK) (set1O 8 102) (set1 8 SLOTS A) = some () := pts.set.ok.2.1

/-- The accumulator from the first entry. -/
theorem fstX {m : Nat} [NeZero m] (x y : Fin m) : ∀ i < 7, outX (sq4 (outX (xyX x y) fstO)) (set1O 8 102) i = accX x y 1 (i + 4) := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [outX, sq4, set1O, fstO, evF, List.getD_cons_zero, List.getD_cons_succ, accX, xyX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3] <;> grind -lia

theorem first_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size A) (hV : VV V A) (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) (h : VFr K base size V P k s₀ s A) :
    WP isa (first K A).inline s fun t => VInv K base size V P k s₀ (K.J - 1) t A := by
  have hJ := hL.lay
  have hJ4 := hJ.J
  have hz := hL.sz
  have hn := h.scr.nowrap
  have e0 : (first K A).inline = .seq (.block ((ptr ++ (zeroE A ++ (entry K.tbl ++
      [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax]))) ++ (List.range 8).map fun i => A.lds 8 SLOTS i SE i))
    (.seq (.block (sqC A)) (.block (set1 8 SLOTS A ++ ([.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax] ++
      [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))])))) := by
    cases A <;> rfl
  rw [e0]
  apply WP.seq
  have hj0 : jg K 0 = K.tbl := by unfold jg; omega
  have gl := hJ.grid_le
  rw [hL.n6] at gl
  have tv := hL.tv
  rw [WP.block_append_iff]
  refine WP.mono (ent1_ok h.scr hz hL.wz h.kok (a := K.tbl) (by omega) (by omega) fun w hw => by have := hL.xtbl w hw; omega) fun e ⟨Fe, e10, e3', He⟩ => ?_
  obtain ⟨l0, l1, I⟩ := h.tbl 1 (by decide) (by decide)
  have t0 : entS K 1 0 = K.tbl := hj0
  have t1 : entS K 1 1 = K.tbl + 48 := by unfold entS jg; rw [hL.n6]
  rw [t0, t1, show 2 * 1 - 1 = 1 from rfl, mul_one_pt] at I
  generalize (Fin.ofNat p (wordsVal s.mem base K.tbl 6)) = x at He I
  generalize (Fin.ofNat p (wordsVal s.mem base (K.tbl + 48) 6)) = y at He I
  replace Fe := h.next hL hV Fe.unch Fe.keep (List.forall_mem_cons.2 ⟨Or.inr (Or.inl (by decide)), fun _ hw => Or.inr (Or.inr hw)⟩)
  refine WP.mono (lin_ok (show (0 : Nat) < 32 by decide) (Fe.ctx hL e10) He fst_chk) fun f ⟨⟨_, rf⟩, hf⟩ => ?_
  have vf := rf.vs (Fe.ctx hL e10).small
  have Ff := Fe.vs hL hV vf
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [vf.gpr]; exact e10
  -- its square
  apply WP.seq
  refine WP.mono (prods.sqr_ok (Ff.ctx hL f10) (by cases A <;> decide) hf) fun g ⟨vg, hg⟩ => ?_
  have Fg := Ff.vs hL hV vg
  have g10 : g.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [vg.gpr]; exact f10
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (show (0 : Nat) < 32 by decide) (Fg.ctx hL g10) hg set1_chk) fun i ⟨⟨_, ri⟩, hi⟩ => ?_
  have vi := ri.vs (Fg.ctx hL g10).small
  have Fi := Fg.vs hL hV vi
  have vei := (vf.trans vg).trans vi
  have Uei : Unch base ((2496, 800) :: xz A) e.mem i.mem := by have := vei.mem; rw [Fe.scr.rdi] at this; exact this
  -- its last lane zero again
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl (st3_ok Fi.scr hz (Or.inr ⟨rfl, rfl⟩))) fun u ⟨⟨⟨u3, Uu⟩, ku⟩, uv⟩ => ?_
  have Fu := Fi.next hL hV Uu (ku.mono (by decide)) (by simp)
  refine WP.mono (vk rfl (mov32Rbx_ok u (j := K.J - 1) (by omega))) fun t ⟨⟨tb, kt⟩, tv⟩ => ?_
  have Ft := Fu.next hL hV (W := []) (t := t) (by rw [kt.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kt).mono (by decide)) (by simp)
  have Uet : Unch base ((2496, 800) :: xz A ++ [(2264, 8)]) e.mem t.mem := by rw [kt.2.1]; exact Uei.trans Uu
  have hUw : ∀ w ∈ (2496, 800) :: xz A ++ [(2264, 8)], w.1 = 2264 ∧ w.2 = 8 ∨ 2496 ≤ w.1 ∨ w.1 + w.2 ≤ 2240 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inr (Or.inl (Nat.le_refl _))
      · have := xz_at w hw; omega
    · cases List.mem_singleton.1 hw; exact Or.inl ⟨rfl, rfl⟩
  have kz (l : Nat) (hl : l < 4) (h3 : l ≠ 3) {z : Fin p} (h : Hd 0 8 e ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch Fe.scr.rdi Ft.scr.rdi Uet ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), hl⟩ (fun w hw j hj => by
      rcases hUw w hw with ⟨h1, h2⟩ | h | h <;> dsimp only <;> omega) h
  have t3 : Lane base 3 (BitVec.ofNat 64 0) t.mem := ⟨by rw [kt.2.1]; exact u3, fun j hj h1 => by
    rw [Uet.word (fun w hw => by rcases hUw w hw with ⟨h1, h2⟩ | h | h <;> omega) (by omega)]
    exact e3'.2 j hj h1⟩
  have Et : E4 x y t := lt4 (kz 0 (by decide) (by decide) (He 0 (by decide))) (kz 1 (by decide) (by decide) (He 1 (by decide)))
    (kz 2 (by decide) (by decide) (He 2 (by decide))) (t3.hd Ft.scr.rdi (by decide) (by decide))
  -- the accumulator
  have Ht : Holds 0 8 t accS fun i => accX x y 1 (i + 4) := by
    have hi' := holds_unch Fi.scr.rdi Fu.scr.rdi Uu (by simp) (by decide) hi
    refine holds_vk tv kt.2.1 (kt.1 _ (by decide)) (holds_le hi' (by decide) fun i hi => ?_)
    exact fstX x y i hi
  exact ⟨Ft, ⟨x, y, Et⟩, tb, by rw [kt.1 _ (by decide), ku.gpr _ (by decide), vi.gpr, vg.gpr]; exact f10, x, y, 1, Ht, fun hv => by rw [(OddWin.oe_top hv.1 (by omega) hkJ).2, mul_one_pt]; exact I⟩

/-! ## The result -/

/-- What `outR` writes. -/
def oW (K : JacWinCfg) (A : Vec := .ifma) : List (Nat × Nat) := [(K.R.x, 48), (K.R.y, 48), (K.R.z, 48), (K.D.y, 48), (K.M.tmp, 48), (2240, 1056)] ++ xz A

/-- The accumulator out of the vectors: `R = (4 X, 8 Y, 2 Z)`. -/
theorem outR_core {K : JacWinCfg} {base : Addr} {size : Nat} (hL : VLay K size A) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size Cv.p s.mem base) (hk : KOk base s.mem A) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {X Y Z : Fin p}
    (hX : Holds 0 8 s accT fun i => accX X Y Z (i + 4)) :
    WP isa (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) A).inline s fun t => Fr base size (oW K A) s t ∧ ModOkW K.M size Cv.p t.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < Cv.p) ∧ tmv Cv K.M.n base t K.R.x = (4 * X : Fin p) ∧ tmv Cv K.M.n base t K.R.y = (8 * Y : Fin p) ∧
      tmv Cv K.M.n base t K.R.z = (2 * Z : Fin p) := by
  have hJ := hL.lay
  have hz := hL.sz
  have hn := hs.nowrap
  have e0 : (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) A).inline = .seq (.block (out1 8 SLOTS A ++ (carE A ++ save Impl.Fe48.X86_64.ST A) ++ ([.vop .vzeroupper] ++ (pack K.M 0 K.R.x ++ (pack K.M 1 K.R.y ++
      (pack K.M 2 K.R.z ++ setConst K.M.n K.D.y (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p)))))))
      (fprogB K.M [.mul K.R.x K.R.x K.D.y, .mul K.R.y K.R.y K.D.y, .mul K.R.z K.R.z K.D.y]).inline := by
    simp only [outR, Code.inline, List.append_assoc]
  have h6 := hL.n6
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Rz : K.R.z ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have mo {x : Nat} (hx : x ∈ jwSlots K) := hJ.lay.mo x hx
  have hne := fun i j hi hj h => hJ.oth_ne (K := K) (i := i) (j := j) hi hj h
  have nxy : K.R.x ≠ K.R.y := hne 0 1 (by decide) (by decide) (by decide)
  have nxz : K.R.x ≠ K.R.z := hne 0 2 (by decide) (by decide) (by decide)
  have nyz : K.R.y ≠ K.R.z := hne 1 2 (by decide) (by decide) (by decide)
  have nxd : K.R.x ≠ K.D.y := hne 0 4 (by decide) (by decide) (by decide)
  have nyd : K.R.y ≠ K.D.y := hne 1 4 (by decide) (by decide) (by decide)
  have nzd : K.R.z ≠ K.D.y := hne 2 4 (by decide) (by decide) (by decide)
  have ap {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (h : x ≠ y) := hJ.lay.apart x y (other_mem hx) (other_mem hy) h
  have wm : ∀ w ∈ oW K A, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    have f {x : Nat} (hx : x ∈ jwOther K) : K.M.mo + 8 * K.M.n ≤ x ∨ x + 48 ≤ K.M.mo := by
      have := mo (other_mem hx); rw [h6] at this ⊢; omega
    rcases List.mem_append.1 hw with hw | hw
    swap
    · rw [h6]; exact hL.xmo w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact f Rx
    · exact f Ry
    · exact f Rz
    · exact f Dy
    · have := hM.sep; rw [h6] at this ⊢; exact this
    · have := hL.mo; rw [h6]; dsimp only; omega
  have hm {t : State} (F : Fr base size (oW K A) s t) : ModOkW K.M size Cv.p t.mem base := hM.unch F.unch wm hn
  have w1 {x : Nat} (hx : x ∈ [K.R.x, K.R.y, K.R.z, K.D.y]) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], ∃ w' ∈ oW K A, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hx
    refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    rcases hw with rfl | rfl
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [oW]
    · simp [oW]
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (out_ok (ctx_ok hs hL.wz h10 hk) hs.rdi hX) fun a ⟨va, ab, ax, ay, az⟩ => ?_
  have Fa := (Fr.refl (W := oW K A) hs).vs va (mem_xz (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by simp) bm
  rw [← bm] at ab ax ay az
  have pk {t : State} (Ft : Fr base size (oW K A) s t) {x : Nat} (hx : x ∈ jwOther K) {l : Nat} (hl : l < 4) (hb : ln base t.mem l < 2 * p) :=
    pack_ok (M := K.M) (m := p) Ft.scr hz h6 (hm Ft) hL.tmp hl (o := x) (by have := hJ.le (other_mem hx); rw [h6] at this; exact this)
      (hL.sl _ (other_mem hx)) (by have := mo (other_mem hx); rw [h6] at this; exact this.symm) hb
  have hsl {x : Nat} (hx : x ∈ jwOther K) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hL.sl _ (other_mem hx)
    · exact hL.tmp
  have kp {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (hxy : x ≠ y) {m m' : Mem} (hU : Unch base [(x, 48), (K.M.tmp, 48)] m m') :
      wordsVal m' base y K.M.n = wordsVal m base y K.M.n := hU.wordsVal (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have := ap hy hx hxy.symm; rw [h6] at this ⊢; exact this
    · have := hJ.lay.tmp y (other_mem hy); rw [h6] at this ⊢; exact this) (by have := hJ.le (other_mem hy); omega)
  have kc : (∀ r ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14], r ∈ powClob 6) ∧
    .rdi ∉ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] := by decide
  rw [WP.block_append_iff]
  refine WP.mono (pk Fb Rx (by decide) (ab 0 (by decide))) fun c ⟨c1, kc', Uc⟩ => ?_
  have Fc := Fb.next kc' kc Uc (w1 (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (pk Fc Ry (l := 1) (by decide) (by rw [ln_eq Uc (hsl Rx) (by decide)]; exact ab 1 (by decide))) fun d ⟨d1, kd, Ud⟩ => ?_
  have Fd := Fc.next kd kc Ud (w1 (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (pk Fd Rz (l := 2) (by decide) (by rw [ln_eq Ud (hsl Ry) (by decide), ln_eq Uc (hsl Rx) (by decide)]; exact ab 2 (by decide))) fun e ⟨e1, ke, Ue⟩ => ?_
  have Fe := Fd.next ke kc Ue (w1 (by simp))
  rw [ln_eq Uc (hsl Rx) (by decide)] at d1
  rw [ln_eq Ud (hsl Ry) (by decide), ln_eq Uc (hsl Rx) (by decide)] at e1
  rw [← h6] at c1 d1 e1
  have hp0 : 0 < Cv.p := by decide +kernel
  have h2lt : 2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p < Cv.p := Nat.mod_lt _ hp0
  refine WP.mono (setConst_ok Fe.scr (hJ.le (other_mem Dy)) (Nat.lt_trans h2lt (by rw [h6]; decide +kernel))) fun f ⟨f1, kf, Of⟩ => ?_
  have kOf {x : Nat} (hx : x ∈ jwOther K) (hne : x ≠ K.D.y) : wordsVal f.mem base x K.M.n = wordsVal e.mem base x K.M.n :=
    Of.wordsVal (ap hx Dy hne) (by have := hJ.le (other_mem hx); omega)
  have fx : wordsVal f.mem base K.R.x K.M.n = ln base b.mem 0 % p := by
    rw [kOf Rx nxd, kp Rz Rx nxz.symm Ue, kp Ry Rx nxy.symm Ud]; exact c1
  have fy : wordsVal f.mem base K.R.y K.M.n = ln base b.mem 1 % p := by
    rw [kOf Ry nyd, kp Rz Ry nyz.symm Ue]; exact d1
  have fz : wordsVal f.mem base K.R.z K.M.n = ln base b.mem 2 % p := by
    rw [kOf Rz nzd]; exact e1
  have Ff := Fe.next kf (by decide) Of.unch (fun w hw => by
    rw [h6] at hw; exact w1 (x := K.D.y) (by simp) w (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hw))))
  have pl (n : Nat) : n % p < Cv.p := Nat.mod_lt _ hp0
  have val {x n : Nat} {t : State} (hx : wordsVal t.mem base x K.M.n = n % p) (hy : wordsVal t.mem base K.D.y K.M.n = 2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) :
      tmv Cv K.M.n base t x * tmv Cv K.M.n base t K.D.y = (2 * Fin.ofNat p n : Fin p) := by
    unfold tmv
    rw [hx, hy, toM_in hp]
    exact congrArg (fun z : Fin p => 2 * z) (ofNat_mod n)
  have mc : (∀ r ∈ Mont.X86_64.clob K.M.n, r ∈ powClob 6) ∧ .rdi ∉ Mont.X86_64.clob K.M.n := by rw [h6]; decide
  rw [fprogB_cons_iff]
  refine WP.mono (sMul_ok hL hp Ff.scr (hm Ff) (other_mem Rx) (other_mem Dy) (by rw [fx]; exact pl _) (by rw [f1]; exact h2lt)) fun g ⟨kg, Ug, vg, lg⟩ => ?_
  have Fg := Ff.next kg mc Ug (w1 (by simp))
  rw [fprogB_cons_iff]
  refine WP.mono (sMul_ok hL hp Fg.scr (hm Fg) (other_mem Ry) (other_mem Dy) (by rw [kp Rx Ry nxy Ug, fy]; exact pl _)
    (by rw [kp Rx Dy nxd Ug, f1]; exact h2lt)) fun i ⟨ki, Ui, vi, li⟩ => ?_
  have Fi := Fg.next ki mc Ui (w1 (by simp))
  rw [fprogB_single]
  refine WP.mono (sMul_ok hL hp Fi.scr (hm Fi) (other_mem Rz) (other_mem Dy) (by rw [kp Ry Rz nyz Ui, kp Rx Rz nxz Ug, fz]; exact pl _)
    (by rw [kp Ry Dy nyd Ui, kp Rx Dy nxd Ug, f1]; exact h2lt)) fun t ⟨kt, Ut, vt, lt⟩ => ?_
  have Ft := Fi.next kt mc Ut (w1 (by simp))
  have ex : tmv Cv K.M.n base t K.R.x = (2 * Fin.ofNat p (ln base b.mem 0) : Fin p) :=
    (tmv_congr ((kp Rz Rx nxz.symm Ut).trans (kp Ry Rx nxy.symm Ui))).trans (vg.trans (val fx f1))
  have ey : tmv Cv K.M.n base t K.R.y = (2 * Fin.ofNat p (ln base b.mem 1) : Fin p) :=
    (tmv_congr (kp Rz Ry nyz.symm Ut)).trans (vi.trans (val ((kp Rx Ry nxy Ug).trans fy) ((kp Rx Dy nxd Ug).trans f1)))
  have ez : tmv Cv K.M.n base t K.R.z = (2 * Fin.ofNat p (ln base b.mem 2) : Fin p) :=
    vt.trans (val ((kp Ry Rz nyz Ui).trans ((kp Rx Rz nxz Ug).trans fz)) ((kp Ry Dy nyd Ui).trans ((kp Rx Dy nxd Ug).trans f1)))
  refine ⟨Ft, hm Ft, fun x hx => ?_, ex.trans (by rw [ax]; grind -lia), ey.trans (by rw [ay]; grind -lia), ez.trans (by rw [az])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [kp Rz Rx nxz.symm Ut, kp Ry Rx nxy.symm Ui]; exact lg
  · rw [kp Rz Ry nyz.symm Ut]; exact li
  · exact lt

theorem outR_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size A) (hV : VV V A) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (h : VInv K base size V P k s₀ 0 s A) :
    WP isa (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) A).inline s fun t => Scr t base size ∧ ModOkW K.M size Cv.p t.mem base ∧ KeepRegs (powClob 6) s₀ t ∧
      Unch base (jwW K ++ V) s₀.mem t.mem ∧ wordsVal t.mem base K.zero K.M.n = 0 ∧ (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < Cv.p) ∧
      (KIn k → InvJ Cv (tmv Cv K.M.n base t K.R.x) (tmv Cv K.M.n base t K.R.y) (tmv Cv K.M.n base t K.R.z) (mul k P)) := by
  obtain ⟨X, Y, Z, hX, hQ⟩ := h.acc
  have hJ := hL.lay
  have h6 := hL.n6
  refine WP.mono (outR_core hL hp h.fr.scr h.fr.mod h.fr.kok h.ptr (holds_le hX (by decide) fun _ _ => rfl)) fun t ⟨F, M, l, ex, ey, ez⟩ => ?_
  have Ft := h.fr.toVPr.next hL hV F.unch F.keep fun w hw => by
    have e : 48 = 8 * K.M.n := by rw [h6]
    rcases List.mem_append.1 hw with hw | hw
    swap
    · exact Or.inr (Or.inr hw)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr (Or.inl (by decide)) | exact e ▸ Or.inl tmp_loopW | exact e ▸ Or.inl (other_loopW (by jw_mem))
  refine ⟨F.scr, M, Ft.keep, Ft.unch, Ft.fix.zero, l, fun hv => ?_⟩
  have := InvJ2 hC h2 (hQ hv)
  rw [OddWin.oS_zero hv.1 (by have := hJ.J; omega)] at this
  rw [ex, ey, ez]
  exact this

/-! ## The method -/

/-- `[k]P` into `R`, in projective coordinates, for an odd `k` between `2 n` and `3 n`. -/
theorem vwindow_ok {K : JacWinCfg} {size : Nat} {V IW : List (Nat × Nat)} (hL : VLay K size A) (hV : VW K V IW A) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n)))
    (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv)
    (h2 : (2 : Fe Cv) ≠ 0) (hpn : Cv.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < Cv.p) (hone : toM Cv.p (2 ^ (64 * K.M.n)) K.one = 1)
    {inv : Prog isa} {ri : Nat} (hri : ri < Cv.p) (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1)
    {P : Point Cv} (hP : onCurve Cv P = true) {k : Nat} (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) {base : Addr} (hI : InvSpecJ K Cv base size inv IW) {s : State}
    (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) (hF : JacWinFixedO K Cv base s P k) :
    WP isa (vwindow K inv (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) ri A).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (jwW K ++ V) s.mem s'.mem ∧ ModOkW K.M size Cv.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < Cv.p) ∧
      (KIn k → Rep Cv (tmv Cv K.M.n base s' K.R.x) (tmv Cv K.M.n base s' K.R.y) (tmv Cv K.M.n base s' K.R.z) (mul k P)) := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hn := hs.nowrap
  have hJ4 := hJ.J
  have hP0 := hF.ne_infinity hC
  rw [vwindow]
  simp only [Code.inline]
  refine WP.seq (WP.mono (vtab_ok hL hV hp hC hO hM3 hP hP0 hI (n := 15) (by decide) (by decide) hri hri' hs hM hF.toJacWinPt)
    fun b ⟨sb, Mb, kb, Ub, kkb, Tb⟩ => ?_)
  have Fb : JacWinFixedO K Cv base b P k := fixedO_unch hJ hF Ub hn (fun x hx w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.ro_w hx w h
      · rw [h6]; exact hV.ro x hx w h)
    (fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.bits_w w h
      · exact hV.bits w h)
  have pr : VFr K base size V P k s b A := ⟨⟨sb, Mb, Fb, fun i h1 h16 => by
    have e0 : entS K i 0 = K.tbl + 240 * (i - 1) := by unfold entS jg; rw [h6]; omega
    have e1 : entS K i 1 = K.tbl + 240 * (i - 1) + 48 := by unfold entS jg; rw [h6]; omega
    rw [e0, e1]; exact Tb i h1 h16, kb, Ub⟩, kkb⟩
  refine WP.seq (WP.mono (first_ok hL hV.v hkJ pr) fun c hc => ?_)
  refine WP.seq (WP.mono (countLoop_ok (Q := fun t => VInv K base size V P k s 0 t A)
    (Inv := fun j t => VInv K base size V P k s j t A) (n := K.J - 1)
    (fun j t h1 hj hi => vstep_ok hL hV.v hC hM3 hO h2 hP hP0 (Nat.lt_trans hone_lt hpn) h1 (by omega) hi) (fun _ h => h) (by omega) hc) fun d hd => ?_)
  refine WP.seq (WP.mono (outR_ok hL hV.v hp hC h2 hd) fun e ⟨se, Me, ke, Ue, ez, el, eI⟩ => ?_)
  refine WP.mono (joutO_ok hJ hp hC hpn hone_lt hone (JFrame.refl se Me) ez el) fun t ⟨Ft, tl, tR⟩ => ?_
  refine ⟨by rw [h6]; have := Ft.keep; rw [h6] at this; exact ke.trans this, (Ue.trans Ft.unch).mono fun w hw => ?_, Ft.mod, tl, fun hk => tR _ (eI hk)⟩
  simp only [List.mem_append] at hw ⊢
  rcases hw with h | h
  · exact h
  · exact Or.inl h

end VG.Proof.Fe48.X86_64.P384
