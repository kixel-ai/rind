module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Wide
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the comb
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (Rd EntOk Sep RhoL RhoM pX eR En sX SumOk WideOk)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

attribute [local irreducible] VG.Spec.P384.p

/-- `R⁻¹`. -/
def rho : Fin p := Fin.ofNat p rInv

/-- The layout of the working space (`Wide.lean`), and the checks of the code in it. -/
def geo : Wide.Geo := ⟨2240, 1056, 4160, 3296⟩
theorem mok : MaddOk par0 p 8 [(3264, 32)] 102 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

theorem wok : WideOk par0 p 8 [(3264, 32)] geo 102 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) where
  ok := by constructor <;> decide
  madd := mok
  ctx hl hs h10 hk := ctxG_ok (A := .ifma) hs (by omega) h10 hk (by decide) (fun _ h => absurd h List.not_mem_nil)
  m1 := by kernel_rfl
  m2 := by kernel_rfl
  m3 := by kernel_rfl
  m4 := by kernel_rfl
  mz := by kernel_rfl
  q := by decide
  l := by decide

theorem sok : SumOk par0 8 102 [(3264, 32)] geo where
  pz := by rfl
  nar := by kernel_rfl
  ld := by decide +kernel
  le := by decide +kernel
  a := by decide +kernel
  b := by decide +kernel
theorem stok : Wide.StartOk par0 8 102 [(3264, 32)] geo where
  n1 := by kernel_rfl
  n2 := by kernel_rfl
  c1 := by decide +kernel
  l1 := by decide +kernel
  c2 := by decide +kernel
  l2 := by decide +kernel
  mul := by decide +kernel


section
variable {base : Addr}

/-- A part of the entry that the low bit chooses. -/
theorem sel1_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 32) (hd : s.gpr .rdx = base + BitVec.ofNat 64 3776) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(3648 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (3648 + c + 8 * k) = word s.mem base (3776 + (e % 2 * 96 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 3648 + c) (e := e) (A := base + BitVec.ofNat 64 3776) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 1) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 2) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 6144) (hT : Far base T 6144) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(3648, 96), (3776, 192)] s.mem t.mem ∧
      ∀ i < 12, word t.mem base (3648 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rows_ok (a := 1) (c := 3) (d := 3776) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 3776 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E2).signExtend 64 = BitVec.ofNat 64 3776 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 6 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hu (c := 32) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hv (c := 0) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨(((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine (((um ▸ ut).trans uv).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 12) : word u.mem base (3776 + (e % 2 * 96 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
      rw [um, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 24) : word v.mem base (3776 + 8 * m) = word u.mem base (3776 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega]
    by_cases h : i < 8
    · have := wx i h
      rw [Nat.add_zero, Nat.add_zero, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, kv _ (by omega)] at this
      exact this
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      have := wv (i - 4) (by omega)
      rw [show 3648 + 32 + 8 * (i - 4) = 3648 + 8 * i by omega, show e % 2 * 96 + 32 + 8 * (i - 4) = 8 * (e % 2 * 12 + i) by omega] at this
      exact this
end

section
variable {base : Addr}

/-- The digit's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have e : (BitVec.ofNat 64 j).toNat * (BitVec.setWidth 64 (6144 : BitVec 32)).toNat = 6144 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of table `j` is `xy j e`. -/
structure Tab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_COMB" = T
  rd : InRegions (s.rd ++ s.wr) T 337920
  far : Far base T 337920
  val : ∀ j < 55, ∀ e < 64, xy j e = (Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e) 6) * rho, Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e + 48) 6) * rho)

theorem Tab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : Tab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 337920) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem Tab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : Tab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    (hs : t.syms = s.syms) : Tab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KOk base s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem CR.next {rs : List Reg} {s t : State} (h : CR base s) (k : KeepRegs rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : CR base t :=
  ⟨h.scr.of_keepRegs k hr.1, h.kok.unch hU hW, (k.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctx0_ok h.scr (by decide) h.r10 h.kok

theorem cr_iff {s : State} : CR base s ↔ Rd par0 geo base s := ⟨fun h => ⟨⟨h.scr, h.r10⟩, fun i hi => h.kok i hi⟩, fun h => ⟨h.scr, fun i hi => h.k i hi, h.r10⟩⟩

/-- What an entry writes. -/
def eW : List (Nat × Nat) := [(3648, 96), (3776, 192)]

/-- What making an entry needs. -/
structure Ent (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (K : Nat) (s : State) : Prop where
  tab : Tab base T xy s
  dg : wordsVal s.mem base 3968 8 = 2 ^ 64 * K

/-- The vector of the entry at `rdx`. -/
theorem entry_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) {j e : Nat} {m : Mem} {T : Addr}
    (tv : xy j e = (Fin.ofNat p (wordsVal m T (6144 * j + 96 * e) 6) * rho, Fin.ofNat p (wordsVal m T (6144 * j + 96 * e + 48) 6) * rho))
    (hw : ∀ i < 12, word s.mem (s.gpr .rdx) (8 * i) = word m T (6144 * j + 96 * e + 8 * i)) {b : Bool} (h9 : s.gpr .r9 = sg b)
    (hr : ∀ o, o + 8 ≤ 96 → InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 o) 8) : WP isa (.block limbsV) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      ∃ x y, Holds 0 8 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * rho = (xy j e).1 ∧ y * rho = sgn b (xy j e).2 := by
  have wv (o : Nat) (ho : o = 0 ∨ o = 6) : wordsVal s.mem (s.gpr .rdx) (8 * o) 6 = wordsVal m T (6144 * j + 96 * e + 8 * o) 6 :=
    words_eq 6 _ _ fun i hi => by
      have := hw (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have w0 : wordsVal s.mem (s.gpr .rdx) 0 6 = _ := wv 0 (Or.inl rfl)
  have w1 : wordsVal s.mem (s.gpr .rdx) 48 6 = _ := wv 6 (Or.inr rfl)
  refine WP.mono (limbsV_ok1 hc.scr (by decide) hc.r10 hc.kok h9 hr) fun t ⟨f, H⟩ => ?_
  have H := limbs_hold H
  rw [w0, w1] at H
  refine ⟨f, _, _, fun i hi => ?_, by rw [tv], by rw [sgn_mul, tv]⟩
  have hi : i < 2 := hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact H 0 (by decide)
  · exact H 1 (by decide)

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} {s : State} (hc : CR base s) (hI : Ent base T xy K s) {j : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa Impl.Fe48.X86_64.P384.Comb.point.inline s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ t.gpr .r12 = sg (decide (bmag 7 K j = 0)) ∧
      ∃ x y, Holds 0 8 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En (C := Cv) xy rho K j x y := by
  have hs := hc.scr
  have hT := hI.tab
  have nw := hs.nowrap
  have he := ei_lt K j
  have e0 : Impl.Fe48.X86_64.P384.Comb.point.inline = .seq (.block (booth KD ++ index ++ table)) (.seq select
    (.block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (booth_ok hs (N := 8) (by decide) (by omega) (by omega) hb hI.dg) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (index_ok (bmag_le (by decide) K j) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs eR s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) (by omega))
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 3648 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 3648 := by decide
    xrun [i1]
  rw [WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : KeepRegs eR s f := (k0.trans (kd.mono (by decide))).trans (kf.mono (by decide))
  have u1 : Unch base eW s.mem f.mem := by rw [fm, ← m0]; exact ud
  have hf := hc.next k1 (by decide) u1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 3648 := by rw [fd, hd.rdi]
  refine WP.mono (entry_ok hf (hT.val j hj _ he) (fun i hi => ?_) (b := decide (bcar 7 K (j + 1) = 1)) ?_ fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, x, y, H, hx, hy⟩ => ?_
  · have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  · rw [kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  · exact ⟨⟨fun r hr => by rw [gg]; exact k1.gpr r hr, gr.trans k1.rd, gw.trans k1.wr⟩, by rw [gm]; exact u1, by rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12, x, y, H, hx, hy⟩

theorem ent_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} : EntOk (C := Cv) par0 8 geo base Impl.Fe48.X86_64.P384.Comb.point.inline eW (Ent base T xy K) (2 * 27 + 1) K rho xy where
  run _ _ hj r hI hb := point_ok (cr_iff.2 r) hI hj hb
  keep s t h k hU hs := ⟨h.tab.next k hU (by decide) hs, (hU.wordsVal (by decide) (by omega)).trans h.dg⟩
  sep := by unfold Wide.Sep; decide

/-- The first table's second entry, negated. -/
def two : List Instr :=
  ([.leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.imm 96), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++ limbsV

theorem two_ok {xy : Nat → Nat → Fin p × Fin p} {K : Nat} {s : State} (hc : CR base s) (hI : Ent base T xy K s) : WP isa (.block two) s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧
    ∃ x y, Holds 0 8 t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * rho = (xy 0 1).1 ∧ y * rho = -(xy 0 1).2 := by
  have hT := hI.tab
  have h1 : WP isa (.block [.leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.imm 96), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)]) s fun t =>
      (t.gpr .rdx = s.syms "VG_P384_COMB" + BitVec.ofNat 64 96 ∧ t.gpr .r9 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.rdx, .r9] s t := by
    refine wpk _ ?_ rfl
    have i1 : (96 : BitVec 32).signExtend 64 = BitVec.ofNat 64 96 := by decide
    xrun [i1]
  unfold two
  rw [WP.block_append_iff]
  refine WP.mono h1 fun a ⟨⟨ad, a9, am⟩, ka⟩ => ?_
  have ha := hc.next ka (by decide) (W := []) (by rw [am]; exact Unch.refl _ _ _) (by simp)
  rw [hT.sym] at ad
  refine WP.mono (entry_ok ha (j := 0) (e := 1) (hT.val 0 (by decide) 1 (by decide)) (fun i hi => ?_) a9 fun o ho => ?_) fun t ⟨⟨tg, tm, tr, tw⟩, x, y, H, hx, hy⟩ =>
      ⟨⟨fun r hr => by rw [tg]; exact (ka.mono (by decide)).gpr r hr, tr.trans ka.rd, tw.trans ka.wr⟩, by rw [tm, am]; exact Unch.refl _ _ _, x, y, H, hx, hy⟩
  · rw [ad, am, Mont.word, off, Offset.add_add]
  · rw [ad, Offset.add_add, ka.rd, ka.wr]; exact sub_in hT.rd (by omega)
end

section
variable {base T : Addr}

/-- `R⁻¹` in limbs. -/
def riL (i : Nat) : Nat := rInv / 2 ^ (48 * i) % 2 ^ 48

theorem ri_l : RhoL p 8 rho riL := ⟨fun _ _ => Nat.mod_lt _ (by decide), by
  exact (congrArg (ofI p) (sum_limbs (V := rInv) (by decide +kernel) _ fun i _ => rfl)).trans (ofI_natCast _)⟩

theorem ri_of {m : Mem} (h : wordsVal m base 4096 8 = limbWords rInv) : RhoM 8 4096 riL base m := fun i hi => by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 4096) hi, BitVec.toNat_ofNat]
  refine (congrArg (· / 2 ^ (64 * i) % 2 ^ 64) h).trans ?_
  exact (by decide +kernel : ∀ i < 8, limbWords rInv / 2 ^ (64 * i) % 2 ^ 64 = rInv / 2 ^ (48 * i) % 2 ^ 48 % 2 ^ 64) i hi

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1024, 48), (3296, 240), (3968, 64), (4096, 64)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax]) s fun t =>
    (Mont.word t.mem base 3968 = 0 ∧ Mont.word t.mem base 4024 = 0 ∧ Unch base [(3968, 64)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 3968 := ea_sc t _
  have e' (t : State) : t.ea (sc (KD + 56)) = t.gpr .rdi + BitVec.ofNat 64 4024 := ea_sc t _
  have w := in_wr hs (d := 3968) (n := 8) (by decide) (by decide)
  have w' := in_wr hs (d := 4024) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, e', hdi, w, w']
  have u1 := (writeW_outside s.mem base (d := 3968) (0 : BitVec 64) (by omega)).unch
  have u2 := (writeW_outside (s.mem.writeW (base + BitVec.ofNat 64 3968) (0 : BitVec 64)) base (d := 4024) (0 : BitVec 64) (by omega)).unch
  exact ⟨(u2.word (by decide) (by omega)).trans (word_writeW_self ..), word_writeW_self .., (u1.trans u2).cover (by decide)⟩

theorem rbx0_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem top_zero {m : Mem} {d k : Nat} (h : Mont.word m base (d + 8 * k) = 0) : wordsVal m base d (k + 1) = wordsVal m base d k := by
  rw [wordsVal_succ_top, h]
  exact Nat.add_zero _

theorem n_lt : Cv.n + 2 < 2 ^ (64 * 6) := by decide +kernel

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P384.Comb.init) s fun t => CR base t ∧ RhoM 8 4096 riL base t.mem ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ K, wordsVal t.mem base 3968 8 = 2 ^ 64 * K ∧ (0 < wordsVal s.mem base 1552 6 → wordsVal s.mem base 1552 6 < Cv.n → ∃ k', Od Cv.n (wordsVal s.mem base 1552 6) k' ∧ K = k' + 2) := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P384.Comb.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, az', Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 6 ha (o := 3976) (a := 1552) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 6) (nv := Cv.n) (k := 3976) (t := 1024) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 6) (o := 1024) (x := 2) (by decide) (by decide +kernel)) fun h ⟨hv, kh, Oh⟩ => ?_
  have hh := hc.of_keepRegs kh (by decide)
  have Uh := Oh.unch
  rw [WP.block_append_iff]
  refine WP.mono (chainWAdd_ok 6 (op := .add) (c := false) (t := 3976) (a := 3976) (b := 1024) hh (Or.inl ⟨rfl, rfl⟩) (Or.inl (by decide)) (by decide) (by decide) (by decide) (Or.inl rfl)
    (by unfold Near; decide)) fun l ⟨c', _, lv, kl, Ol⟩ => ?_
  have hl := hh.of_keepRegs kl (by decide)
  have Ul := Ol.unch
  rw [hv, Uh.wordsVal (by decide) (by omega), cv, Bool.toNat_false, Nat.add_zero] at lv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hl (n := 8) (o := 4096) (x := limbWords rInv) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hl.of_keepRegs kg (by decide)
  have Ug := Og.unch
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 30) (o := 3296) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hg.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine ptr_ok d _ _ fun f f10 fm kf _ => ?_
  refine WP.mono (rbx0_ok f) fun e ⟨⟨eb, em'⟩, ke⟩ => ?_
  have em : e.mem = d.mem := em'.trans fm
  have Ugd := Ug.trans Ud
  have Uhl := Uh.trans Ul
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans ((kh.mono (by decide)).trans (kl.mono (by decide))))).trans
    (((kg.mono (by decide)).trans (kd.mono (by decide))).trans ((kf.mono (by decide)).trans (ke.mono (by decide))))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kok_of dv, by rw [ke.gpr _ (by decide), f10, hd.rdi]⟩, ?_, eb, K, ?_, wordsVal l.mem base 3976 6, ?_, fun h0 h1 =>
    ⟨if wordsVal s.mem base 1552 6 % 2 = 1 then wordsVal s.mem base 1552 6 else tv, ?_⟩⟩
  · rw [em]; exact ri_of ((Ud.wordsVal (by decide) (by omega)).trans gv)
  · rw [em]; exact ((Ua.trans Ob.unch).trans ((Uc.trans Uhl).trans Ugd)).cover (by decide)
  · have z : Mont.word e.mem base 3968 = 0 := by rw [em, Ugd.word (by decide) (by omega), Uhl.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    have z' : Mont.word e.mem base 4024 = 0 := by rw [em, Ugd.word (by decide) (by omega), Uhl.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az'
    rw [top_zero (k := 7) z', wordsVal, z, em, Ugd.wordsVal (by decide) (by omega)]
    exact Nat.zero_add _
  · have O : Od Cv.n (wordsVal s.mem base 1552 6) (if wordsVal s.mem base 1552 6 % 2 = 1 then wordsVal s.mem base 1552 6 else tv) := by
      unfold Od
      split
      · rfl
      · rcases he with he | he <;> omega
    refine ⟨O, ?_⟩
    have V := (O.odd (by decide) ⟨h0, h1⟩).2
    have n2 := n_lt
    have := wordsVal_lt l.mem base 3976 6
    rcases (by cases c' <;> simp : c'.toNat = 0 ∨ c'.toNat = 1) with h | h <;> rw [h] at lv <;> omega
end

section
variable {base T : Addr}

/-- Where the modulus and its products' own space are. -/
structure MP (M : Impl.Mont.Mod) : Prop where
  n : M.n = 6
  mo : M.mo = 64
  tmp : M.tmp = 4048

/-- The element that the number at `x` is in Montgomery's form. -/
def tm (base : Addr) (m : Mem) (x : Nat) : Fin p := toM p (2 ^ (64 * 6)) (wordsVal m base x 6)

theorem unitP (k : Nat) : UnitMod p (2 ^ k) := unitMod_pow_two (by decide +kernel) k
theorem unitR : UnitMod p (2 ^ (64 * 6)) := by apply unitP

theorem rho_mul {R : Nat} (hR : UnitMod p R) (h : rInv * R % p = 1 % p) (x : Nat) : toM p R x = Fin.ofNat p x * rho := (toM_of (ofNat_rinv hR h) x).symm

theorem tm_rho (m : Mem) (x : Nat) : tm base m x = Fin.ofNat p (wordsVal m base x 6) * rho := by
  have hR := unitR
  have h : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
  unfold tm
  generalize 2 ^ (64 * 6) = R at hR h ⊢
  exact rho_mul hR h _

theorem mul_dx {R c : Nat} (hR : UnitMod p R) (hc : c = R * R % p) (v : Nat) : toM p R v * toM p R c = Fin.ofNat p v := by
  subst hc
  have h1 := toM_mont hR (x := R)
  have h2 := mul_rinv hR
  rw [h1]
  unfold toM
  grind

theorem r2 : ∃ c, c = 2 ^ 768 % p ∧ c < p ∧ ∀ v, toM p (2 ^ (64 * 6)) v * toM p (2 ^ (64 * 6)) c = Fin.ofNat p v := by
  have hR := unitR
  have h : 2 ^ 768 % p = 2 ^ (64 * 6) * 2 ^ (64 * 6) % p := by decide +kernel
  have hl : 2 ^ 768 % p < p := by decide +kernel
  revert h hl
  generalize 2 ^ 768 % p = c
  generalize 2 ^ (64 * 6) = R at hR ⊢
  exact fun h hl => ⟨c, rfl, hl, mul_dx hR h⟩

theorem slots6 {M : Impl.Mont.Mod} (h : MP M) : Lay M 8192 (· ∈ [736, 784, 832, 880]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.n]; decide
  · rw [h.n]; exact fun x y hx hy => (by decide : ∀ x ∈ [736, 784, 832, 880], ∀ y ∈ [736, 784, 832, 880], x ≠ y → x + 8 * 6 ≤ y ∨ y + 8 * 6 ≤ x) x hx y hy
  · rw [h.n, h.mo]; decide
  · rw [h.n, h.tmp]; decide

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(736, 192), (2240, 1056), (4048, 48)]

/-- A lane of the last product into words. -/
theorem lane_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 oW s t) (hM : ModOkW M 8192 p s.mem base) {l o : Nat} (hl : l < 4) (ho : o = 736 ∨ o = 784 ∨ o = 832)
    (hb : ln base t.mem l < 2 * p) : WP isa (.block (pack M l o)) t fun u => wordsVal u.mem base o 6 = ln base t.mem l % p ∧ Fr base 8192 oW s u ∧
      Unch base [(o, 48), (4048, 48)] t.mem u.mem := by
  have hM' := hM.unch F.unch (by rw [h.n, h.mo]; decide) F.scr.nowrap
  refine WP.mono (pack_ok (m := p) F.scr (by decide) h.n hM' (by rw [h.tmp]; decide) hl (by omega) (by omega) (by rw [h.mo]; omega) hb) fun u ⟨v, k, U⟩ => ?_
  rw [h.tmp] at U
  refine ⟨v, F.next k (by decide) U fun w hw => ?_, U⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(736, 192), by simp [oW], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(4048, 48), by simp [oW], by decide, by decide⟩

theorem ops1 (E : Nat → Fin p) : runOps [.mul 832 832 880] E 736 = E 736 ∧ runOps [.mul 832 832 880] E 784 = E 784 ∧ runOps [.mul 832 832 880] E 832 = E 832 * E 880 :=
  ⟨rfl, rfl, rfl⟩

theorem toR_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {x : Nat → Fin p} (hH : Holds 0 8 s one4 x) :
    WP isa (toR M).inline s fun t => Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = x 0 * rho ∧ tm base t.mem 784 = x 1 * rho ∧ tm base t.mem 832 = x 2 := by
  have e0 : (toR M).inline = .seq (.block ((carI ++ save Impl.Fe48.X86_64.ST) ++ (([.vop .vzeroupper] : List Instr) ++ (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 832 832 880]).inline := by
    simp only [toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  have Cs : Ctx par s := hc.ctx.zs (by decide) (by decide)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ln_ok Cs hc.scr.rdi (by decide) hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 oW s a := (Fr.refl hc.scr).vs va (by simp [oW, xz])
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
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops1 _).1.trans q0), (V 784 (by decide)).2.trans ((ops1 _).2.1.trans q1), (V 832 (by decide)).2.trans ((ops1 _).2.2.trans ?_)⟩
  unfold tm
  rw [g2, f1, hm2, o, (ha 2 (by decide)).2]
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(736, 192), (1024, 48), (2240, 1056), (3296, 304), (3648, 96), (3776, 192), (3968, 64), (4048, 48), (4096, 64), (4160, 2112)]

/-- The sign of `Y`. -/
theorem sign_ok' {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hy : wordsVal s.mem base 784 6 < p) :
    WP isa (.block (Impl.Mont.X86_64.sub M S1 208 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 6 RY RY S1)) s fun t => Fr base 8192 [(784, 48), (1024, 48), (4048, 48)] s t ∧
      wordsVal t.mem base 784 6 < p ∧ tm base t.mem 784 = if wordsVal s.mem base 1552 6 % 2 = 1 then tm base s.mem 784 else - tm base s.mem 784 := by
  have hn := hs.nowrap
  have h6 := h.n
  have hp : 0 < p := Nat.zero_lt_of_lt hy
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := 1024) (a := 208) (b := 784) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6, h.tmp]; decide) (by rw [h6, h.tmp]; decide)
    (by rw [h6, h.tmp]; decide) (by rw [h6, h.mo]; decide) (by rw [h6, hz]; exact hp) (by rw [h6]; exact hy)) fun a ⟨ka, va⟩ => ?_
  rw [h6, hz] at va
  have Ua : Unch base [(1024, 48), (4048, 48)] s.mem a.mem := fun x hx => ka.mem x (by rw [h6]; exact hx (1024, 48) (by simp)) (by rw [h6, h.tmp]; exact hx (4048, 48) (by simp))
  have Ka : KeepRegs (clob 6) s a := ⟨fun r hr => ka.gpr r (by rw [h6]; exact hr), ka.rd, ka.wr⟩
  have ha := hs.of_keepRegs Ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok ha (x := 1552) (by decide)) fun b ⟨bx, kb⟩ => ?_
  have hb := ha.of_keeps kb (by decide)
  have bm : b.mem = a.mem := kb.2.1
  rw [Ua.word (by decide) (by omega)] at bx
  rw [show decide ((Mont.word s.mem base 1552).toNat % 2 = 0) = decide (wordsVal s.mem base 1552 6 % 2 = 0) by rw [← wordsVal_mod_two _ _ _ 6 (by decide)]] at bx
  refine WP.mono (VG.Proof.Weierstrass.X86_64.sel_ok (decide (wordsVal s.mem base 1552 6 % 2 = 0)) 6 hb bx (o := 784) (a := 784) (b := 1024) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ?_
  rw [bm, va, Ua.wordsVal (d := 784) (by decide) (by omega)] at tv
  refine ⟨((((Fr.refl hs).next (Ka.mono (by decide)) (rs := invClob 9 |>.erase .rdi) (by decide) Ua (by simp)).regs (Keeps.regs kb) (by decide) bm).next kt (by decide) Ot.unch (by simp)), ?_, ?_⟩
  · rw [tv]; split
    · exact Nat.mod_lt _ hp
    · exact hy
  · unfold tm
    rw [tv]
    by_cases h1 : wordsVal s.mem base 1552 6 % 2 = 1
    · rw [decide_eq_false (by omega), ite_eq_left h1]; rfl
    · rw [decide_eq_true (by omega), ite_eq_right h1]
      show toM p _ ((0 + p - _) % p) = _
      rw [toM_sub (by omega), toM_zero]
      exact z_sub _

theorem rho9 : rho * (rho * rho * rho * rho * (rho * rho * rho * rho)) ≠ 0 := by decide +kernel

theorem mulr9 (r a : Fin p) : r * r * r * r * (r * r * r * r) * a * r = r * (r * r * r * r * (r * r * r * r)) * a := by grind -lia

theorem two27 : Two Cv.n 27 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ (64 * 6) → Hyp Cv 55 (2 ^ (64 * 6)) xy k') {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq (.block Impl.Fe48.X86_64.P384.Comb.init) (.seq (.seq point.inline (.block (saveH 8 WIDE Impl.Fe48.X86_64.ST 0 ++ two ++ saveH 8 WIDE Impl.Fe48.X86_64.ST 1 ++
      ([.alu .add .rbx (.imm 1)] : List Instr)))) (.seq (.seq (pair 8 WIDE 27 point.inline) (.seq (.block (start1 8 WIDE ++ rhoZ 8 4096)) (.seq (.block (car2Z ++ mulZ)) (.block (rhoZ 8 4096 ++ start2 8 WIDE)))))
      (.seq (.loop (stepD 8 WIDE 27 point mul8).inline .ne) (.seq (sum 8 SLOTS mul4 WIDE 4096).inline (.seq (toR M).inline
        (.block (Impl.Mont.X86_64.sub M S1 208 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 6 RY RY S1))))))) := by
    rw [show saveH 8 WIDE Impl.Fe48.X86_64.ST 0 ++ two = saveH 8 WIDE Impl.Fe48.X86_64.ST 0 ++
      ([.leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.imm 96), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++ limbsV from (List.append_assoc ..).symm]
    rfl
  have nw := hs.nowrap
  rw [e0]
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, Ra, ab, ka, Ua, K, dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  obtain ⟨k', hk'⟩ : ∃ k', 0 < k ∧ k < Cv.n → Od Cv.n k k' ∧ K = k' + 2 := by
    by_cases v : 0 < k ∧ k < Cv.n
    · obtain ⟨k', h⟩ := hk' v.1 v.2; exact ⟨k', fun _ => h⟩
    · exact ⟨0, fun h => absurd h v⟩
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp2 Cv 27 (2 ^ (64 * 6)) xy k' := by
    have V := (hk' v).1.odd two27.odd v
    have := n_lt
    exact ⟨H (k' + 2) (by omega) (by omega), two27, V.2⟩
  have hd : Wide.Dr 8 4096 geo := by constructor <;> decide
  refine Wide.all_ok wok sok (by decide) (mul8 := mul8) (mul4 := mul4) rfl rfl ri_l hd (by decide) (ent_ok (T := T) (xy := xy) (K := K)) (by decide) HV (fun v => (hk' v).2) (fun v => by
      have := ((hk' v).1.odd two27.odd v).1; omega) (fun s r hI => two_ok (cr_iff.2 r) hI)
    (fun s x y x' y' r hr h1 h2 => Wide.startM_ok wok stok rfl (by decide) hd ri_l r hr h1 h2) (cr_iff.1 ra) ⟨Ta, dk⟩ Ra ab fun d A kd Ud HA hA => ?_
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Ud).cover (by decide)
  have kad : KeepRegs (powClob 6) s d := (ka.mono (by decide)).trans (kd.mono (by decide))
  have v (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal d.mem base o 6 = wordsVal s.mem base o 6 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (toR_ok h (ra.next kd (by decide) Ud (by decide)) (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA) fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)
  have w (o : Nat) (ho : o = 208 ∨ o = 1552) : wordsVal e.mem base o 6 = wordsVal s.mem base o 6 := (Fe.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (sign_ok' h Fe.scr Me ((w 208 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 1552 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 736 ∨ o = 832) : wordsVal t.mem base o 6 = wordsVal e.mem base o 6 := Ft.unch.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 736 ∨ o = 832) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_, fun h0 h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
  · exact (HV ⟨h0, h1⟩).res_rep rho9 h0 h1 (hk' ⟨h0, h1⟩).1 (hA ⟨h0, h1⟩) ((te _ (by simp)).trans (ex.trans (mulr9 _ _))) (ey.trans (mulr9 _ _))
      ((te _ (by simp)).trans ez) ty
end

end VG.Proof.Fe48.X86_64.P384.Comb
