module

public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem

/-!
# Multiples of the generator in vectors, on x86-64 with AVX512_IFMA: what P-384 and P-521 share

The comb's addition, the selection of an entry and the digits' sums (`Impl/Fe48/X86_64/Comb.lean`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-! ## The addition -/

section
/-- The accumulator's elements `[ZZ, ZZZ, Y, X]`, `R` and `P`, and an entry. -/
def cK (n q : Nat) : List Ent := [⟨q + n, 0, 1⟩, ⟨q + n, 1, 1⟩, ⟨q + n, 2, 2⟩, ⟨q + n, 3, 4⟩, ⟨q + 2 * n, 2, 3⟩, ⟨q + 2 * n, 3, 5⟩, ⟨q, 0, 1⟩, ⟨q, 1, 1⟩]

def t1 (i : Nat) : List Tm := [⟨i, 1, false⟩]
def a1O (n q : Nat) : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 5⟩, ⟨n, 0, t1 6⟩, ⟨n, 1, t1 7⟩, ⟨n, 2, t1 4⟩, ⟨n, 3, t1 5⟩,
  ⟨q + n, 0, t1 0⟩, ⟨q + n, 1, t1 1⟩, ⟨q + n, 2, t1 2⟩, ⟨q + n, 3, t1 3⟩, ⟨q + 2 * n, 2, t1 4⟩, ⟨q + 2 * n, 3, t1 5⟩]
def a2O (n q : Nat) : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 4⟩, ⟨0, 2, t1 7⟩, ⟨0, 3, t1 9⟩, ⟨n, 0, t1 3⟩, ⟨n, 1, t1 3⟩, ⟨n, 2, t1 3⟩, ⟨n, 3, t1 3⟩,
  ⟨q, 0, t1 0⟩, ⟨q, 1, t1 1⟩, ⟨q, 2, t1 2⟩, ⟨q + n, 0, t1 4⟩, ⟨q + n, 1, t1 5⟩, ⟨q + n, 2, t1 6⟩, ⟨q + n, 3, t1 7⟩, ⟨q + 2 * n, 2, t1 8⟩]
def a3O (n q : Nat) : List Out := [⟨0, 0, t1 8⟩, ⟨0, 1, t1 5⟩, ⟨0, 2, t1 11⟩, ⟨0, 3, t1 9⟩, ⟨n, 0, t1 3⟩, ⟨n, 1, t1 3⟩, ⟨n, 2, [⟨2, 3, false⟩, ⟨3, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨n, 3, t1 3⟩,
  ⟨q + 3 * n, 0, t1 0⟩, ⟨q + 3 * n, 1, t1 1⟩, ⟨q + 3 * n, 2, [⟨6, 1, false⟩, ⟨2, 2, true⟩, ⟨3, 1, true⟩]⟩, ⟨q, 0, t1 4⟩, ⟨q, 1, t1 5⟩, ⟨q + n, 0, t1 7⟩, ⟨q + n, 1, t1 8⟩, ⟨q + n, 2, t1 9⟩, ⟨q + n, 3, t1 10⟩]
def a4O (n q : Nat) (k : Bool) : List Out := (if k then [⟨q + n, 0, t1 9⟩, ⟨q + n, 1, t1 10⟩, ⟨q + n, 2, t1 11⟩, ⟨q + n, 3, t1 12⟩, ⟨q + 2 * n, 2, [⟨8, 1, false⟩, ⟨11, 1, true⟩]⟩, ⟨q + 2 * n, 3, [⟨7, 1, false⟩, ⟨12, 1, true⟩]⟩]
  else [⟨q + n, 0, t1 5⟩, ⟨q + n, 1, t1 0⟩, ⟨q + n, 2, [⟨2, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨q + n, 3, t1 6⟩, ⟨q + 2 * n, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨q + 2 * n, 3, [⟨4, 1, false⟩, ⟨6, 1, true⟩]⟩]) ++
  [⟨q, 0, t1 7⟩, ⟨q, 1, t1 8⟩]

def maB (n q base : Nat) : List Blk := [.lin (a1O n q) (madd1 n base), .mul, .lin (a2O n q) (madd2 n base), .mul, .lin (a3O n q) (madd3 n base), .mul]
def mK (n q : Nat) : List Ent := one4 ++ [⟨q + 3 * n, 0, 1⟩, ⟨q + 3 * n, 1, 1⟩, ⟨q + 3 * n, 2, 4⟩, ⟨q, 0, 1⟩, ⟨q, 1, 1⟩, ⟨q + n, 0, 1⟩, ⟨q + n, 1, 1⟩, ⟨q + n, 2, 2⟩, ⟨q + n, 3, 4⟩]

/-- The constants with the mask that keeps the accumulator. -/
def kPar (P : Par) (k : Bool) : Par := { P with cst := P.cst ++ List.replicate 4 (if k then 2 ^ 64 - 1 else 0) }

/-- The addition's blocks are right, for elements of `n` limbs and the entry's slot at `q`. -/
structure MaddOk (P : Par) (m n : Nat) (zs : List (Nat × Nat)) (q base : Nat) [NeZero m] (sq ml : List Instr) : Prop where
  fld : Prods P m n n zs sq ml
  len : P.cst.length = 30
  al : P.al = 0
  run : Run P n n zs (cK n q) (maB n q base) (mK n q)
  a4 : ∀ k, linChk (kPar P k) n (mK n q) (a4O n q k) (madd4 n base) = some ()
  le : ∀ k, LeK (outK (mK n q) (a4O n q k) (nn n)) (cK n q)
end

section
section
variable {m : Nat} [NeZero m]

/-- The elements for an accumulator, with `ZZ` and `ZZZ` times `ρ`: an entry's coordinates are then those of a point over `ρ`. -/
def cX (ρ : Fin m) (A : J3 m) (R P x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => A.Z * A.Z * ρ
  | 1 => A.Z * A.Z * A.Z * ρ
  | 2 => A.Y
  | 3 => A.X
  | 4 => R
  | 5 => P
  | 6 => x
  | _ => y

/-- The elements after an addition. -/
theorem maX (n q base : Nat) (ρ : Fin m) (A : J3 m) (R P x y : Fin m) (k : Bool) (B : J3 m) (hB : B = if k then A else A.next R P) : ∃ x' y', ∀ i < 8,
    outX (seqX (cX ρ A R P x y) (maB n q base)) (a4O n q k) i = cX ρ B (B.Z * B.Z * B.Z * (y * ρ) - B.Y) (B.Z * B.Z * (x * ρ) - B.X) x' y' i := by
  refine ⟨A.Z * A.Z * ρ * x, A.Z * A.Z * A.Z * ρ * y, fun i hi => ?_⟩
  subst hB
  obtain ⟨X, Y, Z⟩ := A
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  cases k <;> rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [maB, seqX, Blk.val, outX, a1O, a2O, a3O, a4O, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, cX, J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      Bool.false_eq_true, List.cons_append, List.nil_append,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia
end
variable {P : Par} {m n q base : Nat} {zs : List (Nat × Nat)} [NeZero m] {sq ml : List Instr}

theorem kPar_par {s : State} {k : Bool} (hl : P.cst.length = 30) (hc : Ctx (kPar P k) s) : Ctx P s :=
  have hk : (kPar P k).cst.length = 34 := by show (P.cst ++ _).length = 34; rw [List.length_append, hl]; rfl
  ⟨hc.win, hc.small, hc.rd, hc.sep, fun d hd => hc.crd d (by omega), fun d hd => hc.csep d (by omega), fun i hi => by
      refine (hc.cst i (by omega)).trans (congrArg _ ?_)
      show (P.cst ++ _).getD i 0 = P.cst.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi], hc.cb⟩

theorem a4_ok (h : MaddOk P m n zs q base sq ml) {s : State} {k : Bool} (hc : Ctx (kPar P k) s) {x y : Nat → Fin m} (hH : Holds 0 n s (mK n q) x)
    (hy : ∀ i < 8, outX x (a4O n q k) i = y i) : WP isa (.block (madd4 n base)) s fun t => Vs P s t ∧ Holds 0 n t (cK n q) y := by
  have ha : (kPar P k).al = 0 := h.al
  refine WP.mono (lin_ok (P := kPar P k) (x := x) (by rw [ha]; decide) hc (by rw [ha]; exact hH) (h.a4 k)) fun t ⟨⟨_, r⟩, h'⟩ => ?_
  rw [ha] at h'
  have v := r.vs hc.small
  exact ⟨⟨v.eq, v.mem⟩, holds_le h' (h.le k) hy⟩

/-- An addition of the point for which `R` and `P` are, or none; and the next one's `R` and `P`. -/
theorem madd_ok (h : MaddOk P m n zs q base sq ml) {mul4 : Prog isa} (hm : mul4.inline = .block (ml)) {ρ : Fin m} {s : State} {k : Bool}
    (hc : Ctx (kPar P k) s) {A : J3 m} {R P' x y : Fin m} (hH : Holds 0 n s (cK n q) (cX ρ A R P' x y)) {B : J3 m} (hB : B = if k then A else A.next R P') :
    WP isa (madd n base false mul4).inline s fun t => Vs P s t ∧
      ∃ x' y', Holds 0 n t (cK n q) (cX ρ B (B.Z * B.Z * B.Z * (y * ρ) - B.Y) (B.Z * B.Z * (x * ρ) - B.X) x' y') := by
  have e0 : (madd n base false mul4).inline = .seq (.block (madd1 n base)) (.seq (.block (ml)) (.seq (.block (madd2 n base)) (.seq (.block (ml))
    (.seq (.block (madd3 n base)) (.seq (.block (ml)) (.block (madd4 n base))))))) := by
    rw [← hm]; rfl
  obtain ⟨x', y', hx⟩ := maX n q base ρ A R P' x y k B hB
  have h1 := run_ok h.fld (by rw [h.al]; decide) h.run (kPar_par h.len hc) (by rw [h.al]; exact hH) (fun _ _ => rfl)
  rw [h.al] at h1
  rw [e0]
  have h2 : WP isa (seqC sq ml (maB n q base)) s fun t => WP isa (.block (madd4 n base)) t fun u =>
      Vs P s u ∧ ∃ x' y', Holds 0 n u (cK n q) (cX ρ B (B.Z * B.Z * B.Z * (y * ρ) - B.Y) (B.Z * B.Z * (x * ρ) - B.X) x' y') :=
    WP.mono h1 fun t ⟨v, _, ht⟩ => WP.mono (a4_ok h (hc.vs (by show 4 ≤ (P.cst ++ _).length; rw [List.length_append, h.len]; omega) ⟨v.eq, v.mem⟩) ht hx) fun u ⟨v', hu⟩ => ⟨v.trans v', x', y', hu⟩
  exact WP.seq (WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq h)))))
end

section
/-! ## The selection -/

/-- `vpternlogd` by `0xD8`: each bit of `a`, or of `b` where `c` has one. -/
theorem ternlogD8 (a b : BitVec 128) (c : Bool) : ternlog a b (if c then BitVec.allOnes 128 else 0) 0xD8 = if c then b else a := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0xD8 : BitVec 8).getLsbD 0 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 1 = false from rfl, show (0xD8 : BitVec 8).getLsbD 2 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 3 = true from rfl, show (0xD8 : BitVec 8).getLsbD 4 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 5 = false from rfl, show (0xD8 : BitVec 8).getLsbD 6 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd,
    Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  cases c
  all_goals
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, Bool.false_eq_true, ↓reduceIte,
      show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
    generalize a.getLsbD j = x; generalize b.getLsbD j = y
    revert x y; decide

/-- What code keeps that writes only the vector registers from `a` up to `b`. -/
structure VO (a b : Nat) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  z : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j

theorem VO.trans {a b : Nat} {s t u : State} (h : VO a b s t) (h' : VO a b t u) : VO a b s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, fun r hr hb j hj => (h'.z r hr hb j hj).trans (h.z r hr hb j hj)⟩
theorem VO.mono {a b a' b' : Nat} {s t : State} (h : VO a b s t) (ha : a' ≤ a) (hb : b ≤ b') : VO a' b' s t :=
  ⟨h.gpr, h.mem, h.rd, h.wr, fun r hr hb j hj => h.z r hr (by omega) j hj⟩

theorem xr_inj {i j : Nat} (hi : i < 16) (hj : j < 16) (h : i ≠ j) : xr i ≠ xr j := by
  have : ∀ i < 16, ∀ j < 16, i ≠ j → xr i ≠ xr j := by decide
  exact this i hi j hj h

/-- Registers `m` up are all of the bits of `e`. -/
def Msk (m l e : Nat) (s : State) : Prop := ∀ i < l, ∀ j < 4, s.zlane (xr (m + i)) j = if e.testBit i then BitVec.allOnes 128 else 0

/-- `zmm r` is the 64 bytes at `A`. -/
def IsZ (s : State) (r : Nat) (A : Addr) : Prop := ∀ j < 4, s.zlane (xr r) j = (s.mem.readW A 512).extractLsb' (128 * j) 128

theorem load_ok {s : State} {r : Nat} (hr : r < 16) {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 64) {Q : State → Prop}
    (k : ∀ t, VO r (r + 1) s t → IsZ t r (s.ea m) → Q t) : WP isa (.block [.vmovdqu32Load (xr r) m]) s Q := by
  have e0 : exec (.vmovdqu32Load (xr r) m) s = some (s.setZ (xr r) ((s.mem.readW (s.ea m) 512).extractLsb' 0 128) ((s.mem.readW (s.ea m) 512).extractLsb' 128 128)
      ((s.mem.readW (s.ea m) 512).extractLsb' 256 128) ((s.mem.readW (s.ea m) 512).extractLsb' 384 128)) := by
    simp only [exec, State.load512, h, ite_true, Option.map_some]
  refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil (k _ ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩ fun j hj => ?_)⟩
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' hr (by omega))]
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_left rfl]
    exact pick4_lanes (fun j => BitVec.extractLsb' (128 * j) 128 (s.mem.readW (s.ea m) 512)) hj

theorem tree_ok (len m : Nat) {e : Nat} {A : Addr} : ∀ (l o r : Nat), r + l < m → m + l ≤ 16 → ∀ {s : State}, s.gpr .rdx = A → Msk m l e s →
    (∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64) →
    WP isa (.block (tree len m l o r)) s fun t => VO r (r + l + 1) s t ∧ IsZ t r (A + BitVec.ofNat 64 (o + e % 2 ^ l * len))
  | 0, o, r, hr, hm, s, hd, _, hA => by
    have h0 := hA 0 (by decide)
    have ea : s.ea (at_ .rdx o) = A + BitVec.ofNat 64 o := by rw [Fe48.X86_64.ea_at, hd]
    rw [Nat.zero_mul, Nat.add_zero, ← ea] at h0
    refine load_ok (by omega) h0 fun t v z => ⟨v, ?_⟩
    rw [Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.add_zero, ← ea]; exact z
  | l + 1, o, r, hr, hm, s, hd, hM, hA => by
    have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by omega
    simp only [tree, List.append_assoc]
    rw [WP.block_append_iff]
    have ha : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64 := fun i hi => hA i (by omega)
    have hb : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + 2 ^ l * len + i * len)) 64 := fun i hi => by
      have := hA (2 ^ l + i) (by omega)
      rwa [Nat.add_mul, ← Nat.add_assoc] at this
    refine WP.mono (tree_ok len m (e := e) (A := A) l o r (by omega) (by omega) hd (fun i hi => hM i (by omega)) ha) fun a ⟨va, za⟩ => ?_
    have hM' : Msk m l e a := fun i hi j hj => by rw [va.z _ (by omega) (by omega) j hj]; exact hM i (by omega) j hj
    rw [WP.block_append_iff]
    refine WP.mono (tree_ok len m (e := e) (A := A) l (o + 2 ^ l * len) (r + 1) (by omega) (by omega) (by rw [va.gpr]; exact hd) hM'
      (by rw [va.rd, va.wr]; exact hb)) fun b ⟨vb, zb⟩ => ?_
    have vab := (va.mono (Nat.le_refl _) (by omega)).trans (vb.mono (a' := r) (b' := r + (l + 1) + 1) (by omega) (by omega))
    refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨vab.trans ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩, fun j hj => ?_⟩⟩
    · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
      rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' (by omega) (by omega))]
    · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
      rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_left rfl,
        pick4_lanes (fun j => ternlog (b.zlane (xr r) j) (b.zlane (xr (r + 1)) j) (b.zlane (xr (m + l)) j) 0xD8) hj]
      have hc : b.zlane (xr (m + l)) j = if e.testBit l then BitVec.allOnes 128 else 0 := by
        rw [vab.z _ (by omega) (by omega) j hj]; exact hM l (by omega) j hj
      show ternlog (b.zlane (xr r) j) (b.zlane (xr (r + 1)) j) (b.zlane (xr (m + l)) j) 0xD8 = _
      rw [hc, ternlogD8, vb.z r (by omega) (by omega) j hj, za j hj, zb j hj]
      show _ = (b.mem.readW _ 512).extractLsb' _ _
      rw [vb.mem]
      have he : e % 2 ^ (l + 1) = e % 2 ^ l + if e.testBit l then 2 ^ l else 0 := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        have := Nat.mod_two_eq_zero_or_one (e / 2 ^ l)
        rcases this with h | h <;> simp [h]
      rw [he]
      split
      · rw [Nat.add_mul, Nat.add_assoc o, Nat.add_comm (2 ^ l * len)]
      · rfl
end

section
/-- What the selection takes for entry `e`: its low six bits are `e`'s. -/
def Ix (x : BitVec 64) (e : Nat) : Prop := ∀ b < 6, (0 : BitVec 64) - x <<< (63 - b) >>> 63 = if e.testBit b then BitVec.allOnes 64 else 0

theorem maskG_ok {s : State} {e b : Nat} (hb : b < 6) (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block [.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)]) s fun t =>
      (t.gpr .rcx = (if e.testBit b then BitVec.allOnes 64 else 0) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx] s t := by
  rw [← h8 b hb]
  refine wpk _ ?_ rfl
  have b1 : 1 ≤ 63 - b := by omega
  have b2 : 63 - b ≤ 63 := by omega
  generalize 63 - b = c at b1 b2 ⊢
  xrun [b1, b2]
  rfl

theorem vmask_ok {s : State} {i : Nat} {c : Bool} (hi : i < 16) (hc : s.gpr .rcx = if c then BitVec.allOnes 64 else 0) :
    WP isa (.block [.vop (.vmovq (xr i) .rcx), .zop (.vpbroadcastq (xr i) (xr i))]) s fun t => VO i (i + 1) s t ∧
      ∀ j < 4, t.zlane (xr i) j = if c then BitVec.allOnes 128 else 0 := by
  refine WP.block_cons_iff.2 ⟨s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr .rcx) 0, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun r hr hb j hj => ?_⟩, fun j hj => ?_⟩⟩⟩
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega)), State.zlane_setV128 _ _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega))]
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_left rfl]
    have e : (s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr .rcx) 0).xmm (xr i) = (0 : BitVec 64) ++ s.gpr .rcx := by
      show (if xr i = xr i then _ else _) = _
      rw [ite_eq_left rfl]
    rw [e, hc]
    cases c <;> decide

/-- Registers, as `VO`, and the general-purpose ones `rs`. -/
structure VK (rs : List Reg) (a b : Nat) (s t : State) : Prop where
  keep : KeepRegs rs s t
  mem : t.mem = s.mem
  z : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j

theorem zvk {c : Prog isa} (hc : scalCode c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ ∀ r j, t.zlane r j = s.zlane r j := by
  exact WP.mono (WP.zvecKeep hc h) fun t ⟨q, x, y, z⟩ => ⟨q, fun r j => by simp only [State.zlane, State.lane, x, y, z]⟩

theorem mask_ok {s : State} {e b : Nat} (hb : b < 6) (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block (mask b)) s fun t => VK [.rax, .rcx] (10 + b) (10 + b + 1) s t ∧ ∀ j < 4, t.zlane (xr (10 + b)) j = if e.testBit b then BitVec.allOnes 128 else 0 := by
  show WP isa (.block ([.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)] ++
    [.vop (.vmovq (xr (10 + b)) .rcx), .zop (.vpbroadcastq (xr (10 + b)) (xr (10 + b)))])) s _
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl (maskG_ok hb h8)) fun t ⟨⟨⟨tc, tm⟩, kt⟩, zt⟩ => ?_
  refine WP.mono (vmask_ok (i := 10 + b) (by omega) tc) fun u ⟨v, zu⟩ => ⟨⟨kt.trans ⟨fun _ _ => by rw [v.gpr], v.rd, v.wr⟩, v.mem.trans tm, fun r hr hb j hj => ?_⟩, zu⟩
  rw [v.z r hr hb j hj, zt]

theorem masks_ok {s : State} {e : Nat} (h8 : Ix (s.gpr .r8) e) : ∀ n ≤ 6,
    WP isa (.block ((List.range n).flatMap mask)) s fun t => VK [.rax, .rcx] 10 16 s t ∧ Msk 10 n e t
  | 0, _ => WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ _ _ _ => rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (masks_ok h8 n (by omega)) fun t ⟨vt, mt⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (mask_ok (e := e) (b := n) (by omega) (by rw [vt.keep.gpr _ (by decide)]; exact h8)) fun u ⟨vu, zu⟩ =>
      ⟨⟨vt.keep.trans vu.keep, vu.mem.trans vt.mem, fun r hr hb j hj => (vu.z r hr (by omega) j hj).trans (vt.z r hr hb j hj)⟩, fun i hi j hj => ?_⟩
    by_cases h : i = n
    · subst h; exact zu j hj
    · rw [vu.z (10 + i) (by omega) (by omega) j hj]; exact mt i (by omega) j hj
end

section
variable {base : Addr}

theorem zmm_ext {s : State} {r : XReg} {v : BitVec 512} (h : ∀ j < 4, s.zlane r j = v.extractLsb' (128 * j) 128) : s.zmm r = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : (s.zmm r).getLsbD i = (s.zlane r (i / 128)).getLsbD (i % 128) := by
    rw [State.zmm, State.ymm, BitVec.getLsbD_append, BitVec.getLsbD_append, State.zlane]
    rcases (by omega : i / 128 = 0 ∨ i / 128 = 1 ∨ i / 128 = 2 ∨ i / 128 = 3) with q | q | q | q <;> rw [q]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by decide)]
      show _ = (s.xmm r).getLsbD _
      congr 1; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by decide)]
      show _ = (s.ymmHi r).getLsbD _
      exact congrArg _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by decide), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and]
      exact congrArg _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by decide), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and]
      exact congrArg _ (by omega)
  rw [e, h _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and, Nat.div_add_mod]

theorem stz_ok {s : State} (hs : Scr s base 8192) {A : Addr} {d : Nat} (hd : d + 64 ≤ 8192) {m : MemOp} (em : s.ea m = base + BitVec.ofNat 64 d) (h : IsZ s 0 A) :
    WP isa (.block [.vmovdqu32Store m .xmm0]) s fun t => (KeepRegs [] s t ∧ Unch base [(d, 64)] s.mem t.mem ∧ ∀ r j, t.zlane r j = s.zlane r j) ∧
      ∀ k < 8, word t.mem base (d + 8 * k) = s.mem.readW (A + BitVec.ofNat 64 (8 * k)) 64 := by
  have r2 : InRegions s.wr (base + BitVec.ofNat 64 d) 64 := in_wr hs hd (by decide)
  have e0 : exec (.vmovdqu32Store m .xmm0) s = some (s.setMem (s.mem.writeW (base + BitVec.ofNat 64 d) (s.mem.readW A 512))) := by
    show s.store512 (s.ea m) (s.zmm (xr 0)) = _
    rw [zmm_ext h, em, State.store512_eq, ite_eq_left r2]
  refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun y hy => ?_, fun _ _ => rfl⟩, fun k hk => ?_⟩⟩
  · have h1 := hy (d, 64) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - base).isLt
    simp only [VG.Proof.Mont.ofs] at h1
    omega
  · have r1 := readW_writeW_inside s.mem (base + BitVec.ofNat 64 d) (s.mem.readW A 512) (k := 8 * k) (n := 8) (by omega) (by decide)
    have r2 := readW_extract s.mem A (w := 512) (k := 8 * k) (n := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1
    exact r1.trans r2

/-- The `n` bytes at `T` are none of the working space's. -/
def Far (base T : Addr) (n : Nat) : Prop := ∀ i < n, 8192 ≤ VG.Proof.Mont.ofs base (T + BitVec.ofNat 64 i)

theorem Far.word {T : Addr} {n : Nat} (h : Far base T n) {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {d : Nat} (hd : d + 8 ≤ n) : m'.readW (T + BitVec.ofNat 64 d) 64 = m.readW (T + BitVec.ofNat 64 d) 64 := by
  refine Mem.readW_congr fun b hb => ?_
  rw [Offset.add_add]
  exact hU _ fun w hw => Or.inr (by have := hW w hw; have := h (d + b) (by omega); omega)

theorem Msk.keep {a b m l e : Nat} {s t : State} (h : Msk m l e s) (hz : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j)
    (hb : b ≤ m ∨ m + l ≤ a) (hl : m + l ≤ 16) : Msk m l e t := fun i hi j hj => by
  rw [hz (m + i) (by omega) (by omega) j hj]; exact h i hi j hj

theorem Msk.hi {m a l e : Nat} {s : State} (h : Msk m (a + l) e s) : Msk (m + a) l (e / 2 ^ a) s := fun i hi j hj => by
  rw [Nat.add_assoc, h (a + i) (by omega) j hj, Nat.testBit_div_two_pow, Nat.add_comm i]

theorem Msk.lo {m a l e : Nat} {s : State} (h : Msk m l e s) (ha : a ≤ l) : Msk m a e s := fun i hi j hj => h i (by omega) j hj

/-- A tree's value into the working space. -/
theorem treeSt_ok {s : State} (hs : Scr s base 8192) {len m l o d e : Nat} {A : Addr} {M : MemOp} (hl : l < m) (hm : m + l ≤ 16) (hd : d + 64 ≤ 8192)
    (em : s.ea M = base + BitVec.ofNat 64 d) (hA : s.gpr .rdx = A) (hM : Msk m l e s)
    (hr : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64) :
    WP isa (.block (tree len m l o 0 ++ ([.vmovdqu32Store M .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(d, 64)] s.mem t.mem ∧
      ∀ r < 16, l < r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j) ∧
      ∀ k < 8, word t.mem base (d + 8 * k) = s.mem.readW (A + BitVec.ofNat 64 (o + e % 2 ^ l * len + 8 * k)) 64 := by
  rw [WP.block_append_iff]
  refine WP.mono (tree_ok len m l o 0 (by omega) hm hA hM hr) fun t ⟨v, z⟩ => ?_
  have kt : KeepRegs [] s t := ⟨fun _ _ => by rw [v.gpr], v.rd, v.wr⟩
  refine WP.mono (stz_ok (hs.of_keepRegs kt (by decide)) (d := d) hd (m := M) (by rw [← em]; unfold State.ea; rw [v.gpr]) z) fun u ⟨⟨ku, uu, zu⟩, w⟩ =>
    ⟨⟨kt.trans ku, by rw [← v.mem]; exact uu, fun r hr hl j hj => (zu _ _).trans (v.z r hr (by omega) j hj)⟩, fun k hk => ?_⟩
  rw [w k hk, v.mem, Offset.add_add]
end

section
variable {base : Addr}

theorem sub_in {L : List Region} {T : Addr} {n o k : Nat} (h : InRegions L T n) (ho : o + k ≤ n) : InRegions L (T + BitVec.ofNat 64 o) k :=
  let ⟨r, hr, c⟩ := h; ⟨r, hr, Region.contains_off c ho⟩

/-- The first rows of the entries that the high bits choose. -/
structure SI (a c d : Nat) (base T : Addr) (e : Nat) (s : State) (j : Nat) (t : State) : Prop where
  keep : KeepRegs [.rax, .rcx, .rdx, .r11] s t
  unch : Unch base [(d, 64 * c)] s.mem t.mem
  rdx : t.gpr .rdx = T + BitVec.ofNat 64 (64 * (c - j))
  r11 : t.gpr .r11 = base + BitVec.ofNat 64 (d + 64 * (c - j))
  rcx : t.gpr .rcx = BitVec.ofNat 64 j
  msk : Msk 10 6 e t
  val : ∀ i < 8 * (c - j), word t.mem base (d + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (e / 2 ^ a * (64 * c) + 8 * i)) 64

/-- The selection's loop: a group's place in the table. -/
theorem grp_le {a c i x : Nat} (hi : i < 2 ^ (6 - a)) (hx : x ≤ 64 * c) : i * (64 * c) + x ≤ 2 ^ (6 - a) * (64 * c) := by
  have := Nat.mul_le_mul_right (64 * c) hi
  rw [Nat.succ_mul] at this
  omega

theorem grp_lt {a e : Nat} (ha : a ≤ 6) (he : e < 64) : e / 2 ^ a < 2 ^ (6 - a) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.sub_add_cancel ha]; exact he

theorem row_ok {a c d : Nat} (ha : a ≤ 6) (hc : c ≤ 9) (hd : d + 64 * c ≤ 8192) {s : State} (hs : Scr s base 8192) {T : Addr} {e j : Nat} (he : e < 64)
    (hr : InRegions (s.rd ++ s.wr) T (2 ^ (6 - a) * (64 * c))) (hT : Far base T (2 ^ (6 - a) * (64 * c))) (h1 : 1 ≤ j) (hj : j ≤ c) {t : State} (I : SI a c d base T e s j t) :
    WP isa (.block (tree (64 * c) (10 + a) (6 - a) 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) t
      fun u => SI a c d base T e s (j - 1) u ∧ u.zf = some (decide (j - 1 = 0)) := by
  have ht := hs.of_keepRegs I.keep (by decide)
  have hg := grp_lt ha he
  rw [show tree (64 * c) (10 + a) (6 - a) 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr) =
    (tree (64 * c) (10 + a) (6 - a) 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0] : List Instr)) ++ [.alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] by
      rw [List.append_assoc]; rfl, WP.block_append_iff]
  have hM : Msk 10 (a + (6 - a)) e t := by rw [Nat.add_sub_cancel' ha]; exact I.msk
  refine WP.mono (treeSt_ok ht (d := d + 64 * (c - j)) (e := e / 2 ^ a) (A := T + BitVec.ofNat 64 (64 * (c - j))) (by omega) (by omega) (by omega)
    (by rw [ea_at, I.r11, BitVec.add_assoc, BitVec.add_zero]) I.rdx hM.hi fun i hi => ?_) fun u ⟨⟨ku, uu, zu⟩, w⟩ => ?_
  · rw [Offset.add_add]
    refine sub_in ?_ (n := 2 ^ (6 - a) * (64 * c)) (by have := grp_le (c := c) (x := 64 * (c - j) + 64) hi (by omega); omega)
    rw [I.keep.rd, I.keep.wr]; exact hr
  rw [Nat.mod_eq_of_lt hg] at w
  have h2 : WP isa (.block [.alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)]) u fun v =>
      (v.gpr .rdx = u.gpr .rdx + BitVec.ofNat 64 64 ∧ v.gpr .r11 = u.gpr .r11 + BitVec.ofNat 64 64 ∧ v.gpr .rcx = BitVec.ofNat 64 (j - 1) ∧
        v.zf = some (decide (j - 1 = 0)) ∧ v.mem = u.mem) ∧ KeepRegs [.rdx, .r11, .rcx] u v := by
    refine wpk _ ?_ rfl
    have e8 : u.gpr .rcx = BitVec.ofNat 64 j := by rw [ku.gpr _ (by decide)]; exact I.rcx
    have i1 : (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 := by decide
    have i3 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
    have i4 : BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) ∧ (BitVec.ofNat 64 (j - 1) == 0) = decide (j - 1 = 0) := by
      have : ∀ j < 10, 1 ≤ j → BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) ∧ (BitVec.ofNat 64 (j - 1) == 0) = decide (j - 1 = 0) := by decide
      exact this j (by omega) h1
    xrun [e8, i1, i3, i4.1, i4.2]
  refine WP.mono (zvk rfl h2) fun v ⟨⟨⟨vd, v11, vc, vz, vm⟩, kv⟩, zv⟩ => ⟨⟨(I.keep.trans (ku.mono (by decide))).trans (kv.mono (by decide)), ?_, ?_, ?_, vc, ?_, fun i hi => ?_⟩, vz⟩
  · rw [vm]; exact (I.unch.trans uu).cover fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, by omega, by omega⟩
      · exact ⟨_, List.mem_singleton.2 rfl, by dsimp only; omega, by dsimp only; omega⟩
  · rw [vd, ku.gpr _ (by decide), I.rdx, Offset.add_add]; congr 2; omega
  · rw [v11, ku.gpr _ (by decide), I.r11, Offset.add_add]; congr 2; omega
  · exact I.msk.keep (a := 0) (b := 7) (fun r hr hb i hi => (zv _ _).trans (zu r hr (by omega) i hi)) (by decide) (by decide)
  · rw [vm]
    by_cases h : i < 8 * (c - j)
    · rw [uu.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by have := hs.nowrap; omega)]
      exact I.val i h
    · have := w (i - 8 * (c - j)) (by omega)
      have hg' := grp_le (c := c) (x := 8 * i + 8) hg (by omega)
      rw [show d + 64 * (c - j) + 8 * (i - 8 * (c - j)) = d + 8 * i by omega, Offset.add_add, hT.word I.unch (by simp; omega) (by omega)] at this
      rw [this]; congr 3; omega

/-- The entries of the group that the high bits of `e` choose. -/
theorem rows_ok {a c d : Nat} (ha : a ≤ 6) (hc : 1 ≤ c ∧ c ≤ 9) (hd : d + 64 * c ≤ 8192) {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64)
    (h8 : Ix (s.gpr .r8) e) (hdx : s.gpr .rdx = T) (hr : InRegions (s.rd ++ s.wr) T (2 ^ (6 - a) * (64 * c))) (hT : Far base T (2 ^ (6 - a) * (64 * c))) :
    WP isa (rows a c d) s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(d, 64 * c)] s.mem t.mem ∧ Msk 10 6 e t ∧
      ∀ i < 8 * c, word t.mem base (d + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (e / 2 ^ a * (64 * c) + 8 * i)) 64 := by
  unfold rows
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (masks_ok h8 6 (by decide)) fun a' ⟨va, ma⟩ => ?_
  have h0 : WP isa (.block [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 d)), .mov32 .rcx (.imm (BitVec.ofNat 32 c))]) a' fun b =>
      (b.gpr .r11 = a'.gpr .rdi + BitVec.ofNat 64 d ∧ b.gpr .rcx = BitVec.ofNat 64 c ∧ b.mem = a'.mem) ∧ KeepRegs [.r11, .rcx] a' b := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d := se_imm (by omega)
    have i2 : (BitVec.ofNat 32 c).setWidth 64 = BitVec.ofNat 64 c := by
      have : ∀ c < 10, (BitVec.ofNat 32 c).setWidth 64 = BitVec.ofNat 64 c := by decide
      exact this c (by omega)
    xrun [i1, i2]
  refine WP.mono (zvk rfl h0) fun b ⟨⟨⟨b11, bc, bm⟩, kb⟩, zb⟩ => ?_
  have kab := (va.keep.mono (rs' := [.rax, .rcx, .rdx, .r11]) (by decide)).trans (kb.mono (by decide))
  refine WP.mono (countLoop_ok (n := c) (Inv := SI a c d base T e s) (Q := SI a c d base T e s 0) (fun j t h1 hj I => row_ok ha hc.2 hd hs he hr hT h1 hj I) (fun t h => h) (by omega)
    ⟨kab, by rw [bm, va.mem]; exact Unch.refl _ _ _, by rw [kb.gpr _ (by decide), va.keep.gpr _ (by decide), hdx, Nat.sub_self, Nat.mul_zero, BitVec.add_zero],
      by rw [b11, va.keep.gpr _ (by decide), hs.rdi, Nat.sub_self, Nat.mul_zero, Nat.add_zero], bc,
      ma.keep (a := 0) (b := 0) (fun r _ _ i _ => zb _ _) (by decide) (by decide), fun i hi => absurd hi (by omega)⟩) fun t I => ⟨I.keep, I.unch, I.msk, I.val⟩
end

section
variable {base : Addr}

theorem dA_num (k j : Nat) : 2 ^ 64 * k / 2 ^ (8 * ((7 * j + 63) / 8)) % 2 ^ 64 / 2 ^ ((7 * j + 63) % 8) % 2 ^ 8 = dbits k j := by
  have h4 : 2 ^ 64 = 2 ^ ((7 * j + 63) % 8) * 2 ^ (64 - (7 * j + 63) % 8) := by rw [← Nat.pow_add]; congr 1; omega
  have h5 : 2 ^ (8 * ((7 * j + 63) / 8)) * 2 ^ ((7 * j + 63) % 8) = 2 ^ 63 * 2 ^ (7 * j) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have h6 : 2 ^ 64 * k = 2 ^ 63 * (2 * k) := by rw [← Nat.mul_assoc]
  have h7 (N : Nat) : N / 2 ^ (8 * ((7 * j + 63) / 8)) % 2 ^ 64 / 2 ^ ((7 * j + 63) % 8) % 2 ^ 8 = N / (2 ^ 63 * 2 ^ (7 * j)) % 2 ^ 8 := by
    rw [h4, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, h5]
  rw [h7, h6, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 63)]; rfl
theorem dA_ok {s : State} (hs : Scr s base 8192) {d N j k : Nat} (hd : d + 8 * N ≤ 8192) (hN8 : (7 * j + 63) / 8 + 8 ≤ 8 * N) (hj : j < 75)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base d N = 2 ^ 64 * k) :
    WP isa (.block [.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
      .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx d)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255)]) s fun t =>
      (t.gpr .rax = BitVec.ofNat 64 (dbits k j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have r := in_rd hs (d := d + (7 * j + 63) / 8) (n := 8) (by omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := d) (b := (7 * j + 63) / 8) (n := N) hN8
  rw [hN] at u
  have e1 : ∀ j < 75, BitVec.ofNat 64 j <<< 3 - BitVec.ofNat 64 j + 63 = BitVec.ofNat 64 (7 * j + 63) := by decide
  have e1' := e1 j hj
  have e3 : ∀ j < 75, (BitVec.ofNat 64 (7 * j + 63)) >>> 3 = BitVec.ofNat 64 ((7 * j + 63) / 8) ∧ BitVec.ofNat 64 (7 * j + 63) &&& 7 = BitVec.ofNat 64 ((7 * j + 63) % 8) := by decide
  obtain ⟨e3', e2'⟩ := e3 j hj
  have e3 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 d = base + (a + BitVec.ofNat 64 d) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e4 : BitVec.ofNat 64 ((7 * j + 63) / 8) + BitVec.ofNat 64 d = BitVec.ofNat 64 (d + (7 * j + 63) / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  have hv : word s.mem base (d + (7 * j + 63) / 8) >>> ((7 * j + 63) % 8) &&& 255 = BitVec.ofNat 64 (dbits k j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, dA_num, Nat.mod_eq_of_lt (by have : dbits k j < 256 := Nat.mod_lt _ (by decide)
                                                       omega)]
  refine wpk _ ?_ rfl
  have e5 : BitVec.signExtend 64 (63 : BitVec 32) = 63 := by decide
  have e6 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  have e7 : BitVec.signExtend 64 (255 : BitVec 32) = 255 := by decide
  xrun [ea_at, hs.rdi, hb, e1', e3, e4, r, execShiftCl, e5, e6, e7, e2', e3']
  rw [← hv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (a := (7 * j + 63) % 8) (by omega)]
  rfl

theorem dB_ok {s : State} {v : Nat} (hv : v < 256) (ha : s.gpr .rax = BitVec.ofNat 64 v) :
    WP isa (.block [.mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1]) s
      fun t => (t.gpr .rax = BitVec.ofNat 64 (if 128 ≤ v then (256 - v) / 2 else (v + 1) / 2) ∧ t.gpr .r9 = sg (decide (128 ≤ v)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx, .r9] s t := by
  refine wpk _ ?_ rfl
  have e1 : ∀ v < 256, BitVec.setWidth 64 (0 : BitVec 32) - BitVec.ofNat 64 v >>> 7 = sg (decide (128 ≤ v)) ∧ (((BitVec.ofNat 64 v ^^^ sg (decide (128 ≤ v))) &&& 255) + 1) >>> 1 = BitVec.ofNat 64 (if 128 ≤ v then (256 - v) / 2 else (v + 1) / 2) := by decide +kernel
  obtain ⟨e2, e3⟩ := e1 v hv
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  have e7 : BitVec.signExtend 64 (255 : BitVec 32) = 255 := by decide
  xrun [ha, e2, e3, e6, e7]

theorem booth_eq (d : Nat) : booth d = ([.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
      .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx d)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255)] : List Instr) ++
    ([.mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1] : List Instr) := rfl

/-- The digit's magnitude and its sign. -/
theorem booth_ok {s : State} (hs : Scr s base 8192) {d N j k : Nat} (hd : d + 8 * N ≤ 8192) (hN8 : (7 * j + 63) / 8 + 8 ≤ 8 * N) (hj : j < 75)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base d N = 2 ^ 64 * k) :
    WP isa (.block (booth d)) s fun t => (t.gpr .rax = BitVec.ofNat 64 (bmag 7 k j) ∧ t.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx, .r9] s t := by
  have hv : dbits k j < 256 := Nat.mod_lt _ (by decide)
  rw [booth_eq, WP.block_append_iff]
  refine WP.mono (dA_ok hs hd hN8 hj hb hN) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  refine WP.mono (dB_ok hv a1) fun t ⟨⟨t1, t9, tm⟩, kt⟩ => ⟨⟨by rw [t1, dbits_mag], ?_, tm.trans am⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩
  have e : decide (128 ≤ dbits k j) = decide (bcar 7 k (j + 1) = 1) := decide_eq_decide.2 (by rw [(dbits_car k j).1]; omega)
  rw [t9, e]

theorem ix_mag {m : Nat} (hm : m ≤ 64) : Ix (BitVec.ofNat 64 m - 1) (if m = 0 then 63 else m - 1) := by
  have : ∀ m < 65, ∀ b < 6, (0 : BitVec 64) - (BitVec.ofNat 64 m - 1) <<< (63 - b) >>> 63 = if (if m = 0 then 63 else m - 1).testBit b then BitVec.allOnes 64 else 0 := by decide +kernel
  exact this m (by omega)

/-- The entry's number, and the mask of a digit that is zero. -/
theorem index_ok {s : State} {m : Nat} (hm : m ≤ 64) (ha : s.gpr .rax = BitVec.ofNat 64 m) :
    WP isa (.block index) s fun t => (Ix (t.gpr .r8) (if m = 0 then 63 else m - 1) ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r8, .r12] s t := by
  refine wpk _ (WP.mono (Q := fun t : State => t.gpr .r8 = BitVec.ofNat 64 m - 1 ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ?_ fun t ⟨h8, h12, tm⟩ => ⟨h8 ▸ ix_mag hm, h12, tm⟩) rfl
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  unfold index
  xrun [ha, e6]
  have e : ∀ m < 65, 0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 m).toNat < BitVec.toNat (1 : BitVec 64)))) = sg (decide (m = 0)) := by decide +kernel
  exact e m (by omega)

end

section
theorem words_eq {m m' : Mem} {B B' : Addr} : ∀ (n a b : Nat), (∀ i < n, word m B (a + 8 * i) = word m' B' (b + 8 * i)) → wordsVal m B a n = wordsVal m' B' b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    simp only [wordsVal]
    rw [words_eq n (a + 8) (b + 8) fun i hi => by have := h (i + 1) (by omega)
                                                  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm a, Nat.add_right_comm b] at this; exact this,
      show word m B a = word m' B' b from h 0 (by omega)]

end

section
variable {base : Addr}

/-- A mask for the next addition. -/
theorem put_ok {s : State} (hs : Scr s base 8192) {kb o : Nat} {r : Reg} (ho : o ≤ 272) (hk : kb + 304 ≤ 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 kb) : ∀ n ≤ 4,
    WP isa (.block ((List.range n).map fun i => .store (at_ .r10 (o + 8 * i)) r)) s fun t => KeepRegs [] s t ∧ Unch base [(kb + o, 32)] s.mem t.mem ∧
      ∀ i < n, Mont.word t.mem base (kb + o + 8 * i) = s.gpr r
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (put_ok hs ho hk h10 n (by omega)) fun t ⟨kt, ut, wt⟩ => ?_
    have ht := hs.of_keepRegs kt (by decide)
    have e : t.ea (at_ .r10 (o + 8 * n)) = base + BitVec.ofNat 64 (kb + o + 8 * n) := by rw [Fe48.X86_64.ea_at, kt.gpr _ (by decide), h10, Offset.add_add]; congr 2; omega
    have r' := in_wr ht (d := kb + o + 8 * n) (n := 8) (by omega) (by decide)
    have U : Outside base (kb + o + 8 * n) 8 t.mem (t.mem.writeW (base + BitVec.ofNat 64 (kb + o + 8 * n)) (t.gpr r)) := writeW_outside _ _ _ (by omega)
    have e0 : exec (.store (at_ .r10 (o + 8 * n)) r) t = some { t with mem := t.mem.writeW (base + BitVec.ofNat 64 (kb + o + 8 * n)) (t.gpr r) } := by
      simp only [exec, State.store64, e, r', ite_true]
    refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨kt.trans ⟨fun _ _ => rfl, rfl, rfl⟩, (ut.trans U.unch).cover (by simp; omega), fun i hi => ?_⟩⟩
    by_cases h : i = n
    · subst h
      exact (word_writeW_self _ _ _ _).trans (kt.gpr _ (by simp))
    · exact (U.word (by omega) (by omega)).trans (wt i (by omega))

theorem z_sub {m : Nat} [NeZero m] (a : Fin m) : 0 - a = -a := by grind

end

end VG.Proof.Fe48.X86_64.Comb
