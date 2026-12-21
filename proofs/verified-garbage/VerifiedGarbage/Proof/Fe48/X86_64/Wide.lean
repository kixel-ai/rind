module

public import VerifiedGarbage.Proof.Fe48.X86_64.Comb
public import VerifiedGarbage.Proof.Weierstrass.OddComb2
public import VerifiedGarbage.Proof.Framework.X86_64.Avx512
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Mont.X86_64.MulPX

/-!
# Code on `zmm` registers, as code on `ymm` registers

`Comb.lean`'s additions are on `zmm` registers, with one accumulator's vectors in the low halves and another's in the high
ones. A half of the registers, with the halves of their slots as slots of 32 bytes, is a state of its own (`view`), in which
the code does what the same code on `ymm` registers does (`nar`): the proofs of that code are then proofs for each half.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Wide

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Bignum.X86_64.AmmSym (baseOff baseOff_ok)
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-! ## The memory of a half -/

/-- Where slots are in the working space: `l` bytes of a half's from `n`, and twice as many of both halves' from `w`; and the constants, at `k`. -/
structure Geo where
  n : Nat
  l : Nat
  w : Nat
  k : Nat

structure Geo.Ok (g : Geo) : Prop where
  l : g.l % 32 = 0
  n : g.n + g.l ≤ 8192
  w : g.w + 2 * g.l ≤ 8192
  k : g.k + 304 ≤ 8192
  kn : g.k + 304 ≤ g.n ∨ g.n + g.l ≤ g.k
  kw : g.k + 304 ≤ g.w ∨ g.w + 2 * g.l ≤ g.k

/-- The offset of the byte that half `h` has at offset `o`. -/
def Geo.src (g : Geo) (h o : Nat) : Option Nat :=
  if g.n ≤ o ∧ o < g.n + g.l then some (g.w + 64 * ((o - g.n) / 32) + 32 * h + (o - g.n) % 32)
  else if g.w ≤ o ∧ o < g.w + 2 * g.l then none
  else if g.k + 240 ≤ o ∧ o < g.k + 272 then some (o + 32 * h)
  else some o

def nmem (g : Geo) (base : Addr) (h : Nat) (m : Mem) : Mem := fun x =>
  match g.src h (ofs base x) with
  | some o => m (off base o)
  | none => 0

theorem ofs_off' (base : Addr) {o : Nat} (h : o < 2 ^ 64) : ofs base (off base o) = o := by
  unfold ofs off
  exact Mem.sub_ofNat_toNat _ h

theorem off_ofs (base x : Addr) : off base (ofs base x) = x := by
  unfold ofs off
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem nmem_off {g : Geo} {base : Addr} {h : Nat} {m : Mem} {o : Nat} (ho : o < 2 ^ 64) :
    nmem g base h m (off base o) = match g.src h o with | some o => m (off base o) | none => 0 := by
  unfold nmem; rw [ofs_off' _ ho]

theorem read_congr2 {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m (a + BitVec.ofNat 64 i) = m' (a' + BitVec.ofNat 64 i)) : m.read a n = m'.read a' n :=
  Mem.read_eq_of_bytes fun i hi => by rw [h i hi, Mem.extractLsb'_read _ _ hi]

theorem readW_congr2 {m m' : Mem} {a a' : Addr} {w : Nat}
    (h : ∀ i < w / 8, m (a + BitVec.ofNat 64 i) = m' (a' + BitVec.ofNat 64 i)) : m.readW a w = m'.readW a' w := by
  simp only [Mem.readW, read_congr2 h]

section
variable {g : Geo} {base : Addr}

theorem Geo.src_slot (g : Geo) {h j i : Nat} (hj : 32 * j + 32 ≤ g.l) (hi : i < 32) :
    g.src h (g.n + 32 * j + i) = some (g.w + 64 * j + 32 * h + i) := by
  unfold Geo.src
  rw [ite_eq_left (by omega)]
  congr 1; omega

/-- A slot of a half. -/
theorem nmem_slot (hg : g.Ok) {m : Mem} {h j : Nat} (hj : 32 * j + 32 ≤ g.l) :
    (nmem g base h m).readW (off base (g.n + 32 * j)) 256 = m.readW (off base (g.w + 64 * j + 32 * h)) 256 :=
  readW_congr2 fun i hi => by
    have := hg.n
    rw [off, off, Offset.add_add, Offset.add_add]
    refine (nmem_off (by omega)).trans ?_
    rw [g.src_slot hj (by omega)]

/-- A half of a store of both halves, or of one's. -/
theorem nmem_write (hg : g.Ok) {m : Mem} {a c j : Nat} (hj : 32 * j + 32 ≤ g.l) (ha : a + c ≤ 2) (hc : 0 < c) (v : BitVec (256 * c)) {h : Nat} (hh : h < 2) :
    nmem g base h (m.writeW (off base (g.w + 64 * j + 32 * a)) v) =
      if a ≤ h ∧ h < a + c then (nmem g base h m).writeW (off base (g.n + 32 * j)) (v.extractLsb' (256 * (h - a)) 256) else nmem g base h m := by
  have hw := hg.w
  have hn := hg.n
  have hl := hg.l
  have hkw := hg.kw
  have hk := hg.k
  funext x
  have hx : x = off base (ofs base x) := (off_ofs base x).symm
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  generalize ofs base x = o at hx hlt
  subst hx
  -- the stored bytes
  have wr (q : Nat) (hq : q < 2 ^ 64) : (m.writeW (off base (g.w + 64 * j + 32 * a)) v) (off base q) =
      if g.w + 64 * j + 32 * a ≤ q ∧ q < g.w + 64 * j + 32 * (a + c) then v.extractLsb' (8 * (q - (g.w + 64 * j + 32 * a))) 8 else m (off base q) := by
    split
    · rename_i hq'
      have := writeW_byte m (off base (g.w + 64 * j + 32 * a)) v (k := q - (g.w + 64 * j + 32 * a)) (by omega) (by omega)
      rw [off, Offset.add_add, show g.w + 64 * j + 32 * a + (q - (g.w + 64 * j + 32 * a)) = q by omega] at this
      exact this
    · rename_i hq'
      refine writeW_byte_off _ _ _ _ ?_
      simp only [off, Offset.sub_add_eq, Offset.toNat_sub_ofNat]
      rw [Mem.sub_ofNat_toNat _ hq]
      omega
  have wn (V : BitVec 256) : ((nmem g base h m).writeW (off base (g.n + 32 * j)) V) (off base o) =
      if g.n + 32 * j ≤ o ∧ o < g.n + 32 * j + 32 then V.extractLsb' (8 * (o - (g.n + 32 * j))) 8 else nmem g base h m (off base o) := by
    split
    · rename_i hq'
      have := writeW_byte (nmem g base h m) (off base (g.n + 32 * j)) V (k := o - (g.n + 32 * j)) (by omega) (by omega)
      rw [off, Offset.add_add, show g.n + 32 * j + (o - (g.n + 32 * j)) = o by omega] at this
      exact this
    · rename_i hq'
      refine writeW_byte_off _ _ _ _ ?_
      simp only [off, Offset.sub_add_eq, Offset.toNat_sub_ofNat]
      rw [Mem.sub_ofNat_toNat _ hlt]
      omega
  by_cases h1 : g.n ≤ o ∧ o < g.n + g.l
  · have e : nmem g base h (m.writeW (off base (g.w + 64 * j + 32 * a)) v) (off base o) =
        (m.writeW (off base (g.w + 64 * j + 32 * a)) v) (off base (g.w + 64 * ((o - g.n) / 32) + 32 * h + (o - g.n) % 32)) := by
      rw [nmem_off hlt]; unfold Geo.src; rw [ite_eq_left h1]
    have e' : nmem g base h m (off base o) = m (off base (g.w + 64 * ((o - g.n) / 32) + 32 * h + (o - g.n) % 32)) := by
      rw [nmem_off hlt]; unfold Geo.src; rw [ite_eq_left h1]
    rw [e, wr _ (by omega)]
    by_cases h2 : a ≤ h ∧ h < a + c
    · rw [ite_eq_left h2, wn, e']
      by_cases h3 : g.n + 32 * j ≤ o ∧ o < g.n + 32 * j + 32
      · have hq : (o - g.n) / 32 = j := by omega
        rw [ite_eq_left h3, ite_eq_left (by omega), extract_extract _ _ _ _ _ (by omega)]
        congr 1; omega
      · have hq : (o - g.n) / 32 ≠ j := by omega
        rw [ite_eq_right h3, ite_eq_right (by omega)]
    · rw [ite_eq_right h2, e', ite_eq_right (by omega)]
  · have e : nmem g base h (m.writeW (off base (g.w + 64 * j + 32 * a)) v) (off base o) = nmem g base h m (off base o) := by
      rw [nmem_off hlt, nmem_off hlt]
      unfold Geo.src
      rw [ite_eq_right h1]
      by_cases h2 : g.w ≤ o ∧ o < g.w + 2 * g.l
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        by_cases h3 : g.k + 240 ≤ o ∧ o < g.k + 272
        · rw [ite_eq_left h3]; exact (wr _ (by omega)).trans (ite_eq_right (by omega))
        · rw [ite_eq_right h3]; exact (wr _ hlt).trans (ite_eq_right (by omega))
    rw [e]
    split
    · rw [wn, ite_eq_right (by omega)]
    · rfl

/-- A change of memory apart from the slots, as one half has it. -/
theorem nmem_unch (hg : g.Ok) {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, (w.1 + w.2 ≤ g.w ∨ g.w + 2 * g.l ≤ w.1) ∧ (w.1 + w.2 ≤ g.k + 240 ∨ g.k + 304 ≤ w.1 ∨ w.1 ≤ g.k + 240 ∧ g.k + 304 ≤ w.1 + w.2)) {h : Nat} (hh : h < 2) :
    Unch base W (nmem g base h m) (nmem g base h m') := by
  have hw := hg.w
  have hk := hg.k
  intro x hx
  have e : x = off base (ofs base x) := (off_ofs base x).symm
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  generalize ofs base x = o at hx hlt e
  subst e
  rw [nmem_off hlt, nmem_off hlt]
  have key (q : Nat) (hq : q < 2 ^ 64) (h' : ∀ w ∈ W, q < w.1 ∨ w.1 + w.2 ≤ q) : m' (off base q) = m (off base q) :=
    hU _ fun w hw => by rw [ofs_off' _ hq]; exact h' w hw
  unfold Geo.src
  by_cases h1 : g.n ≤ o ∧ o < g.n + g.l
  · have := hg.l
    rw [ite_eq_left h1]
    exact key _ (by omega) fun w hw => by have := (hW w hw).1; omega
  · rw [ite_eq_right h1]
    by_cases h2 : g.w ≤ o ∧ o < g.w + 2 * g.l
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      by_cases h3 : g.k + 240 ≤ o ∧ o < g.k + 272
      · rw [ite_eq_left h3]; exact key _ (by omega) fun w hw => by have := (hW w hw).2; have := hx w hw; omega
      · rw [ite_eq_right h3]; exact key _ hlt hx

/-- A read apart from the slots and the masks. -/
theorem nmem_read (g : Geo) {m : Mem} {h o w : Nat} (hw : o + w / 8 ≤ 2 ^ 64) (h1 : o + w / 8 ≤ g.n ∨ g.n + g.l ≤ o)
    (h2 : o + w / 8 ≤ g.w ∨ g.w + 2 * g.l ≤ o) (h3 : o + w / 8 ≤ g.k + 240 ∨ g.k + 272 ≤ o) :
    (nmem g base h m).readW (off base o) w = m.readW (off base o) w :=
  Mem.readW_congr fun i hi => by
    rw [off, Offset.add_add]
    refine (nmem_off (by omega)).trans ?_
    unfold Geo.src
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A half's mask. -/
theorem nmem_mask (hg : g.Ok) {m : Mem} {h o w : Nat} (h1 : g.k + 240 ≤ o) (h2 : o + w / 8 ≤ g.k + 272) :
    (nmem g base h m).readW (off base o) w = m.readW (off base (o + 32 * h)) w :=
  readW_congr2 fun i hi => by
    have hk := hg.k
    have hkw := hg.kw
    have hkn := hg.kn
    rw [off, off, Offset.add_add, Offset.add_add]
    refine (nmem_off (by omega)).trans ?_
    unfold Geo.src
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only [off]; congr 3; omega

end

/-! ## A half of the state -/

/-- Half `h` of the registers and slots. -/
def view (g : Geo) (base : Addr) (h : Nat) (s : State) : State :=
  { s with
    xmm := fun r => s.zlane r (2 * h)
    ymmHi := fun r => s.zlane r (2 * h + 1)
    zmmHi := fun _ => 0
    ymmH := fun r => s.zlaneH r (2 * h + 1) ++ s.zlaneH r (2 * h)
    zmmHiH := fun _ => 0
    mem := nmem g base h s.mem }

section
variable {g : Geo} {base : Addr} {h : Nat}

theorem view_vy (s : State) (r : VReg) : (view g base h s).vy r = s.vz r (2 * h + 1) ++ s.vz r (2 * h) := by cases r <;> rfl

theorem view_set (hh : h < 2) (s : State) (d : VReg) (L : Nat → BitVec 128) :
    view g base h (s.setVz d (L 0) (L 1) (L 2) (L 3)) = (view g base h s).setVy d (L (2 * h + 1) ++ L (2 * h)) := by
  have key (r : VReg) {i : Nat} (hi : i < 4) := vz_setVz s d r L hi
  have e0 := lane_app0 (L (2 * h + 1)) (L (2 * h))
  have e1 := lane_app1 (L (2 * h + 1)) (L (2 * h))
  cases d with
  | lo d =>
    have k0 (r : XReg) : (s.setVz (.lo d) (L 0) (L 1) (L 2) (L 3)).zlane r (2 * h) = if r = d then L (2 * h) else s.zlane r (2 * h) := by
      have := key (.lo r) (i := 2 * h) (by omega); simp only [VReg.lo.injEq] at this; exact this
    have k1 (r : XReg) : (s.setVz (.lo d) (L 0) (L 1) (L 2) (L 3)).zlane r (2 * h + 1) = if r = d then L (2 * h + 1) else s.zlane r (2 * h + 1) := by
      have := key (.lo r) (i := 2 * h + 1) (by omega); simp only [VReg.lo.injEq] at this; exact this
    unfold view
    simp only [k0, k1, State.setVy, State.setV, e0, e1]
    simp only [State.setVz, State.setZ, ite_self]
    rfl
  | hi d =>
    have k0 (r : HReg) : (s.setVz (.hi d) (L 0) (L 1) (L 2) (L 3)).zlaneH r (2 * h) = if r = d then L (2 * h) else s.zlaneH r (2 * h) := by
      have := key (.hi r) (i := 2 * h) (by omega); simp only [VReg.hi.injEq] at this; exact this
    have k1 (r : HReg) : (s.setVz (.hi d) (L 0) (L 1) (L 2) (L 3)).zlaneH r (2 * h + 1) = if r = d then L (2 * h + 1) else s.zlaneH r (2 * h + 1) := by
      have := key (.hi r) (i := 2 * h + 1) (by omega); simp only [VReg.hi.injEq] at this; exact this
    unfold view
    simp only [k0, k1, State.setVy]
    simp only [State.setVz, State.setZH, ite_self]
    congr 1
    funext r
    by_cases e : r = d <;> simp only [e, ite_true, ite_false]

/-- What code on `zmm` registers may change. -/
structure Fr (g : Geo) (base : Addr) (s t : State) : Prop where
  eq : vm s t = t
  mem : Unch base [(g.w, 2 * g.l)] s.mem t.mem

theorem Fr.refl (s : State) : Fr g base s s := ⟨rfl, Unch.refl _ _ _⟩
theorem Fr.trans {s t u : State} (a : Fr g base s t) (b : Fr g base t u) : Fr g base s u :=
  ⟨by rw [← b.eq, ← a.eq]; rfl, (a.mem.trans b.mem).mono (by simp)⟩
theorem Fr.gpr {s t : State} (a : Fr g base s t) : t.gpr = s.gpr := by rw [← a.eq]; rfl
theorem Fr.keep {s t : State} (a : Fr g base s t) : KeepRegs [] s t := ⟨fun _ _ => by rw [a.gpr], by rw [← a.eq]; rfl, by rw [← a.eq]; rfl⟩

theorem Fr.setVz (s : State) (d : VReg) (a b c e : BitVec 128) : Fr g base s (s.setVz d a b c e) := by
  cases d <;> exact ⟨rfl, Unch.refl _ _ _⟩

/-! ## The code on `ymm` registers -/

/-- The same instruction on `ymm` registers. -/
def narO : E5Op → Option EOp
  | .bin o d a b => some (.bin o d a b)
  | .shift o d a n => some (.shift o d a n)
  | .vpermq d a o => some (.vpermq d a o)
  | .vpmadd52 h d a b => some (.vpmadd52 h d a b)
  | .vpternlogq d a b n => some (.vpternlogq d a b n)
  | .vpsraq d a n => some (.vpsraq d a n)
  | .vmovdqa64 d a => some (.vmovdqa64 d a)
  | _ => none

/-- A slot of a half. -/
def Geo.slot (g : Geo) (m : MemOp) : Option Nat :=
  match baseOff m with
  | some (.rdi, o) => if g.w ≤ o ∧ (o - g.w) % 64 = 0 ∧ 32 * ((o - g.w) / 64) + 32 ≤ g.l then some ((o - g.w) / 64) else none
  | _ => none

def nar1 (g : Geo) : Instr → Option Instr
  | .e5op o => (narO o).map .eop
  | .e5Load d m => match baseOff m with
    | some (.r10, o) => if o = 240 then some (.evLoad d m) else none
    | _ => (g.slot m).map fun j => .evLoad d (at_ .rdi (g.n + 32 * j))
  | .e5Store m r => (g.slot m).map fun j => .evStore (at_ .rdi (g.n + 32 * j)) r
  | .e5Broadcast d m => match baseOff m with
    | some (.r10, o) => if o + 32 ≤ 240 then some (.evLoad d m) else none
    | _ => none
  | _ => none

def nar (g : Geo) : List Instr → Option (List Instr)
  | [] => some []
  | i :: is => (nar1 g i).bind fun i' => (nar g is).map (i' :: ·)

theorem view_l0 (s : State) (r : VReg) : lane256 ((view g base h s).vy r) 0 = s.vz r (2 * h) := by rw [view_vy]; exact lane_app0 _ _
theorem view_l1 (s : State) (r : VReg) : lane256 ((view g base h s).vy r) 1 = s.vz r (2 * h + 1) := by rw [view_vy]; exact lane_app1 _ _

theorem view_exec (hh : h < 2) {s s' : State} {d : VReg} (L : Nat → BitVec 128) {v : BitVec 256} (e : s' = s.setVz d (L 0) (L 1) (L 2) (L 3)) (ev : L (2 * h + 1) ++ L (2 * h) = v) :
    view g base h s' = (view g base h s).setVy d v := by rw [e, ← ev]; exact view_set hh s d L

theorem narO_ok (hh : h < 2) {o : E5Op} {o' : EOp} (e : narO o = some o') (s : State) : view g base h (o.exec s) = o'.exec (view g base h s) := by
  cases o with
  | bin o d a b => cases e; simp only [EOp.exec, lanes256, view_l0, view_l1]; exact view_exec hh (fun i => o.sse.eval (s.vz a i) (s.vz b i)) rfl rfl
  | shift o d a n => cases e; simp only [EOp.exec, lanes256, view_l0, view_l1]; exact view_exec hh (fun i => o.sse.eval (s.vz a i) n) rfl rfl
  | vpmadd52 o d a b => cases e; simp only [EOp.exec, view_l0, view_l1]; exact view_exec hh (fun i => madd52 o (s.vz d i) (s.vz a i) (s.vz b i)) rfl rfl
  | vpternlogq d a b n => cases e; simp only [EOp.exec, view_l0, view_l1]; exact view_exec hh (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) n) rfl rfl
  | vpsraq d a n => cases e; simp only [EOp.exec, lanes256, view_l0, view_l1]; exact view_exec hh (fun i => sraQwords (s.vz a i) n) rfl rfl
  | vmovdqa64 d a => cases e; simp only [EOp.exec, view_vy]; exact view_exec hh (fun i => s.vz a i) rfl rfl
  | vpermq d a o =>
    cases e
    simp only [EOp.exec, view_vy, E5Op.exec]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · generalize permQwords (s.vz a (2 * 0 + 1) ++ s.vz a (2 * 0)) o = x
      exact view_exec hh (X86_64.pick4 (x.extractLsb' 0 128) (x.extractLsb' 128 128) _ _) rfl (VG.Proof.Bignum.X86_64.Ifma.extract_cat x)
    · generalize permQwords (s.vz a (2 * 1 + 1) ++ s.vz a (2 * 1)) o = x
      exact view_exec hh (X86_64.pick4 _ _ (x.extractLsb' 0 128) (x.extractLsb' 128 128)) rfl (VG.Proof.Bignum.X86_64.Ifma.extract_cat x)
  | vinserti64x4 => cases e
  | vprorq => cases e

/-- Where the code runs. -/
structure At (g : Geo) (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 g.k

theorem Fr.at {s t : State} (a : Fr g base s t) (h : At g base s) : At g base t :=
  ⟨h.scr.of_keepRegs a.keep (by decide), by rw [a.gpr]; exact h.r10⟩

theorem Geo.slot_ok {s : State} (hs : At g base s) {m : MemOp} {j : Nat} (e : g.slot m = some j) :
    32 * j + 32 ≤ g.l ∧ s.ea m = off base (g.w + 64 * j) := by
  unfold Geo.slot at e
  split at e
  · rename_i o ho
    split at e
    · rename_i h
      cases e
      refine ⟨h.2.2, ?_⟩
      rw [baseOff_ok ho, hs.scr.rdi, off]; congr 2; omega
    · cases e
  · cases e

theorem view_ea (s : State) (m : MemOp) : (view g base h s).ea m = s.ea m := rfl

/-- The 32 bytes that a half loads. -/
theorem view_ld {s : State} {m : MemOp} {d : VReg} {v : BitVec 256} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 32) (e : (nmem g base h s.mem).readW (s.ea m) 256 = v) :
    exec (.evLoad d m) (view g base h s) = some ((view g base h s).setVy d v) := by
  rw [← e]
  show (State.load256 _ _).map _ = _
  rw [State.load256]
  exact (congrArg _ (ite_eq_left hr)).trans rfl

theorem cat4 (v : BitVec 512) {h : Nat} (hh : h < 2) :
    X86_64.pick4 (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128) (2 * h + 1) ++
      X86_64.pick4 (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128) (2 * h) = v.extractLsb' (256 * h) 256 := by
  rw [← VG.Proof.Bignum.X86_64.Ifma.extract_cat (v.extractLsb' (256 * h) 256), extract_extract _ _ _ _ _ (by decide), extract_extract _ _ _ _ _ (by decide)]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl

theorem ld5_ok {s : State} {d : VReg} {m m' : MemOp} {v : BitVec 512} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 64) (hv : s.mem.readW (s.ea m) 512 = v)
    (hr' : InRegions (s.rd ++ s.wr) (s.ea m') 32) (e : ∀ h < 2, (nmem g base h s.mem).readW (s.ea m') 256 = v.extractLsb' (256 * h) 256) :
    ∃ t, exec (.e5Load d m) s = some t ∧ Fr g base s t ∧ ∀ h < 2, exec (.evLoad d m') (view g base h s) = some (view g base h t) := by
  have e0 : exec (.e5Load d m) s = some (s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128)) := by
    show (State.load512 _ _).map _ = _
    rw [← hv, State.load512]
    exact (congrArg _ (ite_eq_left hr)).trans rfl
  exact ⟨_, e0, .setVz _ _ _ _ _ _, fun h hh => (view_ld hr' (e h hh)).trans (congrArg some (view_exec hh (X86_64.pick4 _ _ _ _) rfl (cat4 v hh)).symm)⟩

theorem half_read (m : Mem) (a : Addr) (h : Nat) (hh : h < 2) : (m.readW a 512).extractLsb' (256 * h) 256 = m.readW (a + BitVec.ofNat 64 (32 * h)) 256 := by
  have := readW_extract m a (w := 512) (k := 32 * h) (n := 32) (by omega)
  rwa [← Nat.mul_assoc] at this

theorem ea_di {s : State} (hs : At g base s) (o : Nat) : s.ea (at_ .rdi o) = off base o := by rw [Fe48.X86_64.ea_at, hs.scr.rdi, off]

theorem setVz_exec (o : E5Op) (s : State) : Fr g base s (o.exec s) := by
  cases o <;> exact .setVz _ _ _ _ _ _

theorem half_app (a b c d : BitVec 128) {h : Nat} (hh : h < 2) :
    (d ++ c ++ b ++ a : BitVec 512).extractLsb' (256 * h) 256 = X86_64.pick4 a b c d (2 * h + 1) ++ X86_64.pick4 a b c d (2 * h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · by_cases h1 : i < 128
    · rw [ite_eq_left (by omega), ite_eq_left h1, Nat.mul_zero, Nat.zero_add]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h1, Nat.mul_zero, Nat.zero_add]; rfl
  · by_cases h1 : i < 128
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1, show 256 * 1 + i - 128 - 128 = i by omega]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, show 256 * 1 + i - 128 - 128 - 128 = i - 128 by omega]; rfl

theorem wr_unch {w d : Nat} (m : Mem) (v : BitVec w) (h : d + w / 8 ≤ 2 ^ 64) : Unch base [(d, w / 8)] m (m.writeW (off base d) v) := fun x hx => by
  have h1 := hx _ (List.mem_singleton_self _)
  refine writeW_byte_off _ _ _ _ ?_
  simp only [off, Offset.sub_add_eq, Offset.toNat_sub_ofNat]
  have := (x - base).isLt
  simp only [ofs] at h1
  omega

theorem view_setMem {s : State} {m m' : Mem} (e : nmem g base h m = m') : view g base h (s.setMem m) = (view g base h s).setMem m' := by subst e; rfl

theorem nar1_ok (hg : g.Ok) {i i' : Instr} (e : nar1 g i = some i') {s : State} (hs : At g base s) :
    ∃ t, exec i s = some t ∧ Fr g base s t ∧ ∀ h < 2, exec i' (view g base h s) = some (view g base h t) := by
  have gk := hg.k
  have gw := hg.w
  have gn := hg.n
  cases i with
  | e5op o =>
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, rfl, setVz_exec o s, fun h hh => congrArg some (narO_ok hh h1 s).symm⟩
  | e5Load d m =>
    simp only [nar1] at e
    split at e
    · rename_i o ho
      split at e
      · rename_i h240
        cases e; subst h240
        have ea : s.ea m = off base (g.k + 240) := by rw [baseOff_ok ho, hs.r10, off, Offset.add_add]
        refine ld5_ok (by rw [ea]; exact in_rd hs.scr (by omega) (by decide)) rfl (by rw [ea]; exact in_rd hs.scr (by omega) (by decide)) fun h hh => ?_
        rw [half_read _ _ _ hh, ea, nmem_mask hg (by omega) (by omega), off, off, Offset.add_add]
      · cases e
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, ea⟩ := Geo.slot_ok hs hj
      refine ld5_ok (by rw [ea]; exact in_rd hs.scr (by omega) (by decide)) rfl (by rw [ea_di hs]; exact in_rd hs.scr (by omega) (by decide)) fun h hh => ?_
      rw [half_read _ _ _ hh, ea_di hs, nmem_slot hg h1, ea, off, off, Offset.add_add]
  | e5Store m r =>
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨h1, ea⟩ := Geo.slot_ok hs hj
    have e0 : exec (.e5Store m r) s = some (s.setMem (s.mem.writeW (off base (g.w + 64 * j + 32 * 0)) (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0))) := by
      show s.store512 _ _ = _
      rw [State.store512_eq, ea]
      exact ite_eq_left (in_wr hs.scr (by omega) (by decide))
    refine ⟨_, e0, ⟨rfl, (wr_unch _ _ (by omega)).cover ?_⟩, fun h hh => ?_⟩
    · simp only [List.mem_singleton, forall_eq, exists_eq_left]; omega
    · have w := nmem_write (base := base) hg (m := s.mem) (a := 0) (c := 2) h1 (by decide) (by decide) (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0) hh
      rw [ite_eq_left (by omega), Nat.sub_zero, half_app _ _ _ _ hh] at w
      rw [view_setMem w]
      show State.store256 _ _ _ = _
      rw [State.store256_eq, view_ea, ea_di hs]
      refine (ite_eq_left (in_wr hs.scr (by omega) (by decide))).trans ?_
      rw [view_vy]
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl
  | e5Broadcast d m => 
    simp only [nar1] at e
    split at e
    · rename_i o ho
      split at e
      · rename_i h240
        cases e
        have ea : s.ea m = off base (g.k + o) := by rw [baseOff_ok ho, hs.r10, off, Offset.add_add]
        have hr := in_rd hs.scr (d := g.k + o) (n := 32) (by omega) (by decide)
        have e0 : exec (.e5Broadcast d m) s = some (s.setVz d ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128)
            ((s.mem.readW (s.ea m) 256).extractLsb' 0 128) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128)) := by
          show (State.load256 _ _).map _ = _
          rw [State.load256, ea]
          exact (congrArg _ (ite_eq_left hr)).trans rfl
        refine ⟨_, e0, .setVz _ _ _ _ _ _, fun h hh => ?_⟩
        rw [view_ld (v := s.mem.readW (s.ea m) 256) (by rw [ea]; exact hr) (by
          have := hg.kn; have := hg.kw
          rw [ea]; exact nmem_read g (by omega) (by omega) (by omega) (by omega))]
        refine congrArg some (view_exec hh (X86_64.pick4 _ _ _ _) rfl ?_).symm
        refine Eq.trans ?_ (VG.Proof.Bignum.X86_64.Ifma.extract_cat _)
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl
      · cases e
    · cases e
  | _ => cases e

theorem nar_ok (hg : g.Ok) : ∀ {ws ns : List Instr}, nar g ws = some ns → ∀ {s : State}, At g base s →
    ∀ {Q : Nat → State → Prop}, (∀ h < 2, WP isa (.block ns) (view g base h s) (Q h)) →
    WP isa (.block ws) s fun t => Fr g base s t ∧ ∀ h < 2, Q h (view g base h t)
  | [], _, e, s, _, _, H => by
    cases e
    exact WP.block_nil ⟨.refl s, fun h hh => WP.block_nil_iff.1 (H h hh)⟩
  | i :: is, ns, e, s, hs, Q, H => by
    obtain ⟨i', h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ns', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨t, e1, f1, v1⟩ := nar1_ok hg h1 hs
    refine WP.block_cons_iff.2 ⟨t, e1, WP.mono (nar_ok hg h3 (f1.at hs) fun h hh => ?_) fun u ⟨f2, q⟩ => ⟨f1.trans f2, q⟩⟩
    obtain ⟨n, e2, w⟩ := WP.block_cons_iff.1 (H h hh)
    have e3 : some n = some (view g base h t) := e2.symm.trans (v1 h hh)
    cases e3
    exact w

end

/-! ## Programs -/

open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.Comb VG.Proof.Weierstrass.OddComb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Bignum.X86_64.Ifma (qv)

section
variable {g : Geo}

/-- `W` does in each half what `N` does. -/
structure Sim (g : Geo) (W N : Prog isa) : Prop where
  run : ∀ (base : Addr) (s : State), At g base s → ∀ (Q : Nat → State → Prop), (∀ h < 2, WP isa N (view g base h s) (Q h)) →
    WP isa W s fun t => Fr g base s t ∧ ∀ h < 2, Q h (view g base h t)

theorem Sim.seq {W W' N N' : Prog isa} (a : Sim g W N) (b : Sim g W' N') : Sim g (.seq W W') (.seq N N') := ⟨fun _ _ hs Q H =>
  WP.seq (WP.mono (a.run _ _ hs (fun h t => WP isa N' t (Q h)) fun h hh => WP.seq_iff.1 (H h hh)) fun _ ⟨f, q⟩ => WP.mono (b.run _ _ (f.at hs) Q q) fun _ ⟨f', q'⟩ => ⟨f.trans f', q'⟩)⟩

theorem Sim.app {W W' N N' : List Instr} (a : Sim g (.block W) (.block N)) (b : Sim g (.block W') (.block N')) : Sim g (.block (W ++ W')) (.block (N ++ N')) := ⟨fun _ _ hs Q H =>
  WP.block_append_iff.2 (WP.mono (a.run _ _ hs (fun h t => WP isa (.block N') t (Q h)) fun h hh => WP.block_append_iff.1 (H h hh)) fun _ ⟨f, q⟩ =>
    WP.mono (b.run _ _ (f.at hs) Q q) fun _ ⟨f', q'⟩ => ⟨f.trans f', q'⟩)⟩

theorem Sim.nar (hg : g.Ok) {ws ns : List Instr} (e : nar g ws = some ns) : Sim g (.block ws) (.block ns) := ⟨fun _ _ hs _ H => nar_ok hg e hs H⟩

theorem setVz_setVy (s : State) (d : VReg) (v : BitVec 256) (a b c e : BitVec 128) : (s.setVy d v).setVz d a b c e = s.setVz d a b c e := by
  cases d with
  | lo d =>
    simp only [State.setVy, State.setVz, State.setV, State.setZ]
    congr 1 <;> funext r <;> by_cases h : r = d <;> simp only [h, ite_true, ite_false]
  | hi d =>
    simp only [State.setVy, State.setVz, State.setZH]
    congr 1 <;> funext r <;> by_cases h : r = d <;> simp only [h, ite_true, ite_false]

/-- A word in all lanes. -/
theorem Sim.rho1 {d r : Nat} (hd : d + 8 ≤ 8192) (h1 : d + 8 ≤ g.n ∨ g.n + g.l ≤ d) (h2 : d + 8 ≤ g.w ∨ g.w + 2 * g.l ≤ d) (h3 : d + 8 ≤ g.k + 240 ∨ g.k + 272 ≤ d) :
    Sim g (.block [.evBroadcastLoad (v r) (sc d), .e5op (.vinserti64x4 (v r) (v r) (v r) 1)]) (.block [.evBroadcastLoad (v r) (sc d)]) := ⟨fun base s hs Q H => by
  have ea : s.ea (sc d) = off base d := by rw [VG.Proof.Mont.X86_64.ea_sc, hs.scr.rdi]
  have hr' := in_rd hs.scr (d := d) (n := 8) hd (by decide)
  obtain ⟨w, hw⟩ : ∃ w, s.mem.readW (off base d) 64 = w := ⟨_, rfl⟩
  have e1 : exec (.evBroadcastLoad (v r) (sc d)) s = some (s.setVy (v r) (w ++ w ++ w ++ w)) := by
    show (State.load64 _ _).map _ = _
    rw [State.load64, ea, hw]
    exact (congrArg _ (ite_eq_left hr')).trans rfl
  obtain ⟨V, hV⟩ : ∃ V : BitVec 256, w ++ w ++ w ++ w = V := ⟨_, rfl⟩
  rw [hV] at e1
  have e2 : exec (.e5op (.vinserti64x4 (v r) (v r) (v r) 1)) (s.setVy (v r) V) = some (s.setVz (v r) (lane256 V 0) (lane256 V 1) (lane256 V 0) (lane256 V 1)) := by
    refine congrArg some ?_
    show (s.setVy (v r) V).setVz (v r) ((s.setVy (v r) V).vz (v r) 0) ((s.setVy (v r) V).vz (v r) 1) (lane256 ((s.setVy (v r) V).vy (v r)) 0) (lane256 ((s.setVy (v r) V).vy (v r)) 1) = _
    rw [setVz_setVy, vy_setVy, vz_setVy _ _ _ _ (by decide), vz_setVy _ _ _ _ (by decide), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by decide), ite_eq_left (by decide)]
  refine WP.block_cons_iff.2 ⟨_, e1, WP.block_cons_iff.2 ⟨_, e2, WP.block_nil ⟨.setVz _ _ _ _ _ _, fun h hh => ?_⟩⟩⟩
  have e3 : exec (.evBroadcastLoad (v r) (sc d)) (view g base h s) = some (view g base h (s.setVz (v r) (lane256 V 0) (lane256 V 1) (lane256 V 0) (lane256 V 1))) := by
    have ev := view_exec (g := g) (base := base) (s := s) (d := v r) (v := V) hh (X86_64.pick4 (lane256 V 0) (lane256 V 1) (lane256 V 0) (lane256 V 1)) rfl (by
      refine Eq.trans ?_ (VG.Proof.Bignum.X86_64.Ifma.extract_cat V)
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl)
    refine Eq.trans ?_ (congrArg some ev.symm)
    show (State.load64 _ _).map _ = _
    rw [State.load64, view_ea, ea]
    refine (congrArg _ (ite_eq_left hr')).trans (congrArg some ?_)
    show (view g base h s).setVy _ _ = _
    rw [show (view g base h s).mem.readW (off base d) 64 = w from (nmem_read g (by omega) (by omega) (by omega) (by omega)).trans hw, hV]
  obtain ⟨n, e4, q⟩ := WP.block_cons_iff.1 (H h hh)
  cases e4.symm.trans e3
  exact WP.block_nil_iff.1 q⟩

theorem Sim.rho {n d : Nat} (hd : d + 8 * n ≤ 8192) (h1 : d + 8 * n ≤ g.n ∨ g.n + g.l ≤ d) (h2 : d + 8 * n ≤ g.w ∨ g.w + 2 * g.l ≤ d)
    (h3 : d + 8 * n ≤ g.k + 240 ∨ g.k + 272 ≤ d) : Sim g (.block (rhoZ n d)) (.block (rhoV n d)) := by
  have key : ∀ k ≤ n, Sim g (.block ((List.range k).flatMap fun i => [.evBroadcastLoad (v (n + i)) (sc (d + 8 * i)), .e5op (.vinserti64x4 (v (n + i)) (v (n + i)) (v (n + i)) 1)]))
      (.block ((List.range k).map fun i => .evBroadcastLoad (v (n + i)) (sc (d + 8 * i)))) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ _ _ _ H => WP.block_nil ⟨.refl _, fun h hh => WP.block_nil_iff.1 (H h hh)⟩⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.map_append]
      exact (ih (by omega)).app (Sim.rho1 (g := g) (d := d + 8 * k) (r := n + k) (by omega) (by omega) (by omega) (by omega))
  exact key n (Nat.le_refl n)
end

section
variable {P : Par} {m n q : Nat} {zs : List (Nat × Nat)} [NeZero m] {g : Geo} {sq ml mz : List Instr}

/-- The addition's blocks, on `zmm` registers, are right. -/
structure WideOk (P : Par) (m n : Nat) (zs : List (Nat × Nat)) [NeZero m] (g : Geo) (q : Nat) (sq ml mz : List Instr) : Prop where
  ok : g.Ok
  madd : MaddOk P m n zs q g.n sq ml
  ctx : ∀ {base : Addr} {s : State} {cst : List Nat}, cst.length ≤ 34 → Scr s base 8192 → s.gpr .r10 = base + BitVec.ofNat 64 g.k →
    (∀ i < cst.length, word s.mem base (g.k + 8 * i) = BitVec.ofNat 64 (cst.getD i 0)) → Ctx { P with cst } s
  m1 : nar g (madd1 n g.w true) = some (madd1 n g.n)
  m2 : nar g (madd2 n g.w true) = some (madd2 n g.n)
  m3 : nar g (madd3 n g.w true) = some (madd3 n g.n)
  m4 : nar g (madd4 n g.w true) = some (madd4 n g.n)
  mz : nar g mz = some ml
  q : 32 ≤ q ∧ g.n = 32 * (q - 32)
  l : 128 * n ≤ g.l

/-- What the loop's code needs. -/
structure Rd (P : Par) (g : Geo) (base : Addr) (s : State) : Prop extends At g base s where
  k : ∀ i < 30, word s.mem base (g.k + 8 * i) = BitVec.ofNat 64 (P.cst.getD i 0)

/-- The masks of the two accumulators. -/
def Mks (g : Geo) (base : Addr) (z : Nat → Bool) (m : Mem) : Prop := ∀ h < 2, ∀ i < 4, word m base (g.k + 240 + 32 * h + 8 * i) = sg (z h)

theorem Rd.ctx (H : WideOk P m n zs g q sq ml mz) {base : Addr} {s : State} (r : Rd P g base s) {z : Nat → Bool} (hz : Mks g base z s.mem) {h : Nat} (hh : h < 2) :
    Ctx (kPar P (z h)) (view g base h s) := by
  have hk := H.ok.k
  have hkn := H.ok.kn
  have hkw := H.ok.kw
  have e : (P.cst ++ List.replicate 4 (if z h then 2 ^ 64 - 1 else 0)).length = 34 := by rw [List.length_append, H.madd.len, List.length_replicate]
  refine H.ctx (base := base) (Nat.le_of_eq e) ⟨r.scr.rdi, r.scr.wr, r.scr.nowrap⟩ r.r10 fun i hi => ?_
  rw [e] at hi
  show (nmem g base h s.mem).readW (off base _) 64 = _
  by_cases h3 : i < 30
  · rw [nmem_read g (o := g.k + 8 * i) (w := 64) (by omega) (by omega) (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [H.madd.len]; exact h3), ← List.getD_eq_getElem?_getD]
    exact r.k i h3
  · rw [nmem_mask H.ok (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [H.madd.len]; omega), H.madd.len]
    refine Eq.trans ?_ ((hz h hh (i - 30) (by omega)).trans ?_)
    · show _ = s.mem.readW (off base _) 64
      congr 2; omega
    · rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with rfl | rfl | rfl | rfl <;> cases z h <;> decide

/-- An addition of each half's point, or of none; and the next ones' `R` and `P`. -/
theorem maddW_ok (H : WideOk P m n zs g q sq ml mz) {mul8 : Prog isa} (hm : mul8.inline = .block mz) {ρ : Fin m} {base : Addr} {s : State} (r : Rd P g base s) {z : Nat → Bool} (hz : Mks g base z s.mem)
    {A : Nat → J3 m} {R P' x y : Nat → Fin m} (hH : ∀ h < 2, Holds 0 n (view g base h s) (cK n q) (cX ρ (A h) (R h) (P' h) (x h) (y h))) {B : Nat → J3 m}
    (hB : ∀ h, B h = if z h then A h else (A h).next (R h) (P' h)) :
    WP isa (Comb.madd n g.w true mul8).inline s fun t => Fr g base s t ∧ ∀ h < 2, ∃ x' y', Holds 0 n (view g base h t) (cK n q)
      (cX ρ (B h) ((B h).Z * (B h).Z * (B h).Z * (y h * ρ) - (B h).Y) ((B h).Z * (B h).Z * (x h * ρ) - (B h).X) x' y') := by
  have e0 : (Comb.madd n g.w true mul8).inline = .seq (.block (madd1 n g.w true)) (.seq (.block mz) (.seq (.block (madd2 n g.w true)) (.seq (.block mz)
    (.seq (.block (madd3 n g.w true)) (.seq (.block mz) (.block (madd4 n g.w true))))))) := by rw [← hm]; rfl
  have sz := Sim.nar H.ok H.mz
  rw [e0]
  refine ((Sim.nar H.ok H.m1).seq (sz.seq ((Sim.nar H.ok H.m2).seq (sz.seq ((Sim.nar H.ok H.m3).seq (sz.seq (Sim.nar H.ok H.m4))))))).run _ _ r.toAt
    ( fun h t => ∃ x' y', Holds 0 n t (cK n q) (cX ρ (B h) ((B h).Z * (B h).Z * (B h).Z * (y h * ρ) - (B h).Y) ((B h).Z * (B h).Z * (x h * ρ) - (B h).X) x' y')) fun h hh => ?_
  exact WP.mono (madd_ok H.madd (mul4 := .block ml) rfl (r.ctx H hz hh) (hH h hh) (hB h)) fun _ ⟨_, q⟩ => q
end

/-! ## Vectors into slots -/

section
variable {g : Geo} {base : Addr} {n : Nat}

/-- The first `k` limbs of a vector are in half `h` of slot `f`. -/
structure Sv (g : Geo) (base : Addr) (n f h k : Nat) (s t : State) : Prop where
  eq : t = s.setMem t.mem
  mem : Unch base [(g.w, 2 * g.l)] s.mem t.mem
  other : ∀ h' < 2, h' ≠ h → nmem g base h' t.mem = nmem g base h' s.mem
  half : Unch base [(g.n + 32 * (n * f), 32 * n)] (nmem g base h s.mem) (nmem g base h t.mem)
  val : ∀ i < k, ∀ j < 4, word (nmem g base h t.mem) base (g.n + 32 * (n * f + i) + 8 * j) = qv s (vreg i) j

theorem saveH_ok (hg : g.Ok) {s : State} (hs : At g base s) {f h : Nat} (hf : 32 * (n * f + n) ≤ g.l) (hh : h < 2) : WP isa (.block (saveH n g.w f h)) s (Sv g base n f h n s) := by
  have hw := hg.w
  have hn := hg.n
  have key : ∀ k ≤ n, WP isa (.block ((List.range k).map fun i => .evStore (at_ .rdi (g.w + (64 * n * f + 64 * i) + 32 * h)) (v i))) s (Sv g base n f h k s) := by
    intro k
    induction k with
    | zero => exact fun _ => WP.block_nil ⟨rfl, Unch.refl _ _ _, fun _ _ _ => rfl, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t I => ?_
      have tg : t.gpr = s.gpr := by rw [I.eq]; rfl
      have ea : t.ea (at_ .rdi (g.w + (64 * n * f + 64 * k) + 32 * h)) = off base (g.w + 64 * (n * f + k) + 32 * h) := by
        rw [Fe48.X86_64.ea_at, tg, hs.scr.rdi, off, Nat.mul_add, ← Nat.mul_assoc]
      have iw : InRegions t.wr (off base (g.w + 64 * (n * f + k) + 32 * h)) 32 := by
        rw [show t.wr = s.wr by rw [I.eq]; rfl]; exact in_wr hs.scr (by omega) (by decide)
      have e0 : exec (.evStore (at_ .rdi (g.w + (64 * n * f + 64 * k) + 32 * h)) (v k)) t = some (t.setMem (t.mem.writeW (off base (g.w + 64 * (n * f + k) + 32 * h)) (t.vy (v k)))) := by
        show State.store256 _ _ _ = _
        rw [State.store256_eq, ea]
        exact ite_eq_left iw
      have w (h' : Nat) (hh' : h' < 2) := nmem_write (base := base) hg (m := t.mem) (a := h) (c := 1) (j := n * f + k) (by omega) (by omega) (by decide) (t.vy (v k)) hh'
      have wh := w h hh
      rw [ite_eq_left (by omega)] at wh
      have ev : (t.vy (v k)).extractLsb' (256 * (h - h)) 256 = t.vy (v k) := by rw [Nat.sub_self]; exact BitVec.extractLsb'_eq_self
      rw [ev] at wh
      refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨by rw [I.eq]; rfl, ?_, fun h' hh' ne => ?_, ?_, fun i hi j hj => ?_⟩⟩
      · exact (I.mem.trans (wr_unch _ _ (by omega))).cover fun w hw => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · refine Eq.trans ?_ (I.other h' hh' ne)
        exact (w h' hh').trans (ite_eq_right (by omega))
      · refine Unch.cover (Unch.trans I.half (W' := [(g.n + 32 * (n * f + k), 32)]) ?_) fun w hw => ?_
        · show Unch _ _ _ (nmem g base h (t.mem.writeW _ _))
          rw [wh]; exact wr_unch _ (t.vy (v k)) (by omega)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
          · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · show (nmem g base h (t.mem.writeW _ _)).readW _ 64 = _
        rw [wh]
        by_cases e : i = k
        · subst e
          have := readW_writeW_inside (nmem g base h t.mem) (off base (g.n + 32 * (n * f + i))) (t.vy (v i)) (k := 8 * j) (n := 8) (by omega) (by decide)
          rw [off, Offset.add_add] at this
          refine this.trans ?_
          rw [show t.vy (v i) = s.vy (v i) by rw [I.eq]; rfl]
          show _ = BitVec.extractLsb' (64 * j) 64 _
          rw [show 8 * (8 * j) = 64 * j by omega]
        · exact ((wr_unch _ (t.vy (v k)) (by omega)).word (W := [(g.n + 32 * (n * f + k), 32)]) (by simp only [List.mem_singleton, forall_eq]; omega) (by omega)).trans (I.val i (by omega) j hj)
  exact key n (Nat.le_refl n)

/-- An element of it. -/
theorem Sv.hd {m : Nat} [NeZero m] {s t : State} {f h q : Nat} (S : Sv g base n f h n s t) (hs : s.gpr .rdi = base) (hn : n ≤ 32) (hq : 32 ≤ q ∧ 32 * (q - 32) = g.n) {k u : Nat} (hk : k < 4) {x : Fin m}
    (H : Hd 0 n s ⟨0, k, u⟩ x) : Hd 0 n (view g base h t) ⟨q + n * f, k, u⟩ x := by
  have hd : (view g base h t).gpr .rdi = base := by show t.gpr .rdi = base; rw [S.eq]; exact hs
  have e : ∀ j < n, pl 0 (view g base h t) (q + n * f + j) k = pl 0 s (0 + j) k := fun j hj => by
    rw [pl_slot hd (by omega), pl_reg 0 s (by omega), show 32 * (q + n * f + j - 32) = g.n + 32 * (n * f + j) by omega, Nat.zero_add]
    exact congrArg _ (S.val j hj k hk)
  refine ⟨fun j hj => by rw [e j hj]; exact H.bd j hj, ?_⟩
  rw [← H.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-! ## The accumulators into slots of their own -/

/-- The first `k` limbs of the halves are in slots `SA` and `SB` of 32 bytes. -/
structure Sp (g : Geo) (base : Addr) (n k : Nat) (s t : State) : Prop where
  eq : t = s.setMem t.mem
  mem : Unch base [(g.n, g.l)] s.mem t.mem
  val : ∀ h < 2, ∀ i < k, ∀ j < 4, word t.mem base (g.n + 32 * (n * (1 + h) + i) + 8 * j) = qv (view g base h s) (vreg i) j

theorem st32 {s : State} {i : Instr} {m : MemOp} {d : Nat} {v : BitVec 256} (e : exec i s = s.store256 (s.ea m) v) (hm : s.ea m = off base d) (hr : InRegions s.wr (off base d) 32) (hd : d + 32 ≤ 8192) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, t = s.setMem t.mem → Unch base [(d, 32)] s.mem t.mem → (∀ j < 4, word t.mem base (d + 8 * j) = v.extractLsb' (64 * j) 64) → WP isa (.block is) t Q) : WP isa (.block (i :: is)) s Q := by
  refine WP.block_cons_iff.2 ⟨s.setMem (s.mem.writeW (off base d) v), ?_, k _ rfl (wr_unch _ v (by omega)) fun j hj => ?_⟩
  · refine Eq.trans e ?_
    rw [State.store256_eq, hm]; exact ite_eq_left hr
  · have := readW_writeW_inside s.mem (off base d) v (k := 8 * j) (n := 8) (by omega) (by decide)
    rw [off, Offset.add_add, show 8 * (8 * j) = 64 * j by omega] at this
    exact this

theorem split_ok (hg : g.Ok) {s : State} (hs : At g base s) (hl : 96 * n ≤ g.l) :
    WP isa (.block ((List.range n).flatMap fun i => [sts n g.n SA i i, .e5ExtractStore (sl n g.n SB i) (v i) 1])) s (Sp g base n n s) := by
  have hn := hg.n
  have key : ∀ k ≤ n, WP isa (.block ((List.range k).flatMap fun i => [sts n g.n SA i i, .e5ExtractStore (sl n g.n SB i) (v i) 1])) s (Sp g base n k s) := by
    intro k
    induction k with
    | zero => exact fun _ => WP.block_nil ⟨rfl, Unch.refl _ _ _, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t I => ?_
      have tg : t.gpr = s.gpr := by rw [I.eq]; rfl
      have tw : t.wr = s.wr := by rw [I.eq]; rfl
      have ea (f : Nat) (u : State) (hu : u.gpr = s.gpr) : u.ea (sl n g.n f k) = off base (g.n + 32 * (n * f + k)) := by
        show u.ea (at_ .rdi _) = _
        rw [Fe48.X86_64.ea_at, hu, hs.scr.rdi, off, Nat.mul_add, ← Nat.mul_assoc]
      have iw (f : Nat) (hf : f = 1 ∨ f = 2) : InRegions s.wr (off base (g.n + 32 * (n * f + k))) 32 := in_wr hs.scr (by rcases hf with rfl | rfl <;> omega) (by decide)
      refine st32 rfl (ea 1 t tg) (by rw [tw]; exact iw 1 (by simp)) (by omega) fun a ae ua va => ?_
      have ag : a.gpr = s.gpr := by rw [ae]; exact tg
      refine st32 (i := .e5ExtractStore (sl n g.n SB k) (v k) 1) rfl (ea 2 a ag) (by rw [show a.wr = s.wr by rw [ae]; exact tw]; exact iw 2 (by simp)) (by omega) fun b be ub vb => WP.block_nil ?_
      refine ⟨by rw [be, ae, I.eq]; rfl, ?_, fun h hh i hi j hj => ?_⟩
      · exact ((I.mem.trans ua).trans ub).cover fun w hw => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (rfl | rfl) | rfl <;> exact ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · by_cases e : i = k
        · subst e
          rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
          · have e0 : t.vy (v i) = (view g base 0 s).vy (v i) := by
              rw [I.eq, view_vy, vz_lo _ _ (by decide), vz_lo _ _ (by decide)]
              exact (VG.Proof.Bignum.X86_64.Ifma.extract_cat _).symm
            refine (ub.word (by simp only [List.mem_singleton, forall_eq]; omega) (by omega)).trans ((va j hj).trans ?_)
            rw [e0]; rfl
          · have e0 : a.vz (v i) 3 ++ a.vz (v i) 2 = (view g base 1 s).vy (v i) := by rw [ae, I.eq, view_vy]; rfl
            refine (vb j hj).trans ?_
            exact congrArg _ e0
        · have h1 : n * (1 + h) = n ∨ n * (1 + h) = n * 2 := by rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> simp
          exact (ub.word (by simp only [List.mem_singleton, forall_eq]; omega) (by omega)).trans ((ua.word (by simp only [List.mem_singleton, forall_eq]; omega) (by omega)).trans (I.val h hh i (by omega) j hj))
  exact key n (Nat.le_refl n)

end

end VG.Proof.Fe48.X86_64.Wide

/-! # The comb of multiples of the generator

The two accumulators of `Comb.lean`, for both curves. -/

namespace VG.Proof.Fe48.X86_64.Wide

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass.OddComb
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- Elements in slots, after a change elsewhere. -/
theorem hold_keep {m n : Nat} [NeZero m] {base : Addr} {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) {lo hi : Nat}
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 32 * (lo - 32) ∨ 32 * (hi - 32) ≤ w.1) {K : List Ent} (hK : ∀ a ∈ K, lo ≤ a.b ∧ a.b + n ≤ hi ∧ a.k < 4) (h0 : 32 ≤ lo ∧ hi ≤ 2 ^ 20) {x : Nat → Fin m}
    (h : Holds 0 n s K x) : Holds 0 n t K x := fun i hi' => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi')

section
variable {C : Curve} {P : Par} {n q : Nat} {zs : List (Nat × Nat)} {g : Geo} {sq ml mz : List Instr} {base : Addr}

/-- The registers that making an entry changes, and those that the loop does. -/
def eR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]
def lpR : List Reg := .rbx :: .r13 :: eR

/-- What the loop writes, with what making an entry does. -/
def lW (g : Geo) (eW : List (Nat × Nat)) : List (Nat × Nat) := (g.k + 240, 64) :: (g.w, 2 * g.l) :: eW

/-- The entry of digit `j`, over `ρ`. -/
structure En (xy : Nat → Nat → Fe C × Fe C) (ρ : Fe C) (K j : Nat) (x y : Fe C) : Prop where
  x : x * ρ = (xy j (ei K j)).1
  y : y * ρ = sgn (decide (bcar 7 K (j + 1) = 1)) (xy j (ei K j)).2

/-- `x` and `y` as two elements. -/
def pX {m : Nat} (x y : Fin m) (i : Nat) : Fin m := match i with | 0 => x | _ => y

/-- What an entry writes is elsewhere. -/
def Sep (g : Geo) (eW : List (Nat × Nat)) : Prop :=
  ∀ w ∈ eW, (w.1 + w.2 ≤ g.w ∨ g.w + 2 * g.l ≤ w.1) ∧ (w.1 + w.2 ≤ g.n ∨ g.n + g.l ≤ w.1) ∧ (w.1 + w.2 ≤ g.k ∨ g.k + 304 ≤ w.1)

/-- What `ent` does, which makes the point of digit `rbx` of `K`, with what it needs in `I`. -/
structure EntOk (P : Par) (n : Nat) (g : Geo) (base : Addr) (ent : Prog isa) (eW : List (Nat × Nat)) (I : State → Prop) (J K : Nat) (ρ : Fe C) (xy : Nat → Nat → Fe C × Fe C) : Prop where
  run : ∀ s j, j < J → Rd P g base s → I s → s.gpr .rbx = BitVec.ofNat 64 j → WP isa ent s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧
    t.gpr .r12 = sg (decide (bmag 7 K j = 0)) ∧ ∃ x y, Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ En xy ρ K j x y
  keep : ∀ s t, I s → KeepRegs lpR s t → Unch base (lW g eW) s.mem t.mem → t.syms = s.syms → I t
  sep : Sep g eW

theorem Rd.next {s t : State} (hg : g.Ok) (r : Rd P g base s) {rs : List Reg} (k : KeepRegs rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) {eW : List (Nat × Nat)} (he : Sep g eW)
    (hU : Unch base (lW g eW) s.mem t.mem) : Rd P g base t := by
  have h1 := hg.k
  have h2 := hg.kw
  refine ⟨⟨r.scr.of_keepRegs k hr.1, (k.gpr _ hr.2).trans r.r10⟩, fun i hi => ?_⟩
  rw [hU.word (fun w hw => ?_) (by omega)]
  · exact r.k i hi
  · simp only [lW, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · dsimp only; omega
    · dsimp only; omega
    · have := (he w hw).2.2; omega

theorem nm_ent {m m' : Mem} (hg : g.Ok) {eW : List (Nat × Nat)} (he : Sep g eW) (hU : Unch base eW m m') {h : Nat} (hh : h < 2) : Unch base eW (nmem g base h m) (nmem g base h m') :=
  nmem_unch hg hU (fun w hw => ⟨(he w hw).1, by have := (he w hw).2.2; omega⟩) hh

/-- What `pair` leaves in state `t`. -/
structure Pr (n q : Nat) (g : Geo) (base : Addr) (eW : List (Nat × Nat)) (K D i : Nat) (ρ : Fe C) (xy : Nat → Nat → Fe C × Fe C) (s t : State) : Prop where
  keep : KeepRegs lpR s t
  mem : Unch base ((g.w, 2 * g.l) :: eW) s.mem t.mem
  rbx : t.gpr .rbx = s.gpr .rbx
  half : ∀ h < 2, Unch base ((g.n, 32 * n) :: eW) (nmem g base h s.mem) (nmem g base h t.mem)
  r13 : t.gpr .r13 = sg (decide (bmag 7 K i = 0))
  r12 : t.gpr .r12 = sg (decide (bmag 7 K (i + D) = 0))
  ent : ∀ h < 2, ∃ x y, Holds 0 n (view g base h t) [⟨q, 0, 1⟩, ⟨q, 1, 1⟩] (pX x y) ∧ En xy ρ K (i + h * D) x y

theorem Pr.unch {eW : List (Nat × Nat)} {K D i : Nat} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} {s t : State} (p : Pr n q g base eW K D i ρ xy s t) : Unch base (lW g eW) s.mem t.mem :=
  p.mem.mono fun _ hw => List.mem_cons_of_mem _ hw

theorem mid_ok (s : State) {i D : Nat} (hD : D < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) : WP isa (.block [.mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 D))]) s fun t =>
    (t.gpr .r13 = s.gpr .r12 ∧ t.gpr .rbx = BitVec.ofNat 64 (i + D) ∧ t.mem = s.mem) ∧ KeepRegs [.r13, .rbx] s t := by
  have e := se_imm hD
  refine wpk _ ?_ rfl
  xrun [hb, e, BitVec.ofNat_add]

theorem end_ok (s : State) {i D : Nat} (hD : D < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + D)) : WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 D))]) s fun t =>
    (t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  have e := se_imm hD
  refine wpk _ ?_ rfl
  xrun [hb, e, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- An entry's half, when its vector is stored. -/
theorem half_ent (hg : g.Ok) {s a b : State} {eW : List (Nat × Nat)} (he : Sep g eW) (Ua : Unch base eW s.mem a.mem) {h : Nat} (hh : h < 2) (S : Sv g base n SE h n a b) :
    ∀ h' < 2, Unch base ((g.n, 32 * n) :: eW) (nmem g base h' s.mem) (nmem g base h' b.mem) := fun h' hh' => by
  have U := nm_ent hg he Ua hh'
  by_cases e : h' = h
  · subst e
    exact (U.trans S.half).mono (by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact List.mem_cons_of_mem _ hw
      · rw [List.mem_singleton.1 hw]; exact List.mem_cons_self)
  · rw [S.other h' hh' e]
    exact U.mono fun w hw => List.mem_cons_of_mem _ hw

theorem pair_ok (hg : g.Ok) (hq : 32 ≤ q ∧ g.n = 32 * (q - 32)) (hl : 128 * n ≤ g.l) (hn : n ≤ 32) {D J K i : Nat} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} {ent : Prog isa} {eW : List (Nat × Nat)} {I : State → Prop}
    (H : EntOk P n g base ent eW I J K ρ xy) (hD : D < 2 ^ 31) (hJ : i + D < J) {s : State} (r : Rd P g base s) (hI : I s) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (pair n g.w D ent) s (Pr n q g base eW K D i ρ xy s) := by
  unfold pair
  refine WP.seq (WP.mono_syms (H.run s i (by omega) r hI hb) fun a ⟨ka, Ua, a12, x0, y0, Ha, ha⟩ sa => ?_)
  have La : Unch base (lW g eW) s.mem a.mem := Ua.mono fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have ra := r.next hg ka (by decide) H.sep La
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (saveH_ok hg ra.toAt (f := SE) (h := 0) (by unfold SE; omega) (by decide)) fun b Sb sb => ?_
  have kb : KeepRegs [] a b := by rw [Sb.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  have Lb : Unch base (lW g eW) a.mem b.mem := Sb.mem.mono (by simp [lW])
  refine WP.mono_syms (mid_ok b hD (i := i) (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨c13, cb, cm⟩, kc⟩ sc => ?_
  have ksc : KeepRegs lpR s c := ((ka.mono (by decide)).trans (kb.mono (by simp))).trans (kc.mono (by decide))
  have Lc : Unch base (lW g eW) s.mem c.mem := by rw [cm]; exact (La.trans Lb).mono (by simp)
  have rc := r.next hg ksc (by decide) H.sep Lc
  refine WP.seq (WP.mono_syms (H.run c (i + D) hJ rc (H.keep s c hI ksc Lc (sc.trans (sb.trans sa))) cb) fun d ⟨kd, Ud, d12, x1, y1, Hd', hd⟩ sd => ?_)
  have Ld : Unch base (lW g eW) c.mem d.mem := Ud.mono fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have rd := rc.next hg kd (by decide) H.sep Ld
  rw [WP.block_append_iff]
  refine WP.mono_syms (saveH_ok hg rd.toAt (f := SE) (h := 1) (by unfold SE; omega) (by decide)) fun e Se se => ?_
  have ke : KeepRegs [] d e := by rw [Se.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  have Le : Unch base (lW g eW) d.mem e.mem := Se.mem.mono (by simp [lW])
  refine WP.mono (end_ok e hD (i := i) (by rw [ke.gpr _ (by decide), kd.gpr _ (by decide), cb])) fun t ⟨⟨tb, tm⟩, kt⟩ => ?_
  have h1 := half_ent hg H.sep Ua (by decide) Sb
  have h2 := half_ent hg H.sep Ud (by decide) Se
  rw [cm] at h2
  have kct : KeepRegs lpR c t := ((kd.mono (by decide)).trans (ke.mono (by simp))).trans (kt.mono (by decide))
  have eq0 : q + n * SE = q := rfl
  refine ⟨ksc.trans kct, ?_, by rw [tb, hb], fun h hh => ?_, ?_, ?_, fun h hh => ?_⟩
  · have U := (Ua.trans Sb.mem).trans ((cm ▸ Ud).trans Se.mem)
    rw [← tm] at U
    exact U.mono fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (hw | hw) | hw | hw
      · exact List.mem_cons_of_mem _ hw
      · rw [hw]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hw
      · rw [hw]; exact List.mem_cons_self
  · rw [tm]; exact ((h1 h hh).trans (h2 h hh)).mono fun w hw => (List.mem_append.1 hw).elim id id
  · rw [kt.gpr _ (by decide), ke.gpr _ (by decide), kd.gpr _ (by decide), c13, kb.gpr _ (by decide), a12]
  · rw [kt.gpr _ (by decide), ke.gpr _ (by decide), d12]
  · have h01 : h = 0 ∨ h = 1 := by omega
    have e1 : g.n = 32 * (q - 32) ∧ q + n ≤ 8192 := by have := hg.n; omega
    have rt : t.gpr .rdi = base := by rw [kt.gpr _ (by decide), ke.gpr _ (by decide)]; exact rd.scr.rdi
    rcases h01 with rfl | rfl
    · refine ⟨x0, y0, ?_, by rw [Nat.zero_mul]; exact ha⟩
      have U := nm_ent hg H.sep Ud (h := 0) (by decide)
      rw [cm, ← Se.other 0 (by decide) (by decide), ← tm] at U
      refine hold_keep (s := view g base 0 b) (t := view g base 0 t) (kb.gpr .rdi (by decide) |>.trans ra.scr.rdi) rt U (lo := q) (hi := q + n) (fun w hw => ?_) (by simp) (by omega) fun j hj => ?_
      · have := (H.sep w hw).2.1; omega
      · have hj : j < 2 := hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact Sb.hd ra.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Ha 0 (by decide))
        · exact Sb.hd ra.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Ha 1 (by decide))
    · refine ⟨x1, y1, ?_, by rw [Nat.one_mul]; exact hd⟩
      refine hold_keep (s := view g base 1 e) (t := view g base 1 t) (ke.gpr .rdi (by decide) |>.trans rd.scr.rdi) rt (W := []) (by show Unch base [] (nmem g base 1 e.mem) (nmem g base 1 t.mem); rw [tm]; exact Unch.refl _ _ _)
        (lo := q) (hi := q + n) (by simp) (by simp) (by omega) fun j hj => ?_
      have hj : j < 2 := hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact Se.hd rd.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Hd' 0 (by decide))
      · exact Se.hd rd.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Hd' 1 (by decide))

/-- The loop's two accumulators, with `rbx` at `i`. -/
structure LI (V : Prop) (P : Par) (n q : Nat) (g : Geo) (base : Addr) (eW : List (Nat × Nat)) (I : State → Prop) (D K : Nat) (ρ : Fe C) (s : State) (i : Nat) (t : State) : Prop where
  rdy : Rd P g base t
  ent : I t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  keep : KeepRegs lpR s t
  unch : Unch base (lW g eW) s.mem t.mem
  acc : ∃ (z : Nat → Bool) (A : Nat → J3 C.p) (R P x y : Nat → Fe C), (∀ h < 2, Holds 0 n (view g base h t) (cK n q) (cX ρ (A h) (R h) (P h) (x h) (y h))) ∧
    (i ≤ D → (t.gpr .r13 = sg (z 0) ∧ t.gpr .r12 = sg (z 1)) ∧ (V → SumZ C (bpart 7 K (i + 1)) (z 0) (A 0) (R 0) (P 0) ∧ SumZ C (upper D K i) (z 1) (A 1) (R 1) (P 1))) ∧
    (i = D + 1 → V → InvJ C (A 0).X (A 0).Y (A 0).Z (zmul (bpart 7 K (D + 1)) (G C)) ∧ InvJ C (A 1).X (A 1).Y (A 1).Z (zmul (upper D K D) (G C)))



theorem masks2_ok (hg : g.Ok) {s : State} (r : Rd P g base s) {z : Nat → Bool} (h13 : s.gpr .r13 = sg (z 0)) (h12 : s.gpr .r12 = sg (z 1)) :
    WP isa (.block putKeep) s fun t => KeepRegs [] s t ∧ Unch base [(g.k + 240, 64)] s.mem t.mem ∧ Mks g base z t.mem := by
  unfold putKeep
  have hk := hg.k
  rw [WP.block_append_iff]
  refine WP.mono (put_ok r.scr (kb := g.k) (o := 240) (by decide) (by omega) r.r10 4 (by decide)) fun a ⟨ka, Ua, wa⟩ => ?_
  refine WP.mono (put_ok (r.scr.of_keepRegs ka (by decide)) (kb := g.k) (o := 272) (by decide) (by omega) ((ka.gpr _ (by decide)).trans r.r10) 4 (by decide)) fun t ⟨kt, Ut, wt⟩ => ?_
  refine ⟨ka.trans kt, (Ua.trans Ut).cover fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩, fun h hh i hi => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [Ut.word (by simp; omega) (by omega)]; exact (wa i hi).trans h13
    · exact (wt i hi).trans ((ka.gpr _ (by decide)).trans h12)

theorem cmp_ok (s : State) {i J : Nat} (hi : i < 2 ^ 31) (hJ : J < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 J))]) s fun t => (t.zf = some (decide (i = J)) ∧ t.gpr .rbx = s.gpr .rbx ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  have e := se_imm hJ
  have e' : (BitVec.ofNat 64 i - BitVec.ofNat 64 J == 0) = decide (i = J) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.sub_eq_iff_eq_add, show (0 : BitVec 64) + BitVec.ofNat 64 J = _ from BitVec.zero_add _]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    · rintro rfl; rfl
  refine wpk _ ?_ rfl
  xrun [hb, e, e']

/-- The accumulator's elements, without the next point's. -/
def cA (n q : Nat) : List Ent := [⟨q + n, 0, 1⟩, ⟨q + n, 1, 1⟩, ⟨q + n, 2, 2⟩, ⟨q + n, 3, 4⟩, ⟨q + 2 * n, 2, 3⟩, ⟨q + 2 * n, 3, 5⟩]

theorem cK_mk {m : Nat} [NeZero m] {s : State} {ρ : Fin m} {A : J3 m} {R P x y : Fin m} (h : Holds 0 n s (cA n q) (cX ρ A R P 0 0)) (h' : Holds 0 n s [⟨q, 0, 1⟩, ⟨q, 1, 1⟩] (pX x y)) :
    Holds 0 n s (cK n q) (cX ρ A R P x y) := fun i hi => by
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h 0 (show 0 < 6 by decide)
  · exact h 1 (show 1 < 6 by decide)
  · exact h 2 (show 2 < 6 by decide)
  · exact h 3 (show 3 < 6 by decide)
  · exact h 4 (show 4 < 6 by decide)
  · exact h 5 (show 5 < 6 by decide)
  · exact h' 0 (show 0 < 2 by decide)
  · exact h' 1 (show 1 < 2 by decide)

theorem cA_of {m : Nat} [NeZero m] {s : State} {ρ : Fin m} {A : J3 m} {R P x y : Fin m} (h : Holds 0 n s (cK n q) (cX ρ A R P x y)) : Holds 0 n s (cA n q) (cX ρ A R P 0 0) := fun i hi => by
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h 0 (show 0 < 8 by decide)
  · exact h 1 (show 1 < 8 by decide)
  · exact h 2 (show 2 < 8 by decide)
  · exact h 3 (show 3 < 8 by decide)
  · exact h 4 (show 4 < 8 by decide)
  · exact h 5 (show 5 < 8 by decide)

theorem step_ok (H : WideOk P C.p n zs g q sq ml mz) {mul8 : Prog isa} (hm : mul8.inline = .block mz) (hn : n ≤ 32) {kmax : Nat} {V : Prop} {D k K i : Nat} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} {ent : Prog isa} {eW : List (Nat × Nat)} {I : State → Prop}
    (he : EntOk P n g base ent.inline eW I (2 * D + 1) K ρ xy) (hD : D < 2 ^ 30) (HV : V → Hyp2 C D kmax xy k) (hK : V → K = k + 2) {s t : State} (h1 : 1 ≤ i) (hi : i ≤ D) (L : LI V P n q g base eW I D K ρ s i t) :
    WP isa (stepD n g.w D ent mul8).inline t fun u => LI V P n q g base eW I D K ρ s (i + 1) u ∧ u.zf = some (decide (i = D)) := by
  have e0 : (stepD n g.w D ent mul8).inline = .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 (D + 1)))] : List Instr)))
    (.seq (.ite .e (.block []) (pair n g.w D ent.inline)) (.seq (madd n g.w true mul8).inline (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 (D + 1)))]))) := rfl
  obtain ⟨z, A, R, P', x, y, HA, hz, _⟩ := L.acc
  obtain ⟨⟨h13, h12⟩, hS⟩ := hz hi
  have hg := H.ok
  have hgn := hg.n
  have hgk := hg.kn
  have hql := H.q
  have hll := H.l
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (masks2_ok hg L.rdy h13 h12) fun a ⟨ka, Ua, ma⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := D + 1) (by omega) (by omega) (by rw [ka.gpr _ (by decide)]; exact L.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kab : KeepRegs lpR t b := (ka.mono (by simp)).trans ((⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩ : KeepRegs [.rbx] a b).mono (by decide))
  have Ub : Unch base [(g.k + 240, 64)] t.mem b.mem := by rw [bm]; exact Ua
  have Lb : Unch base (lW g eW) t.mem b.mem := Ub.mono (by simp [lW])
  have rb := L.rdy.next hg kab (by decide) he.sep Lb
  have Ib := he.keep t b L.ent kab Lb (sb.trans sa)
  rw [← bm] at ma
  -- the accumulators, after the masks
  have Hb : ∀ h < 2, Holds 0 n (view g base h b) (cK n q) (cX ρ (A h) (R h) (P' h) (x h) (y h)) := fun h hh =>
    hold_keep (s := view g base h t) (t := view g base h b) L.rdy.scr.rdi rb.scr.rdi (nmem_unch hg Ub (by have := hg.kw; have := hg.k; simp; omega) hh) (lo := q) (hi := q + 4 * n)
      (by simp; omega) (by simp [cK]; omega) (by omega) (HA h hh)
  -- the next points
  have N : WP isa (.ite .e (.block []) (pair n g.w D ent.inline)) b fun c => KeepRegs lpR b c ∧ Unch base (lW g eW) b.mem c.mem ∧ c.gpr .rbx = b.gpr .rbx ∧ Mks g base z c.mem ∧
      ∃ x y : Nat → Fe C, (∀ h < 2, Holds 0 n (view g base h c) (cK n q) (cX ρ (A h) (R h) (P' h) (x h) (y h))) ∧
        (i + 1 ≤ D → c.gpr .r13 = sg (decide (bmag 7 K (i + 1) = 0)) ∧ c.gpr .r12 = sg (decide (bmag 7 K (i + 1 + D) = 0)) ∧
          ∀ h < 2, En xy ρ K (i + 1 + h * D) (x h) (y h)) := by
    refine WP.ite (decide (i + 1 = D + 1)) bz (fun h => ?_) fun h => ?_
    · exact WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, rfl, ma, x, y, Hb, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
    · have h := of_decide_eq_false h
      refine WP.mono (pair_ok hg hql hll hn he (by omega) (by omega) rb Ib bb) fun c p => ?_
      have hx := fun h (hh : h < 2) => p.ent h hh
      obtain ⟨x0, y0, E0, e0⟩ := hx 0 (by decide)
      obtain ⟨x1, y1, E1, e1⟩ := hx 1 (by decide)
      have rc := rb.next hg p.keep (by decide) he.sep p.unch
      have K' (h : Nat) (hh : h < 2) {x y : Fe C} (E : Holds 0 n (view g base h c) [⟨q, 0, 1⟩, ⟨q, 1, 1⟩] (pX x y)) : Holds 0 n (view g base h c) (cK n q) (cX ρ (A h) (R h) (P' h) x y) :=
        cK_mk (hold_keep (s := view g base h b) (t := view g base h c) rb.scr.rdi rc.scr.rdi (p.half h hh) (lo := q + n) (hi := q + 4 * n) (fun w hw => by
          rcases List.mem_cons.1 hw with rfl | hw
          · dsimp only; omega
          · have := (he.sep w hw).2.1; omega) (by simp [cA]; omega) (by omega) (cA_of (Hb h hh))) E
      refine ⟨p.keep, p.unch, p.rbx, fun h hh j hj => ?_, fun h => if h = 0 then x0 else x1, fun h => if h = 0 then y0 else y1, fun h hh => ?_, fun _ => ⟨p.r13, p.r12, fun h hh => ?_⟩⟩
      · rw [p.mem.word (fun w hw => ?_) (by have := hg.k; omega)]
        · exact ma h hh j hj
        · have := hg.kw
          rcases List.mem_cons.1 hw with rfl | hw
          · dsimp only; omega
          · have := (he.sep w hw).2.2; omega
      · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · exact K' 0 hh E0
        · exact K' 1 hh E1
      · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · exact e0
        · exact e1
  refine WP.seq (WP.mono_syms N fun c ⟨kc, Uc, cb, mc, x', y', Hc, hc⟩ sc => ?_)
  have rc := rb.next hg kc (by decide) he.sep Uc
  obtain ⟨B, hB⟩ : ∃ B : Nat → J3 C.p, ∀ h, B h = if z h then A h else (A h).next (R h) (P' h) := ⟨_, fun _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddW_ok H hm rc mc Hc hB) fun d ⟨fd, Hd'⟩ sd => ?_)
  obtain ⟨x0, y0, D0⟩ := Hd' 0 (by decide)
  obtain ⟨x1, y1, D1⟩ := Hd' 1 (by decide)
  have Ld : Unch base (lW g eW) c.mem d.mem := fd.mem.mono (by simp [lW])
  have db : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [fd.gpr, cb]; exact bb
  refine WP.mono_syms (cmp_ok d (i := i + 1) (J := D + 1) (by omega) (by omega) db) fun e ⟨⟨ez, eb, em⟩, ke⟩ se => ?_
  have kbe : KeepRegs lpR b e := (kc.trans (fd.keep.mono (by simp))).trans (ke.mono (by decide))
  have Le : Unch base (lW g eW) b.mem e.mem := by rw [em]; exact (Uc.trans Ld).mono (by simp)
  have re := rb.next hg kbe (by decide) he.sep Le
  refine ⟨⟨re, he.keep b e Ib kbe Le (se.trans (sd.trans sc)), eb.trans db, (L.keep.trans kab).trans kbe, ((L.unch.trans Lb).trans Le).mono (by simp),
    fun h => decide (bmag 7 K (i + 1 + h * D) = 0), B, fun h => (B h).Z * (B h).Z * (B h).Z * (y' h * ρ) - (B h).Y, fun h => (B h).Z * (B h).Z * (x' h * ρ) - (B h).X, fun h => if h = 0 then x0 else x1, fun h => if h = 0 then y0 else y1, fun h hh => ?_, fun h => ?_, fun h v => ?_⟩, ?_⟩
  · refine hold_keep (s := view g base h d) (t := view g base h e) (fd.gpr ▸ rc.scr.rdi) re.scr.rdi (W := []) (by show Unch base [] (nmem g base h d.mem) (nmem g base h e.mem); rw [em]; exact Unch.refl _ _ _)
      (lo := q) (hi := q + 4 * n) (by simp) (by simp [cK]; omega) (by omega) ?_
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact D0
    · exact D1
  · obtain ⟨c13, c12, E⟩ := hc h
    refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
    · dsimp only; rw [ke.gpr _ (by decide), fd.gpr, c13, Nat.zero_mul, Nat.add_zero]
    · dsimp only; rw [ke.gpr _ (by decide), fd.gpr, c12, Nat.one_mul]
    · obtain ⟨S0, S1⟩ := hS v
      have Hv := HV v
      obtain rfl := hK v
      have S0 : InvJ C (B 0).X (B 0).Y (B 0).Z (zmul (bpart 7 (k + 2) (i + 1)) (G C)) := by rw [hB]; exact S0
      have S1 : InvJ C (B 1).X (B 1).Y (B 1).Z (zmul (upper D (k + 2) i) (G C)) := by rw [hB]; exact S1
      have e0 := E 0 (by decide)
      have e1 := E 1 (by decide)
      have n0 := Hv.hyp.next (i := i) (by omega) S0
      have n1 := Hv.next (i := i) (by omega) S1
      dsimp only
      rw [e0.x, e0.y, e1.x, e1.y, Nat.zero_mul, Nat.one_mul]
      exact ⟨n0, by rw [show i + 1 + D = D + 1 + i by omega]; exact n1⟩
  · have e : i = D := by omega
    subst e
    exact ⟨by rw [hB]; exact (hS v).1, by rw [hB]; exact (hS v).2⟩
  · rw [ez]; exact congrArg some (decide_eq_decide.2 (by omega))

theorem loop_ok (H : WideOk P C.p n zs g q sq ml mz) {mul8 : Prog isa} (hm : mul8.inline = .block mz) (hn : n ≤ 32) {kmax : Nat} {V : Prop} {D k K : Nat} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} {ent : Prog isa} {eW : List (Nat × Nat)} {I : State → Prop}
    (he : EntOk P n g base ent.inline eW I (2 * D + 1) K ρ xy) (hD : 1 ≤ D ∧ D < 2 ^ 30) (HV : V → Hyp2 C D kmax xy k) (hK : V → K = k + 2) {s t : State} (L : LI V P n q g base eW I D K ρ s 1 t) :
    WP isa (.loop (stepD n g.w D ent mul8).inline .ne) t (LI V P n q g base eW I D K ρ s (D + 1)) :=
  countLoop_ok (Inv := fun r t => LI V P n q g base eW I D K ρ s (D + 1 - r) t) (n := D)
    (fun r t h1 h2 hi => WP.mono (step_ok H hm hn he hD.2 HV hK (by omega) (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show D + 1 - (r - 1) = D + 1 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) hD.1 (by rw [Nat.add_sub_cancel_left]; exact L)

/-! ## The sum -/

/-- The two accumulators' elements in slots `SA` and `SB`. -/
def uK (n q : Nat) : List Ent := [⟨q + n, 0, 1⟩, ⟨q + n, 1, 1⟩, ⟨q + n, 2, 2⟩, ⟨q + n, 3, 4⟩, ⟨q + 2 * n, 0, 1⟩, ⟨q + 2 * n, 1, 1⟩, ⟨q + 2 * n, 2, 2⟩, ⟨q + 2 * n, 3, 4⟩]
/-- An accumulator's, when its vector is loaded. -/
def ldO : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, t1 2⟩, ⟨0, 3, t1 3⟩]
def u0O (n q : Nat) : List Out := [⟨0, 0, t1 3⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 7⟩, ⟨0, 3, t1 6⟩, ⟨n, 0, t1 4⟩, ⟨n, 1, t1 5⟩, ⟨n, 2, t1 0⟩, ⟨n, 3, t1 1⟩,
  ⟨q + n, 0, t1 0⟩, ⟨q + n, 1, t1 1⟩, ⟨q + 2 * n, 0, t1 4⟩, ⟨q + 2 * n, 1, t1 5⟩]
def dP : List Tm := [⟨2, 1, false⟩, ⟨0, 1, true⟩]
def dR : List Tm := [⟨3, 1, false⟩, ⟨1, 1, true⟩]
def u1O (n q : Nat) : List Out := [⟨0, 0, dP⟩, ⟨0, 1, dR⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 5⟩, ⟨n, 0, dP⟩, ⟨n, 1, dR⟩, ⟨n, 2, t1 6⟩, ⟨n, 3, t1 7⟩,
  ⟨q + 3 * n, 0, t1 0⟩, ⟨q + 3 * n, 1, t1 1⟩, ⟨q, 0, dP⟩, ⟨q, 1, dR⟩]
def u2O (n q : Nat) : List Out := [⟨0, 0, t1 6⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 2⟩, ⟨n, 0, t1 0⟩, ⟨n, 1, t1 8⟩, ⟨n, 2, t1 0⟩, ⟨n, 3, t1 0⟩,
  ⟨q + n, 3, t1 3⟩, ⟨q + 3 * n, 1, t1 5⟩, ⟨q, 1, t1 7⟩]
def dX : List Tm := [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 2, true⟩]
def u3O (n q : Nat) : List Out := [⟨0, 0, t1 6⟩, ⟨0, 1, t1 5⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 6⟩, ⟨n, 0, [⟨2, 3, false⟩, ⟨1, 1, true⟩, ⟨0, 1, false⟩]⟩, ⟨n, 1, t1 0⟩, ⟨n, 2, t1 0⟩, ⟨n, 3, t1 0⟩,
  ⟨q + 2 * n, 0, dX⟩, ⟨q + 2 * n, 3, t1 3⟩]
def u4O (n : Nat) : List Out := [⟨0, 0, t1 4⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩]⟩, ⟨0, 2, t1 5⟩, ⟨0, 3, t1 5⟩, ⟨n, 0, t1 2⟩, ⟨n, 1, t1 5⟩, ⟨n, 2, t1 2⟩, ⟨n, 3, t1 2⟩]
def uA (n q base : Nat) : List Blk := [.lin (u0O n q) (sum0 n base), .mul, .lin (u1O n q) (sum1 n base), .mul]
def uB (n q base : Nat) : List Blk := [.lin (u2O n q) (sum2 n base), .mul, .lin (u3O n q) (sum3 n base), .mul, .lin (u4O n) (sum4 n base), .mul]
/-- What is known between the two. -/
def uM (n q : Nat) : List Ent := one4 ++ [⟨q + 3 * n, 0, 1⟩, ⟨q + 3 * n, 1, 1⟩, ⟨q, 0, 2⟩, ⟨q, 1, 2⟩]

/-- What each curve checks of the sum. -/
structure SumOk (P : Par) (n q : Nat) (zs : List (Nat × Nat)) (g : Geo) : Prop where
  pz : P.zs = [(g.n, g.l)]
  nar : Wide.nar g ((List.range n).map fun i => ld true n g.w i SA i) = some ((List.range n).map fun i => ld false n g.n i SA i)
  ld : linChk P n (cK n q) ldO ((List.range n).map fun i => Comb.ld false n g.n i SA i) = some ()
  le : LeK (outK (cK n q) ldO (nn n)) [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 4⟩]
  a : Run P n n zs (uK n q) (uA n q g.n) (uM n q)
  b : Run P n n zs (uM n q ++ ([⟨n, 1, 1⟩] : List Ent)) (uB n q g.n) one4

/-- The limbs of `ρ`. -/
structure RhoL (m n : Nat) [NeZero m] (ρ : Fin m) (L : Nat → Nat) : Prop where
  lt : ∀ i < n, L i < 2 ^ 48
  val : ofI m (numL (fun j => (L j : Int)) n) = ρ

/-- They are at `d`. -/
def RhoM (n d : Nat) (L : Nat → Nat) (base : Addr) (m : Mem) : Prop := ∀ i < n, word m base (d + 8 * i) = BitVec.ofNat 64 (L i)

theorem rhoB_ok {s : State} (hs : Scr s base 8192) {N d : Nat} {L : Nat → Nat} (hN : 2 * N ≤ 32) (hd : d + 8 * N ≤ 8192) (hr : RhoM N d L base s.mem) : ∀ n ≤ N,
    WP isa (.block ((List.range n).map fun i => .evBroadcastLoad (VG.Impl.Fe48.X86_64.v (N + i)) (VG.Impl.Mont.X86_64.sc (d + 8 * i)))) s fun t =>
      (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ (∀ i < n, ∀ k < 4, VG.Proof.Bignum.X86_64.Ifma.qv t (vreg (N + i)) k = BitVec.ofNat 64 (L i)) ∧
        ∀ r < N, ∀ k, VG.Proof.Bignum.X86_64.Ifma.qv t (vreg r) k = VG.Proof.Bignum.X86_64.Ifma.qv s (vreg r) k
  | 0, _ => WP.block_nil ⟨⟨rfl, rfl, rfl, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl⟩
  | n + 1, hn => by
    have nw := hs.nowrap
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (rhoB_ok hs hN hd hr n (by omega)) fun t ⟨⟨tg, tm, td, tw⟩, hi, ho⟩ => ?_
    have e : t.ea (VG.Impl.Mont.X86_64.sc (d + 8 * n)) = off base (d + 8 * n) := by rw [VG.Proof.Mont.X86_64.ea_sc, tg, hs.rdi]
    refine wbcast (by omega) (by
      rw [e, td, tw]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by omega) (by decide)⟩) fun u q => WP.block_nil ?_
    refine ⟨⟨q.gpr.trans tg, q.mem.trans tm, q.rd.trans td, q.wr.trans tw⟩, fun i hi' k hk => ?_, fun r hr k => ?_⟩
    · by_cases h : i = n
      · subst h
        rw [q.new k hk, e, tm]; exact hr i (by omega)
      · rw [q.old _ (by omega) (by omega)]; exact hi i (by omega) k hk
    · rw [q.old _ (by omega) (by omega)]; exact ho r hr k

theorem rhoV_ok {m : Nat} [NeZero m] {s : State} (hs : Scr s base 8192) {d : Nat} {ρ : Fin m} {L : Nat → Nat} (hN : 2 * n ≤ 32) (hd : d + 8 * n ≤ 8192) (hL : RhoL m n ρ L) (hr : RhoM n d L base s.mem)
    {K : List Ent} (hK : ∀ a ∈ K, a.b = 0 ∨ 32 ≤ a.b) {x : Nat → Fin m} (H : Holds 0 n s K x) :
    WP isa (.block (rhoV n d)) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧ Holds 0 n t K x ∧ ∀ k < 4, Hd 0 n t ⟨n, k, 1⟩ ρ := by
  refine WP.mono (rhoB_ok hs hN hd hr n (Nat.le_refl _)) fun t ⟨⟨tg, tm, td, tw⟩, hi, ho⟩ => ⟨⟨tg, tm, td, tw⟩, fun i hi' => ?_, fun k hk => ?_⟩
  · have h' := H i hi'
    have ha : K.getD i .zero ∈ K := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _
    have hb := hK _ ha
    generalize K.getD i .zero = a at *
    have e' : ∀ j < n, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
      rcases hb with hb | hb
      · rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega)]; exact congrArg BitVec.toInt (ho _ (by omega) _)
      · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), tm, tg]
    exact ⟨fun j hj => by rw [e' j hj]; exact h'.bd j hj, by rw [← h'.val]; exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))⟩
  · have hv : ∀ i < n, (envOf t).v (n + i) k = (L i : Int) := fun i hi' => by
      have hlt := hL.lt i hi'
      have e : (BitVec.ofNat 64 (L i)).toNat = L i := by rw [BitVec.toNat_ofNat]; omega
      have : (envOf t).v (n + i) k = (VG.Proof.Bignum.X86_64.Ifma.qv t (vreg (n + i)) k).toInt := rfl
      rw [this, hi i hi' k hk, toInt48 (by rw [e]; exact hlt), e]
    refine (hd_reg (by omega)).2 ⟨fun j hj => by rw [hv j hj]; have := hL.lt j hj; have := le_un n; omega, ?_⟩
    rw [← hL.val]
    exact congrArg _ (sumL_congr fun j hj => hv j (List.mem_range.1 hj))

theorem Rd.ctx0 {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) {s : State} (r : Rd P g base s) : Ctx P s :=
  H.ctx (cst := P.cst) (by rw [H.madd.len]; decide) r.scr r.r10 fun i hi => r.k i (by rw [← H.madd.len]; exact hi)

theorem Rd.ctxV {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) {s : State} (r : Rd P g base s) (h : Nat) : Ctx P (view g base h s) :=
  H.ctx (cst := P.cst) (base := base) (by rw [H.madd.len]; decide) ⟨r.scr.rdi, r.scr.wr, r.scr.nowrap⟩ r.r10 fun i hi => by
    have hk := H.ok.k
    have hkn := H.ok.kn
    have hkw := H.ok.kw
    have hi : i < 30 := by rw [← H.madd.len]; exact hi
    refine Eq.trans ?_ (r.k i hi)
    exact nmem_read g (o := g.k + 8 * i) (w := 64) (by omega) (by omega) (by omega) (by omega)

/-- Half `h`'s registers, after the stores into slots of their own. -/
theorem Sp.hd {m : Nat} [NeZero m] {s t : State} (S : Sp g base n n s t) (hs : s.gpr .rdi = base) (hn : n ≤ 32) (hq : 32 ≤ q ∧ g.n = 32 * (q - 32)) {h k u : Nat} (hh : h < 2) (hk : k < 4) {x : Fin m}
    (H : Hd 0 n (view g base h s) ⟨0, k, u⟩ x) : Hd 0 n t ⟨q + n * (1 + h), k, u⟩ x := by
  have hd : t.gpr .rdi = base := by rw [S.eq]; exact hs
  have e : ∀ j < n, pl 0 t (q + n * (1 + h) + j) k = pl 0 (view g base h s) (0 + j) k := fun j hj => by
    rw [pl_slot hd (by omega), pl_reg 0 _ (by omega), show 32 * (q + n * (1 + h) + j - 32) = g.n + 32 * (n * (1 + h) + j) by omega, Nat.zero_add]
    exact congrArg _ (S.val h hh j hj k hk)
  refine ⟨fun j hj => by rw [e j hj]; exact H.bd j hj, ?_⟩
  rw [← H.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- The accumulators' elements. -/
def uX {m : Nat} (ρ : Fin m) [NeZero m] (A B : J3 m) (i : Nat) : Fin m := if i < 4 then cX ρ A 0 0 0 0 i else cX ρ B 0 0 0 0 (i - 4)

theorem part_ok {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) (U : SumOk P n q zs g) (hn : n ≤ 32) {ρ : Fin m} {s : State} (r : Rd P g base s) {A : Nat → J3 m} {R P' x y : Nat → Fin m}
    (hH : ∀ h < 2, Holds 0 n (view g base h s) (cK n q) (cX ρ (A h) (R h) (P' h) (x h) (y h))) :
    WP isa (.block (part2 n g.n g.w)) s fun t => (KeepRegs [] s t ∧ Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem t.mem) ∧ Holds 0 n t (uK n q) (uX ρ (A 0) (A 1)) := by
  have hg := H.ok
  have hl := H.l
  have hal := H.madd.al
  unfold part2
  rw [WP.block_append_iff]
  refine WP.mono ((Sim.nar hg U.nar).run base s r.toAt (fun h t => Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 4⟩] (cX ρ (A h) 0 0 0 0)) fun h hh => ?_) fun a ⟨fa, Ha⟩ => ?_
  · refine WP.mono (lin_ok (x := cX ρ (A h) (R h) (P' h) (x h) (y h)) (by rw [hal]; decide) (r.ctxV H h) (by rw [hal]; exact hH h hh) U.ld) fun t ⟨_, ht⟩ => ?_
    rw [hal] at ht
    refine holds_le ht U.le fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact one_term _ _
  · refine WP.mono (split_ok hg (fa.at r.toAt) (by omega)) fun t S => ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
    · exact fa.keep.trans (by rw [S.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩)
    · exact (fa.mem.trans S.mem).mono (by simp)
    · have hi : i < 8 := hi
      have hd := fa.gpr ▸ r.scr.rdi
      have S0 := fun k (hk : k < 4) u x => S.hd (m := m) hd hn H.q (h := 0) (k := k) (u := u) (x := x) (by decide) hk
      have S1 := fun k (hk : k < 4) u x => S.hd (m := m) hd hn H.q (h := 1) (k := k) (u := u) (x := x) (by decide) hk
      rw [Nat.add_zero, Nat.mul_one] at S0
      rw [show n * (1 + 1) = 2 * n by omega] at S1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact S0 0 (by decide) _ _ (Ha 0 (by decide) 0 (show 0 < 4 by decide))
      · exact S0 1 (by decide) _ _ (Ha 0 (by decide) 1 (show 1 < 4 by decide))
      · exact S0 2 (by decide) _ _ (Ha 0 (by decide) 2 (show 2 < 4 by decide))
      · exact S0 3 (by decide) _ _ (Ha 0 (by decide) 3 (show 3 < 4 by decide))
      · exact S1 0 (by decide) _ _ (Ha 1 (by decide) 0 (show 0 < 4 by decide))
      · exact S1 1 (by decide) _ _ (Ha 1 (by decide) 1 (show 1 < 4 by decide))
      · exact S1 2 (by decide) _ _ (Ha 1 (by decide) 2 (show 2 < 4 by decide))
      · exact S1 3 (by decide) _ _ (Ha 1 (by decide) 3 (show 3 < 4 by decide))

/-- The elements of the sum, by powers of `ρ`. -/
def sX {m : Nat} [NeZero m] (ρ : Fin m) (A : J3 m) (i : Nat) : Fin m :=
  match i with
  | 0 => ρ * ρ * ρ * ρ * (ρ * ρ * ρ * ρ) * (A.X * (A.Z * A.Z * A.Z))
  | 1 => ρ * ρ * ρ * ρ * (ρ * ρ * ρ * ρ) * (A.Y * (A.Z * A.Z))
  | _ => ρ * (ρ * ρ * ρ * ρ * (ρ * ρ * ρ * ρ)) * (A.Z * A.Z * (A.Z * A.Z * A.Z))

theorem sumX {m : Nat} [NeZero m] (n q base : Nat) (ρ : Fin m) (A B : J3 m) {x : Nat → Fin m} (h : ∀ i < 8, x i = seqX (uX ρ A B) (uA n q base) i) (h8 : x 8 = ρ) :
    ∀ i < 4, seqX x (uB n q base) i = sX ρ (A.add B) i := fun i hi => by
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X', Y', Z'⟩ := B
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  clear h
  simp only [uA, seqX, Blk.val, outX, u0O, u1O, t1, dP, dR, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, uX, cX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
    ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  all_goals
    simp only [uB, seqX, Blk.val, outX, u2O, u3O, u4O, t1, dX, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, sX, J3.add, jacAddF]
  all_goals grind -lia

theorem sum_ok {m : Nat} [NeZero m] (H : WideOk P m n zs g q sq ml mz) (U : SumOk P n q zs g) (hn : 2 * n ≤ 32) {mul4 : Prog isa} (hm : mul4.inline = .block ml) {ρ : Fin m} {L : Nat → Nat} (hL : RhoL m n ρ L) {d : Nat}
    (hd : d + 8 * n ≤ 8192) (hd1 : d + 8 * n ≤ g.n ∨ g.n + g.l ≤ d) (hd2 : d + 8 * n ≤ g.w ∨ g.w + 2 * g.l ≤ d)
    {s : State} (r : Rd P g base s) (hr : RhoM n d L base s.mem) {A : Nat → J3 m} {R P' x y : Nat → Fin m} (hH : ∀ h < 2, Holds 0 n (view g base h s) (cK n q) (cX ρ (A h) (R h) (P' h) (x h) (y h))) :
    WP isa (sum n g.n mul4 g.w d).inline s fun t => (KeepRegs [] s t ∧ Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem t.mem) ∧ Holds 0 n t one4 (sX ρ ((A 0).add (A 1))) := by
  have e0 : (sum n g.n mul4 g.w d).inline = .seq (.block (part2 n g.n g.w ++ sum0 n g.n)) (.seq (.block ml) (.seq (.block (sum1 n g.n)) (.seq (.block ml) (.seq (.block (rhoV n d ++ sum2 n g.n))
    (.seq (.block ml) (.seq (.block (sum3 n g.n)) (.seq (.block ml) (.seq (.block (sum4 n g.n)) (.block ml))))))))) := by rw [← hm]; rfl
  have hg := H.ok
  have hal := H.madd.al
  have h0 : P.al < 32 := by rw [hal]; decide
  have hkn := hg.kn
  have hkw := hg.kw
  have hk := hg.k
  have rd {t : State} (k : KeepRegs [] s t) (hU : Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem t.mem) : Rd P g base t :=
    ⟨⟨r.scr.of_keepRegs k (by decide), (k.gpr _ (by decide)).trans r.r10⟩, fun i hi => by rw [hU.word (by simp; omega) (by omega)]; exact r.k i hi⟩
  have vs {u v : State} (hu : u.gpr .rdi = base) (w : Vs P u v) : KeepRegs [] u v ∧ Unch base [(g.w, 2 * g.l), (g.n, g.l)] u.mem v.mem := by
    have := w.mem; rw [hu, U.pz] at this
    exact ⟨⟨fun _ _ => by rw [w.gpr], w.rd, w.wr⟩, this.mono (by simp)⟩
  have tr {u v w : Mem} (a : Unch base [(g.w, 2 * g.l), (g.n, g.l)] u v) (b : Unch base [(g.w, 2 * g.l), (g.n, g.l)] v w) : Unch base [(g.w, 2 * g.l), (g.n, g.l)] u w := (a.trans b).mono (by simp)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (part_ok H U (by omega) r hH) fun a ⟨⟨ka, Ua⟩, Ha⟩ => ?_
  have ra := rd ka Ua
  have h1 := run_ok H.madd.fld h0 U.a (ra.ctx0 H) (by rw [hal]; exact Ha) (y := seqX (uX ρ (A 0) (A 1)) (uA n q g.n)) (fun _ _ => rfl)
  rw [hal] at h1
  refine WP.mono (WP.seq_iff.1 h1) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono h fun b ⟨vb, _, Hb⟩ => WP.seq ?_)))
  obtain ⟨kb, Ub⟩ := vs ra.scr.rdi vb
  have ksb := ka.trans kb
  have Usb := tr Ua Ub
  have rb := rd ksb Usb
  rw [WP.block_append_iff]
  refine WP.mono (rhoV_ok rb.scr hn hd hL (fun i hi => by rw [Usb.word (by simp; omega) (by omega)]; exact hr i hi) (by have := H.q; simp [uM, one4]; omega) Hb) fun c ⟨⟨cg, cm, cd, cw⟩, Hc, Hρ⟩ => ?_
  have kbc : KeepRegs [] b c := ⟨fun _ _ => by rw [cg], cd, cw⟩
  have ksc := ksb.trans kbc
  have Usc : Unch base [(g.w, 2 * g.l), (g.n, g.l)] s.mem c.mem := by rw [cm]; exact Usb
  have rc := rd ksc Usc
  have Hc' := Holds.mk Hc (K' := [⟨n, 1, 1⟩]) (y := fun _ => ρ) fun i hi => by
    have : i = 0 := Nat.lt_one_iff.1 hi
    subst this; exact Hρ 1 (by decide)
  have h2 := run_ok H.madd.fld h0 U.b (rc.ctx0 H) (by rw [hal]; exact Hc') (fun _ _ => rfl)
  rw [hal] at h2
  refine WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.mono h fun t ⟨vt, _, Ht⟩ => ?_))))
  obtain ⟨kt, Ut⟩ := vs rc.scr.rdi vt
  refine ⟨⟨ksc.trans kt, tr Usc Ut⟩, fun i hi => ?_⟩
  have hi : i < 4 := hi
  rw [← sumX n q g.n ρ (A 0) (A 1) ?_ ?_ i hi]
  · exact Ht i hi
  · exact fun j hj => ite_eq_left hj
  · rfl

/-! ## The start -/

/-- `start1` and `start2` on one half. -/
def startN1 (n base : Nat) : List Instr := limbs n [ms false 31 12] fun i =>
  [Comb.ld false n base i SE i, Comb.ld false n base (2 * n) ST i, pm false (2 * n) (2 * n) 0 0 1 0, Impl.Fe48.X86_64.Comb.bd false i (2 * n) 31]
def startN2 (n base : Nat) : List Instr := limbs n [ms false 31 3] fun i =>
  [pm false (2 * n) i 1 1 1 0, su false (2 * n) (2 * n) i, Comb.st false n base SB i (2 * n), Impl.Fe48.X86_64.Comb.bd false i (n + i) 31, Comb.st false n base SA i i]

def eK (q : Nat) : List Ent := [⟨q, 0, 1⟩, ⟨q, 1, 1⟩]
def rK (n : Nat) : List Ent := [⟨n, 0, 1⟩, ⟨n, 1, 1⟩, ⟨n, 2, 1⟩, ⟨n, 3, 1⟩]
def s1O (q : Nat) : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, t1 3⟩, ⟨0, 3, t1 2⟩, ⟨q, 0, t1 0⟩, ⟨q, 1, t1 1⟩]
def s2O (n q : Nat) : List Out := [⟨q + n, 0, t1 6⟩, ⟨q + n, 1, t1 7⟩, ⟨q + n, 2, t1 2⟩, ⟨q + n, 3, t1 3⟩, ⟨q + 2 * n, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩]⟩,
  ⟨q + 2 * n, 3, [⟨0, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨q, 0, t1 4⟩, ⟨q, 1, t1 5⟩]

/-- What each curve checks of the start. -/
structure StartOk (P : Par) (n q : Nat) (zs : List (Nat × Nat)) (g : Geo) : Prop where
  n1 : nar g (start1 n g.w) = some (startN1 n g.n)
  n2 : nar g (start2 n g.w) = some (startN2 n g.n)
  c1 : linChk P n (eK q ++ eK (q + 3 * n)) (s1O q) (startN1 n g.n) = some ()
  l1 : LeK (outK (eK q ++ eK (q + 3 * n)) (s1O q) (nn n)) (one4 ++ eK q)
  c2 : linChk P n ((one4 ++ eK q) ++ rK n) (s2O n q) (startN2 n g.n) = some ()
  l2 : LeK (outK ((one4 ++ eK q) ++ rK n) (s2O n q) (nn n)) (cK n q)
  mul : Run P n n zs ((one4 ++ rK n) ++ eK q) [.mul] (one4 ++ eK q)

/-- After `start1`. -/
def fX {m : Nat} (x y x' y' : Fin m) (i : Nat) : Fin m := match i with | 0 => x' | 1 => y' | 2 => y | 3 => x | 4 => x' | _ => y'

theorem Rd.view {s : State} (hg : g.Ok) (r : Rd P g base s) (h : Nat) : Rd P g base (view g base h s) :=
  ⟨⟨⟨r.scr.rdi, r.scr.wr, r.scr.nowrap⟩, r.r10⟩, fun i hi => by
    have hk := hg.k
    have hkn := hg.kn
    have hkw := hg.kw
    refine Eq.trans ?_ (r.k i hi)
    exact nmem_read g (o := g.k + 8 * i) (w := 64) (by omega) (by omega) (by omega) (by omega)⟩

section
variable {m : Nat} [NeZero m] {ρ : Fin m} {L : Nat → Nat} {d : Nat}

/-- What the narrow blocks need, and keep. -/
structure Nd (P : Par) (n d : Nat) (L : Nat → Nat) (g : Geo) (base : Addr) (s : State) : Prop extends Rd P g base s where
  rho : RhoM n d L base s.mem

/-- `ρ`'s limbs are elsewhere. -/
structure Dr (n d : Nat) (g : Geo) : Prop where
  dz : d + 8 * n ≤ 8192
  dn : d + 8 * n ≤ g.n ∨ g.n + g.l ≤ d
  dw : d + 8 * n ≤ g.w ∨ g.w + 2 * g.l ≤ d
  dk : d + 8 * n ≤ g.k ∨ g.k + 304 ≤ d

theorem Nd.next (hg : g.Ok) (hd : Dr n d g) {s t : State} (r : Nd P n d L g base s) (k : t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr) (hU : Unch base [(g.n, g.l)] s.mem t.mem) : Nd P n d L g base t := by
  have hk := hg.k
  have hkn := hg.kn
  have k0 : KeepRegs [] s t := ⟨fun _ _ => by rw [k.1], k.2.1, k.2.2⟩
  have h1 := hd.dn
  have h2 := hd.dz
  exact ⟨⟨⟨r.scr.of_keepRegs k0 (by decide), by rw [k.1]; exact r.r10⟩, fun i hi => by rw [hU.word (by simp; omega) (by omega)]; exact r.k i hi⟩,
    fun i hi => by rw [hU.word (by simp; omega) (by omega)]; exact r.rho i hi⟩

theorem run1 (H : WideOk P m n zs g q sq ml mz) (hp : P.zs = [(g.n, g.l)]) (hd : Dr n d g) {b : Blk} {K K' : List Ent} (R : Run P n n zs K [b] K') {s : State} (r : Nd P n d L g base s) {x y : Nat → Fin m} (hH : Holds 0 n s K x)
    (hy : ∀ i < K'.length, b.val x i = y i) : WP isa (.block (b.code sq ml)) s fun t => Nd P n d L g base t ∧ Holds 0 n t K' y := by
  have hal := H.madd.al
  have h := run_ok H.madd.fld (by rw [hal]; decide) R (r.ctx0 H) (by rw [hal]; exact hH) hy
  rw [hal] at h
  refine WP.mono h fun t ⟨v, _, Ht⟩ => ⟨r.next H.ok hd ⟨v.gpr, v.rd, v.wr⟩ ?_, Ht⟩
  have := v.mem; rw [r.scr.rdi, hp] at this; exact this

theorem rho1 (hg : g.Ok) (hn : 2 * n ≤ 32) (hd : Dr n d g) (hL : RhoL m n ρ L) {s : State} (r : Nd P n d L g base s) {K : List Ent} (hK : ∀ a ∈ K, a.b = 0 ∨ 32 ≤ a.b) {x : Nat → Fin m} (H : Holds 0 n s K x) :
    WP isa (.block (rhoV n d)) s fun t => Nd P n d L g base t ∧ Holds 0 n t K x ∧ Holds 0 n t (rK n) fun _ => ρ :=
  WP.mono (rhoV_ok r.scr hn hd.dz hL r.rho hK H) fun t ⟨⟨tg, tm, td, tw⟩, Ht, Hr⟩ => ⟨r.next hg hd ⟨tg, td, tw⟩ (by rw [tm]; exact Unch.refl _ _ _), Ht, fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Hr 0 hi
    · exact Hr 1 hi
    · exact Hr 2 hi
    · exact Hr 3 hi⟩

/-- `start1` and `ρ`. -/
theorem sn1_ok (H : WideOk P m n zs g q sq ml mz) (S : StartOk P n q zs g) (hp : P.zs = [(g.n, g.l)]) (hn : 2 * n ≤ 32) (hd : Dr n d g) (hL : RhoL m n ρ L) {s : State} (r : Nd P n d L g base s) {x y x' y' : Fin m}
    (h1 : Holds 0 n s (eK q) (pX x' y')) (h2 : Holds 0 n s (eK (q + 3 * n)) (pX x y)) :
    WP isa (.block (startN1 n g.n ++ rhoV n d)) s fun t => Nd P n d L g base t ∧ Holds 0 n t (one4 ++ eK q) (fX x y x' y') ∧ Holds 0 n t (rK n) fun _ => ρ := by
  rw [WP.block_append_iff]
  refine WP.mono (run1 H hp hd (b := .lin (s1O q) (startN1 n g.n)) ⟨⟨S.c1, trivial⟩, S.l1⟩ r (Holds.mk h1 h2) (y := fX x y x' y') fun i hi => ?_) fun t ⟨rt, Ht⟩ =>
    rho1 H.ok hn hd hL rt (by have := H.q; simp [one4, eK]; omega) Ht
  have hi : i < 6 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact one_term _ _

/-- `start2`. -/
theorem sn2_ok (H : WideOk P m n zs g q sq ml mz) (S : StartOk P n q zs g) (hp : P.zs = [(g.n, g.l)]) (hd : Dr n d g) {s : State} (r : Nd P n d L g base s) {x' y' X Y : Fin m} {z : Nat → Fin m}
    (h1 : Holds 0 n s (one4 ++ eK q) z) (h2 : Holds 0 n s (rK n) fun _ => ρ) (z0 : z 0 = x' * ρ ∧ z 1 = y' * ρ ∧ z 2 = Y ∧ z 3 = X ∧ z 4 = x' ∧ z 5 = y') :
    WP isa (.block (startN2 n g.n)) s fun t => Holds 0 n t (cK n q) (cX ρ ⟨X, Y, 1⟩ (y' * ρ - Y) (x' * ρ - X) x' y') := by
  refine WP.mono (run1 H hp hd (b := .lin (s2O n q) (startN2 n g.n)) ⟨⟨S.c2, trivial⟩, S.l2⟩ r (Holds.mk h1 h2) fun i hi => ?_) fun t ⟨_, Ht⟩ => Ht
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := z0
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (one_term _ _).trans ?_
    simp only [cX, Fin.one_mul]; rfl
  · refine (one_term _ _).trans ?_
    simp only [cX, Fin.one_mul]; rfl
  · exact (one_term _ _).trans z2
  · exact (one_term _ _).trans z3
  · simp only [Blk.val, outX, s2O, List.getD_cons_zero, List.getD_cons_succ, evF, Bool.cond_true, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add, one4, eK, List.length_append, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ite_true, z1, z2]; show _ = y' * ρ - Y; grind -lia
  · simp only [Blk.val, outX, s2O, List.getD_cons_zero, List.getD_cons_succ, evF, Bool.cond_true, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add, one4, eK, List.length_append, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ite_true, z0, z3]; show _ = x' * ρ - X; grind -lia
  · exact (one_term _ _).trans z4
  · exact (one_term _ _).trans z5
end

section
variable {m : Nat} [NeZero m] {ρ : Fin m} {L : Nat → Nat} {d : Nat}

theorem Dr.sim (hd : Dr n d g) : Sim g (.block (rhoZ n d)) (.block (rhoV n d)) :=
  .rho hd.dz hd.dn hd.dw (by have := hd.dk; omega)

theorem Rd.nd {s : State} (H : WideOk P m n zs g q sq ml mz) (hd : Dr n d g) (r : Rd P g base s) (hr : RhoM n d L base s.mem) (h : Nat) : Nd P n d L g base (Wide.view g base h s) :=
  ⟨r.view H.ok h, fun i hi => by
    have h1 := hd.dz
    have h2 := hd.dn
    have h3 := hd.dw
    have h4 := hd.dk
    refine Eq.trans ?_ (hr i hi)
    exact nmem_read g (o := d + 8 * i) (w := 64) (by omega) (by omega) (by omega) (by omega)⟩

/-- The accumulators from the first points `(x, y)` and the next ones, with a product by `ρ`. -/
theorem startM_ok (H : WideOk P m n zs g q sq ml mz) (S : StartOk P n q zs g) (hp : P.zs = [(g.n, g.l)]) (hn : 2 * n ≤ 32) (hd : Dr n d g) (hL : RhoL m n ρ L) {s : State} (r : Rd P g base s) (hr : RhoM n d L base s.mem)
    {x y x' y' : Nat → Fin m} (h1 : ∀ h < 2, Holds 0 n (Wide.view g base h s) (eK q) (pX (x' h) (y' h))) (h2 : ∀ h < 2, Holds 0 n (Wide.view g base h s) (eK (q + 3 * n)) (pX (x h) (y h))) :
    WP isa (.seq (.block (start1 n g.w ++ rhoZ n d)) (.seq (.block mz) (.block (rhoZ n d ++ start2 n g.w)))) s fun t => Fr g base s t ∧
      ∀ h < 2, Holds 0 n (Wide.view g base h t) (cK n q) (cX ρ ⟨x h * ρ, y h * ρ, 1⟩ (y' h * ρ - y h * ρ) (x' h * ρ - x h * ρ) (x' h) (y' h)) := by
  have M := (((Sim.nar H.ok S.n1).app hd.sim).seq ((Sim.nar H.ok H.mz).seq (hd.sim.app (Sim.nar H.ok S.n2)))).run base s r.toAt
  refine M (fun h t => Holds 0 n t (cK n q) (cX ρ ⟨x h * ρ, y h * ρ, 1⟩ (y' h * ρ - y h * ρ) (x' h * ρ - x h * ρ) (x' h) (y' h))) fun h hh => ?_
  refine WP.seq (WP.mono (sn1_ok H S hp hn hd hL (r.nd H hd hr h) (h1 h hh) (h2 h hh)) fun a ⟨ra, Ha, Hr⟩ => WP.seq ?_)
  refine WP.mono (run1 H hp hd (b := .mul) S.mul ra (y := fun i => if i < 4 then fX (x h) (y h) (x' h) (y' h) i * ρ else fX (x h) (y h) (x' h) (y' h) i) (x := fun i => if i < 4 then fX (x h) (y h) (x' h) (y' h) i else if i < 8 then ρ else fX (x h) (y h) (x' h) (y' h) (i - 4))
    (fun i hi => ?_) fun i hi => ?_) fun b ⟨rb, Hb⟩ => ?_
  · have hi : i < 10 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ha 0 (show 0 < 6 by decide)
    · exact Ha 1 (show 1 < 6 by decide)
    · exact Ha 2 (show 2 < 6 by decide)
    · exact Ha 3 (show 3 < 6 by decide)
    · exact Hr 0 (show 0 < 4 by decide)
    · exact Hr 1 (show 1 < 4 by decide)
    · exact Hr 2 (show 2 < 4 by decide)
    · exact Hr 3 (show 3 < 4 by decide)
    · exact Ha 4 (show 4 < 6 by decide)
    · exact Ha 5 (show 5 < 6 by decide)
  · have hi : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [WP.block_append_iff]
    refine WP.mono (rho1 H.ok hn hd hL rb (by have := H.q; simp [one4, eK]; omega) Hb) fun c ⟨rc, Hc, Hr⟩ => ?_
    exact sn2_ok H S hp hd rc Hc Hr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same for `ρ = 1`. -/
theorem start_ok (H : WideOk P m n zs g q sq ml mz) (S : StartOk P n q zs g) (hp : P.zs = [(g.n, g.l)]) (hn : 2 * n ≤ 32) (hd : Dr n d g) (hL : RhoL m n ρ L) (h1 : ρ = 1) {s : State} (r : Rd P g base s) (hr : RhoM n d L base s.mem)
    {x y x' y' : Nat → Fin m} (he : ∀ h < 2, Holds 0 n (Wide.view g base h s) (eK q) (pX (x' h) (y' h))) (h2 : ∀ h < 2, Holds 0 n (Wide.view g base h s) (eK (q + 3 * n)) (pX (x h) (y h))) :
    WP isa (.block (start1 n g.w ++ rhoZ n d ++ start2 n g.w)) s fun t => Fr g base s t ∧
      ∀ h < 2, Holds 0 n (Wide.view g base h t) (cK n q) (cX ρ ⟨x h * ρ, y h * ρ, 1⟩ (y' h * ρ - y h * ρ) (x' h * ρ - x h * ρ) (x' h) (y' h)) := by
  have M := (((Sim.nar H.ok S.n1).app hd.sim).app (Sim.nar H.ok S.n2)).run base s r.toAt
  refine M (fun h t => Holds 0 n t (cK n q) (cX ρ ⟨x h * ρ, y h * ρ, 1⟩ (y' h * ρ - y h * ρ) (x' h * ρ - x h * ρ) (x' h) (y' h))) fun h hh => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sn1_ok H S hp hn hd hL (r.nd H hd hr h) (he h hh) (h2 h hh)) fun a ⟨ra, Ha, Hr⟩ => ?_
  have e (a : Fin m) : a = a * ρ := by rw [h1, Fin.mul_one]
  exact sn2_ok H S hp hd ra Ha Hr ⟨e _, e _, e _, e _, rfl, rfl⟩
end

/-- The points of digit 0 and of `-2` are in slot `ST`. -/
structure Fi (n q : Nat) (g : Geo) (base : Addr) (eW : List (Nat × Nat)) (K : Nat) (ρ : Fe C) (xy : Nat → Nat → Fe C × Fe C) (x y : Nat → Fe C) (s t : State) : Prop where
  keep : KeepRegs lpR s t
  mem : Unch base ((g.w, 2 * g.l) :: eW) s.mem t.mem
  rbx : t.gpr .rbx = BitVec.ofNat 64 1
  ent : ∀ h < 2, Holds 0 n (view g base h t) (eK (q + 3 * n)) (pX (x h) (y h))
  e0 : En xy ρ K 0 (x 0) (y 0)
  e1 : x 1 * ρ = (xy 0 1).1 ∧ y 1 * ρ = -(xy 0 1).2

theorem inc_ok (s : State) (hb : s.gpr .rbx = 0) : WP isa (.block [.alu .add .rbx (.imm (1 : BitVec 32))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 1 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [hb]

theorem first_ok (hg : g.Ok) (hq : 32 ≤ q ∧ g.n = 32 * (q - 32)) (hl : 128 * n ≤ g.l) (hn : n ≤ 32) {J K : Nat} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} {ent : Prog isa} {eW : List (Nat × Nat)} {I : State → Prop}
    (H : EntOk P n g base ent eW I J K ρ xy) (hJ : 0 < J) {two : List Instr}
    (T : ∀ s, Rd P g base s → I s → WP isa (.block two) s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ ∃ x y, Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * ρ = (xy 0 1).1 ∧ y * ρ = -(xy 0 1).2)
    {s : State} (r : Rd P g base s) (hI : I s) (hb : s.gpr .rbx = 0) :
    WP isa (.seq ent (.block (saveH n g.w ST 0 ++ two ++ saveH n g.w ST 1 ++ ([.alu .add .rbx (.imm 1)] : List Instr)))) s fun t => ∃ x y, Fi n q g base eW K ρ xy x y s t := by
  refine WP.seq (WP.mono_syms (H.run s 0 hJ r hI hb) fun a ⟨ka, Ua, _, x0, y0, Ha, ha⟩ sa => ?_)
  have La : Unch base (lW g eW) s.mem a.mem := Ua.mono fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have ra := r.next hg ka (by decide) H.sep La
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (saveH_ok hg ra.toAt (f := ST) (h := 0) (by unfold Impl.Fe48.X86_64.ST; omega) (by decide)) fun b Sb sb => ?_
  have kb : KeepRegs [] a b := by rw [Sb.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  have Lb : Unch base (lW g eW) a.mem b.mem := Sb.mem.mono (by simp [lW])
  have ksb : KeepRegs lpR s b := (ka.mono (by decide)).trans (kb.mono (by simp))
  have Lsb : Unch base (lW g eW) s.mem b.mem := (La.trans Lb).mono (by simp)
  have rb := r.next hg ksb (by decide) H.sep Lsb
  rw [WP.block_append_iff]
  refine WP.mono_syms (T b rb (H.keep s b hI ksb Lsb (sb.trans sa))) fun d ⟨kd, Ud, x1, y1, Hd', hx, hy⟩ sd => ?_
  have Ld : Unch base (lW g eW) b.mem d.mem := Ud.mono fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
  have rd := rb.next hg kd (by decide) H.sep Ld
  rw [WP.block_append_iff]
  refine WP.mono_syms (saveH_ok hg rd.toAt (f := ST) (h := 1) (by unfold Impl.Fe48.X86_64.ST; omega) (by decide)) fun e Se se => ?_
  have ke : KeepRegs [] d e := by rw [Se.eq]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  refine WP.mono (inc_ok e (by rw [ke.gpr _ (by decide), kd.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun t ⟨⟨tb, tm⟩, kt⟩ => ?_
  have kst : KeepRegs lpR s t := ksb.trans (((kd.mono (by decide)).trans (ke.mono (by simp))).trans (kt.mono (by decide)))
  have rt : t.gpr .rdi = base := by rw [kst.gpr _ (by decide)]; exact r.scr.rdi
  have e1 : g.n = 32 * (q - 32) ∧ q + 4 * n ≤ 8192 := by have := hg.n; omega
  have e3 : q + n * Impl.Fe48.X86_64.ST = q + 3 * n := by unfold Impl.Fe48.X86_64.ST; omega
  refine ⟨fun h => if h = 0 then x0 else x1, fun h => if h = 0 then y0 else y1, kst, ?_, tb, fun h hh => ?_, ha, hx, hy⟩
  · have U := (Ua.trans Sb.mem).trans (Ud.trans Se.mem)
    rw [← tm] at U
    exact U.mono fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (hw | hw) | hw | hw
      · exact List.mem_cons_of_mem _ hw
      · rw [hw]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hw
      · rw [hw]; exact List.mem_cons_self
  · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have U := nm_ent hg H.sep Ud (h := 0) (by decide)
      rw [← Se.other 0 (by decide) (by decide), ← tm] at U
      refine hold_keep (s := view g base 0 b) (t := view g base 0 t) rb.scr.rdi rt U (lo := q + 3 * n) (hi := q + 4 * n) (fun w hw => ?_) (by simp [eK]; omega) (by omega) fun j hj => ?_
      · have := (H.sep w hw).2.1; omega
      · have hj : j < 2 := hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact e3 ▸ Sb.hd ra.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Ha 0 (by decide))
        · exact e3 ▸ Sb.hd ra.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Ha 1 (by decide))
    · refine hold_keep (s := view g base 1 e) (t := view g base 1 t) (ke.gpr .rdi (by decide) |>.trans rd.scr.rdi) rt (W := []) (by show Unch base [] (nmem g base 1 e.mem) (nmem g base 1 t.mem); rw [tm]; exact Unch.refl _ _ _)
        (lo := q + 3 * n) (hi := q + 4 * n) (by simp) (by simp [eK]; omega) (by omega) fun j hj => ?_
      have hj : j < 2 := hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact e3 ▸ Se.hd rd.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Hd' 0 (by decide))
      · exact e3 ▸ Se.hd rd.scr.rdi hn ⟨hq.1, hq.2.symm⟩ (by decide) (Hd' 1 (by decide))

theorem start_li {D k K kmax : Nat} {V : Prop} {ρ : Fe C} {xy : Nat → Nat → Fe C × Fe C} (hD : 1 ≤ D) (HV : V → Hyp2 C D kmax xy k) (hK : V → K = k + 2) {x y x' y' : Nat → Fe C}
    (e0 : En xy ρ K 0 (x 0) (y 0)) (e1 : x 1 * ρ = (xy 0 1).1 ∧ y 1 * ρ = -(xy 0 1).2) (n0 : En xy ρ K 1 (x' 0) (y' 0)) (n1 : En xy ρ K (1 + D) (x' 1) (y' 1)) (v : V) :
    SumZ C (bpart 7 K (1 + 1)) (decide (bmag 7 K 1 = 0)) ⟨x 0 * ρ, y 0 * ρ, 1⟩ (y' 0 * ρ - y 0 * ρ) (x' 0 * ρ - x 0 * ρ) ∧
      SumZ C (upper D K 1) (decide (bmag 7 K (1 + D) = 0)) ⟨x 1 * ρ, y 1 * ρ, 1⟩ (y' 1 * ρ - y 1 * ρ) (x' 1 * ρ - x 1 * ρ) := by
  have Hv := HV v
  obtain rfl := hK v
  have f0 := Hv.hyp.fst
  have f1 := Hv.two_neg
  rw [← e0.x, ← e0.y] at f0
  rw [← e1.1, ← e1.2] at f1
  have s0 := Hv.hyp.next (i := 0) (by omega) (B := ⟨x 0 * ρ, y 0 * ρ, 1⟩) f0
  have s1 := Hv.next (i := 0) (by omega) (B := ⟨x 1 * ρ, y 1 * ρ, 1⟩) f1
  dsimp only at s1
  rw [Nat.add_zero, Nat.add_comm D 1, ← n1.x, ← n1.y] at s1
  simp only [Nat.zero_add] at s0
  rw [← n0.x, ← n0.y] at s0
  simp only [Fin.one_mul] at s0 s1
  exact ⟨s0, s1⟩

/-- All but the code that makes the scalar and the one that converts the sum. -/
theorem all_ok (H : WideOk P C.p n zs g q sq ml mz) (U : SumOk P n q zs g) (hn : 2 * n ≤ 32) {mul8 mul4 : Prog isa} (hm8 : mul8.inline = .block mz) (hm4 : mul4.inline = .block ml) {ρ : Fe C} {L : Nat → Nat} (hL : RhoL C.p n ρ L) {d : Nat}
    (hd : Dr n d g) {D k K kmax : Nat} {V : Prop} {xy : Nat → Nat → Fe C × Fe C} {ent : Prog isa} {eW : List (Nat × Nat)} {I : State → Prop} (hde : ∀ w ∈ eW, w.1 + w.2 ≤ d ∨ d + 8 * n ≤ w.1)
    (he : EntOk P n g base ent.inline eW I (2 * D + 1) K ρ xy) (hD : 1 ≤ D ∧ D < 2 ^ 30) (HV : V → Hyp2 C D kmax xy k) (hK : V → K = k + 2) (h0 : V → 0 < k) {two : List Instr}
    (T : ∀ s, Rd P g base s → I s → WP isa (.block two) s fun t => KeepRegs eR s t ∧ Unch base eW s.mem t.mem ∧ ∃ x y, Holds 0 n t [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] (pX x y) ∧ x * ρ = (xy 0 1).1 ∧ y * ρ = -(xy 0 1).2)
    {st : Prog isa} (hst : ∀ (s : State) (x y x' y' : Nat → Fe C), Rd P g base s → RhoM n d L base s.mem → (∀ h < 2, Holds 0 n (view g base h s) (eK q) (pX (x' h) (y' h))) →
      (∀ h < 2, Holds 0 n (view g base h s) (eK (q + 3 * n)) (pX (x h) (y h))) → WP isa st s fun t => Fr g base s t ∧
        ∀ h < 2, Holds 0 n (view g base h t) (cK n q) (cX ρ ⟨x h * ρ, y h * ρ, 1⟩ (y' h * ρ - y h * ρ) (x' h * ρ - x h * ρ) (x' h) (y' h)))
    {s : State} (r : Rd P g base s) (hI : I s) (hr : RhoM n d L base s.mem) (hb : s.gpr .rbx = 0) {rest : Prog isa} {Q : State → Prop}
    (hQ : ∀ t S, KeepRegs lpR s t → Unch base ((g.n, g.l) :: lW g eW) s.mem t.mem → Holds 0 n t one4 (sX ρ S) → (V → InvJ C S.X S.Y S.Z (mul k (G C))) → WP isa rest t Q) :
    WP isa (.seq (.seq ent.inline (.block (saveH n g.w Impl.Fe48.X86_64.ST 0 ++ two ++ saveH n g.w Impl.Fe48.X86_64.ST 1 ++ ([.alu .add .rbx (.imm 1)] : List Instr))))
      (.seq (.seq (pair n g.w D ent.inline) st) (.seq (.loop (stepD n g.w D ent mul8).inline .ne) (.seq (sum n g.n mul4 g.w d).inline rest)))) s Q := by
  have hg := H.ok
  have hgn := hg.n
  have hgw := hg.w
  have hgk := hg.k
  have hkw := hg.kw
  have hql := H.q
  have hl := H.l
  have hdz := hd.dz
  have hdw := hd.dw
  have hdk := hd.dk
  have rho {t : State} (hU : Unch base (lW g eW) s.mem t.mem) : RhoM n d L base t.mem := fun i hi => by
    rw [hU.word (fun w hw => ?_) (by omega)]
    · exact hr i hi
    · simp only [lW, List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · dsimp only; omega
      · dsimp only; omega
      · have := hde w hw; omega
  have mo {u v : Mem} (hU : Unch base ((g.w, 2 * g.l) :: eW) u v) : Unch base (lW g eW) u v := hU.mono fun _ hw => List.mem_cons_of_mem _ hw
  have tr {u v w : Mem} (a : Unch base (lW g eW) u v) (b : Unch base (lW g eW) v w) : Unch base (lW g eW) u w := (a.trans b).mono fun w hw => (List.mem_append.1 hw).elim id id
  refine WP.seq (WP.mono_syms (first_ok hg hql hl (by omega) he (by omega) T r hI hb) fun a ⟨x, y, F⟩ sa => ?_)
  have La := mo F.mem
  have ra := r.next hg F.keep (by decide) he.sep La
  have Ia := he.keep s a hI F.keep La sa
  refine WP.seq (WP.seq (WP.mono_syms (pair_ok hg hql hl (by omega) he (by omega) (i := 1) (by omega) ra Ia F.rbx) fun b p sb => ?_))
  have Lb := tr La p.unch
  have kb := F.keep.trans p.keep
  have rb := r.next hg kb (by decide) he.sep Lb
  obtain ⟨x0, y0, E0, n0⟩ := p.ent 0 (by decide)
  obtain ⟨x1, y1, E1, n1⟩ := p.ent 1 (by decide)
  refine WP.mono_syms (hst b x y (fun h => if h = 0 then x0 else x1) (fun h => if h = 0 then y0 else y1) rb (rho Lb) (fun h hh => ?_) fun h hh => ?_) fun c ⟨fc, Hc⟩ sc => ?_
  · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · exact E0
    · exact E1
  · refine hold_keep (s := view g base h a) (t := view g base h b) ra.scr.rdi rb.scr.rdi (p.half h hh) (lo := q + 3 * n) (hi := q + 4 * n) (fun w hw => ?_) (by simp [eK]; omega) (by omega) (F.ent h hh)
    rcases List.mem_cons.1 hw with rfl | hw
    · dsimp only; omega
    · have := (he.sep w hw).2.1; omega
  · have Lc := tr Lb (mo (fc.mem.mono (by simp)))
    have kc := kb.trans (fc.keep.mono (by simp))
    have rc := r.next hg kc (by decide) he.sep Lc
    refine WP.seq (WP.mono (loop_ok H hm8 (by omega) he hD HV hK (s := s) ⟨rc, he.keep s c hI kc Lc (sc.trans (sb.trans sa)), by rw [fc.gpr, p.rbx]; exact F.rbx, kc, Lc,
      fun h => decide (bmag 7 K (1 + h * D) = 0), _, _, _, _, _, Hc, fun _ => ⟨⟨?_, ?_⟩, fun v => ?_⟩, fun h => by omega⟩) fun e Le => ?_)
    · dsimp only; rw [fc.gpr, p.r13, Nat.zero_mul]
    · dsimp only; rw [fc.gpr, p.r12, Nat.one_mul]
    · have n0' : En xy ρ K 1 x0 y0 := by rw [Nat.zero_mul] at n0; exact n0
      have n1' : En xy ρ K (1 + D) x1 y1 := by rw [Nat.one_mul] at n1; exact n1
      dsimp only
      rw [Nat.zero_mul, Nat.one_mul]
      exact start_li (x' := fun h => if h = 0 then x0 else x1) (y' := fun h => if h = 0 then y0 else y1) hD.1 HV hK F.e0 F.e1 n0' n1' v
    · obtain ⟨z, A, R, P', x2, y2, HA, _, hA⟩ := Le.acc
      refine WP.seq (WP.mono (sum_ok H U hn hm4 hL hd.dz hd.dn hd.dw Le.rdy (rho Le.unch) HA) fun t ⟨⟨kt, Ut⟩, Ht⟩ => hQ t _ (Le.keep.trans (kt.mono (by simp))) ?_ Ht fun v => ?_)
      · exact (Le.unch.trans Ut).mono fun w hw => by
          rcases List.mem_append.1 hw with hw | hw
          · exact List.mem_cons_of_mem _ hw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [lW]
            · exact List.mem_cons_self
      · obtain rfl := hK v
        exact (HV v).sum (h0 v) (hA rfl v).1 (hA rfl v).2

end

end VG.Proof.Fe48.X86_64.Wide
