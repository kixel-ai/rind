module

public import VerifiedGarbage.Impl.AArch64Weave
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem

/-!
# AArch64: interleaving independent code

Untrusted: everything here is checked by Lean. Each instruction of a class
(the scalar arithmetic, loads and stores at `[xb, #off]` for a base register
`xb`, loads at any other base, and the AdvSIMD arithmetic, permutations,
multiplications and AES rounds) has a *footprint*: the registers, vector
registers and bytes (at offsets from `xb`) it may read and write, whether it
reads or writes the flags (NZCV), and whether it reads memory anywhere (a load
at another base, which is independent of code that writes no memory). Two instructions whose
footprints are independent (neither writes what the other reads or writes)
commute (`exec_comm`), so any interleaving of two blocks whose footprints are
independent runs as the first block and then the second (`run_merge`).
Independence is checked on the union of each block's footprints, by
evaluation (`Fp.indep`): register sets and byte sets are bit masks.
-/

@[expose] public section

namespace VG.AArch64.Interleave

open VG

variable {xb : Reg}

/-- Bit `r` of a register mask. -/
def gbit (r : Reg) : Nat := 2 ^ r.ctorIdx
/-- Bit `r` of a vector register mask. -/
def vbit (r : VReg) : Nat := 2 ^ r.ctorIdx
/-- The bytes `[off, off + n)`. -/
def range (off n : Nat) : Nat := (2 ^ n - 1) * 2 ^ off

/-- What an instruction may read and write: registers and vector registers
by `ctorIdx`, memory by byte offset from the base register. -/
structure Fp where
  gr : Nat
  gw : Nat
  vr : Nat
  vw : Nat
  cr : Bool
  cw : Bool
  mr : Nat
  mw : Nat
  /-- Reads memory at any address (a load at a base other than `xb`). -/
  ma : Bool
  deriving DecidableEq, Repr

def Fp.empty : Fp := ⟨0, 0, 0, 0, false, false, 0, 0, false⟩

def Fp.union (a b : Fp) : Fp :=
  ⟨a.gr ||| b.gr, a.gw ||| b.gw, a.vr ||| b.vr, a.vw ||| b.vw, a.cr || b.cr, a.cw || b.cw,
    a.mr ||| b.mr, a.mw ||| b.mw, a.ma || b.ma⟩

/-- Neither writes what the other reads or writes (memory at all, if the
other reads it anywhere), and neither writes the base `xb`. -/
def Fp.indep (xb : Reg) (a b : Fp) : Bool :=
  (a.gw &&& (b.gr ||| b.gw)) == 0 && (b.gw &&& a.gr) == 0 &&
  (a.vw &&& (b.vr ||| b.vw)) == 0 && (b.vw &&& a.vr) == 0 &&
  !(a.cw && (b.cr || b.cw)) && !(b.cw && a.cr) &&
  (a.mw &&& (b.mr ||| b.mw)) == 0 && (b.mw &&& a.mr) == 0 &&
  !(a.gw.testBit xb.ctorIdx) && !(b.gw.testBit xb.ctorIdx) &&
  a.mr >>> 65536 == 0 && a.mw >>> 65536 == 0 && b.mr >>> 65536 == 0 && b.mw >>> 65536 == 0 &&
  (!a.ma || b.mw == 0) && (!b.ma || a.mw == 0)

def regFp (r w : Nat) : Fp := ⟨r, w, 0, 0, false, false, 0, 0, false⟩
def vecFp (r w : Nat) : Fp := ⟨0, 0, r, w, false, false, 0, 0, false⟩

def VOp.fp : VOp → Option Fp
  | .mov d n => some (vecFp (vbit n) (vbit d))
  | .movi0 d => some (vecFp 0 (vbit d))
  | .dup _ d n => some ⟨gbit n, 0, 0, vbit d, false, false, 0, 0, false⟩
  | .ins _ d _ n => some ⟨gbit n, 0, vbit d, vbit d, false, false, 0, 0, false⟩
  | .logic _ d n m | .add _ d n m | .sub _ d n m | .ext d n m _ | .perm _ _ d n m
  | .umull _ d n m | .mul d n m | .pmull _ d n m => some (vecFp (vbit n ||| vbit m) (vbit d))
  | .shift _ _ d n _ => some (vecFp (vbit d ||| vbit n) (vbit d))
  | .umlal _ d n m => some (vecFp (vbit d ||| vbit n ||| vbit m) (vbit d))
  | .eor3 d n m a | .bcax d n m a => some (vecFp (vbit n ||| vbit m ||| vbit a) (vbit d))
  | .rax1 d n m | .xar d n m _ => some (vecFp (vbit n ||| vbit m) (vbit d))
  | .aese d n | .aesd d n => some (vecFp (vbit d ||| vbit n) (vbit d))
  | .aesmc d n | .aesimc d n | .rev _ d n | .not d n => some (vecFp (vbit n) (vbit d))
  | .cmeq _ d n m => some (vecFp (vbit n ||| vbit m) (vbit d))
  | .bsel _ d n m => some (vecFp (vbit d ||| vbit n ||| vbit m) (vbit d))
  | _ => none

/-- The footprint of an instruction of the class (memory at `[xb, #off]`), `none` for any other. -/
def fp (xb : Reg) : Instr → Option Fp
  | .add _ d n m | .sub _ d n m | .logic _ _ d n m | .extr _ d n m _ | .mul _ d n m
  | .umulh d n m => some (regFp (gbit n ||| gbit m) (gbit d))
  | .adds _ d n m | .subs _ d n m => some ⟨gbit n ||| gbit m, gbit d, 0, 0, false, true, 0, 0, false⟩
  | .adcs _ d n m | .sbcs _ d n m => some ⟨gbit n ||| gbit m, gbit d, 0, 0, true, true, 0, 0, false⟩
  | .adc _ d n m | .sbc _ d n m | .csel _ d n m =>
    some ⟨gbit n ||| gbit m, gbit d, 0, 0, true, false, 0, 0, false⟩
  | .logicRor _ _ d n m _ | .bicRor _ d n m _ => some (regFp (gbit n ||| gbit m) (gbit d))
  | .addImm _ d n _ | .subImm _ d n _ | .lsr _ d n _ | .lsl _ d n _ | .ror _ d n _
  | .rev32 d n | .rev d n => some (regFp (gbit n) (gbit d))
  | .madd _ d n m a => some (regFp (gbit n ||| gbit m ||| gbit a) (gbit d))
  | .movz _ d _ _ | .movn _ d _ _ => some (regFp 0 (gbit d))
  | .movk _ d _ _ => some (regFp (gbit d) (gbit d))
  | .ldr sz t n off =>
    if n = xb then some ⟨gbit xb, gbit t, 0, 0, false, false, range off sz.bytes, 0, false⟩
    else some ⟨gbit n, gbit t, 0, 0, false, false, 0, 0, true⟩
  | .str sz t n off =>
    if n = xb then some ⟨gbit xb ||| gbit t, 0, 0, 0, false, false, 0, range off sz.bytes, false⟩ else none
  | .ldrq t n off =>
    if n = xb then some ⟨gbit xb, 0, 0, vbit t, false, false, range off 16, 0, false⟩
    else some ⟨gbit n, 0, 0, vbit t, false, false, 0, 0, true⟩
  | .strq t n off =>
    if n = xb then some ⟨gbit xb, 0, vbit t, 0, false, false, 0, range off 16, false⟩ else none
  | .ldp t1 t2 n off =>
    if n = xb then some ⟨gbit xb, gbit t1 ||| gbit t2, 0, 0, false, false, range off 16, 0, false⟩
    else some ⟨gbit n, gbit t1 ||| gbit t2, 0, 0, false, false, 0, 0, true⟩
  | .stp t1 t2 n off =>
    if n = xb then some ⟨gbit xb ||| gbit t1 ||| gbit t2, 0, 0, 0, false, false, 0, range off 16, false⟩ else none
  | .vop op => VOp.fp op
  | _ => none

/-- The union of the footprints of a block, `none` if one is outside the class. -/
def blockFp (xb : Reg) : List Instr → Option Fp
  | [] => some .empty
  | i :: is => (fp xb i).bind fun a => (blockFp xb is).map fun b => a.union b

/-! ## What a footprint promises -/

/-- The condition flags. -/
abbrev _root_.VG.AArch64.State.flags (s : State) : Bool × Bool × Bool × Bool := (s.nf, s.zf, s.c, s.vf)

/-- `s` and `t` agree on what `F` reads (and on the base `xb` and the regions). -/
structure Reads (xb : Reg) (F : Fp) (s t : State) : Prop where
  gpr : ∀ r : Reg, F.gr.testBit r.ctorIdx → s.gpr r = t.gpr r
  v : ∀ r : VReg, F.vr.testBit r.ctorIdx → s.v r = t.v r
  c : F.cr → s.flags = t.flags
  base : s.gpr xb = t.gpr xb
  mem : ∀ o, F.mr.testBit o → s.mem (s.gpr xb + BitVec.ofNat 64 o) = t.mem (s.gpr xb + BitVec.ofNat 64 o)
  any : F.ma → s.mem = t.mem
  rd : s.rd = t.rd
  wr : s.wr = t.wr

/-- `s'` and `t'` agree on what `F` writes. -/
structure Writes (xb : Reg) (F : Fp) (s' t' : State) : Prop where
  gpr : ∀ r : Reg, F.gw.testBit r.ctorIdx → s'.gpr r = t'.gpr r
  v : ∀ r : VReg, F.vw.testBit r.ctorIdx → s'.v r = t'.v r
  c : F.cw → s'.flags = t'.flags
  mem : ∀ o, F.mw.testBit o → s'.mem (s'.gpr xb + BitVec.ofNat 64 o) = t'.mem (s'.gpr xb + BitVec.ofNat 64 o)

/-- `s'` is `s` but for what `F` writes. -/
structure Frame (xb : Reg) (F : Fp) (s s' : State) : Prop where
  gpr : ∀ r : Reg, F.gw.testBit r.ctorIdx = false → s'.gpr r = s.gpr r
  v : ∀ r : VReg, F.vw.testBit r.ctorIdx = false → s'.v r = s.v r
  c : F.cw = false → s'.flags = s.flags
  mem : ∀ x, (∀ o, F.mw.testBit o → x ≠ s.gpr xb + BitVec.ofNat 64 o) → s'.mem x = s.mem x
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unknowns : s'.unknowns = s.unknowns
  syms : s'.syms = s.syms
  dit : s'.dit = s.dit


/-! ## Bits -/

theorem ctorIdx_inj {a b : Reg} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  rw [← Reg.ofNat_ctorIdx a, h, Reg.ofNat_ctorIdx]

theorem vctorIdx_inj {a b : VReg} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  rw [← VReg.ofNat_ctorIdx a, h, VReg.ofNat_ctorIdx]

@[simp] theorem testBit_gbit (r q : Reg) : (gbit r).testBit q.ctorIdx = decide (q = r) := by
  rw [gbit, Nat.testBit_two_pow]
  by_cases h : q = r
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    exact fun e => h (ctorIdx_inj e.symm)

@[simp] theorem testBit_vbit (r q : VReg) : (vbit r).testBit q.ctorIdx = decide (q = r) := by
  rw [vbit, Nat.testBit_two_pow]
  by_cases h : q = r
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    exact fun e => h (vctorIdx_inj e.symm)

theorem testBit_range (off n o : Nat) : (range off n).testBit o = decide (off ≤ o ∧ o < off + n) := by
  rw [range, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : off ≤ o
  · have : o - off < n ↔ o < off + n := by omega_using [h]
    simp [h, this]
  · simp [h]

/-! ## States -/

theorem state_ext {s t : State} (hg : s.gpr = t.gpr) (hsp : s.sp = t.sp) (hc : s.flags = t.flags)
    (hv : s.v = t.v) (hm : s.mem = t.mem) (hrd : s.rd = t.rd) (hwr : s.wr = t.wr)
    (hu : s.unknowns = t.unknowns) (hy : s.syms = t.syms) (hd : s.dit = t.dit) : s = t := by
  cases s; cases t
  simp only [State.flags, Prod.mk.injEq] at hg hsp hc hv hm hrd hwr hu hy hd
  obtain ⟨h1, h2, h3, h4⟩ := hc
  subst hg hsp h1 h2 h3 h4 hv hm hrd hwr hu hy hd; rfl

theorem read_congr {m m' : Mem} {a : Addr} {n : Nat}
    (h : ∀ k < n, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) : m.read a n = m'.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.read]
    have h0 := h 0 (by omega_using [])
    simp only [BitVec.add_zero] at h0
    rw [h0, ih fun k hk => by
      have := h (k + 1) (by omega_using [hk])
      rwa [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega_using []] at this]

theorem write_frame (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) (x : Addr)
    (h : ∀ k < n, x ≠ a + BitVec.ofNat 64 k) : m.write a n v x = m x := by
  simp only [Mem.write]
  rw [ite_eq_right_iff.mpr fun hk => absurd (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_comm, BitVec.sub_add_cancel]) (h _ hk)]

theorem write_at (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) {k : Nat} (hk : k < n) (hn : n < 2 ^ 64) :
    m.write a n v (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  simp only [Mem.write]
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk, hn]),
    ite_eq_left_iff.mpr fun h => absurd hk h]


/-! ## Frames of the instructions' effects -/

theorem Frame.write {F : Fp} {s : State} (sz : Size) (d : Reg) (v : BitVec sz.bits)
    (hd : F.gw.testBit d.ctorIdx = true) : Frame xb F s (s.write sz d v) where
  gpr r hr := by
    have : r ≠ d := fun e => by rw [e, hd] at hr; exact Bool.noConfusion hr
    simp only [State.write, this, ite_false]
  v _ _ := rfl
  c _ := rfl
  mem _ _ := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  syms := rfl
  dit := rfl

theorem Frame.awc {F : Fp} {s : State} (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool)
    (hd : F.gw.testBit d.ctorIdx = true) (hc : F.cw = true) : Frame xb F s (s.addWithCarry sz d a b c) where
  gpr r hr := (Frame.write (xb := xb) (s := s) sz d (a + b + BitVec.ofNat sz.bits c.toNat) hd).gpr r hr
  v _ _ := rfl
  c h := by rw [hc] at h; exact Bool.noConfusion h
  mem _ _ := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  syms := rfl
  dit := rfl

theorem Frame.setV {F : Fp} {s : State} (d : VReg) (x : BitVec 128)
    (hd : F.vw.testBit d.ctorIdx = true) : Frame xb F s (s.setV d x) where
  gpr _ _ := rfl
  v r hr := by
    have : r ≠ d := fun e => by rw [e, hd] at hr; exact Bool.noConfusion hr
    simp only [State.setV, this, ite_false]
  c _ := rfl
  mem _ _ := rfl
  sp := rfl
  rd := rfl
  wr := rfl
  unknowns := rfl
  syms := rfl
  dit := rfl

theorem Frame.store {F : Fp} {s s' : State} {off n : Nat} {v : BitVec (8 * n)}
    (hm : ∀ o, off ≤ o → o < off + n → F.mw.testBit o = true)
    (h : s.store (s.gpr xb + BitVec.ofNat 64 off) n v = some s') : Frame xb F s s' := by
  simp only [State.store] at h
  split at h
  · cases h
    exact {
      gpr := fun _ _ => rfl, v := fun _ _ => rfl, c := fun _ => rfl,
      mem := fun x hx => write_frame _ _ _ _ _ fun k hk e => hx (off + k) (hm _ (by omega_using []) (by omega_using [hk]))
        (by rw [e, BitVec.add_assoc, BitVec.ofNat_add]),
      sp := rfl, rd := rfl, wr := rfl, unknowns := rfl, syms := rfl, dit := rfl }
  · cases h

theorem Frame.trans {F : Fp} {s s₁ s₂ : State} (h₁ : Frame xb F s s₁) (h₂ : Frame xb F s₁ s₂) (hb : s₁.gpr xb = s.gpr xb) :
    Frame xb F s s₂ where
  gpr r hr := (h₂.gpr r hr).trans (h₁.gpr r hr)
  v r hr := (h₂.v r hr).trans (h₁.v r hr)
  c h := (h₂.c h).trans (h₁.c h)
  mem x hx := (h₂.mem x (by rw [hb]; exact hx)).trans (h₁.mem x hx)
  sp := h₂.sp.trans h₁.sp
  rd := h₂.rd.trans h₁.rd
  wr := h₂.wr.trans h₁.wr
  unknowns := h₂.unknowns.trans h₁.unknowns
  syms := h₂.syms.trans h₁.syms
  dit := h₂.dit.trans h₁.dit

theorem store_gpr {s s' : State} {a : Addr} {n : Nat} {v : BitVec (8 * n)} (h : s.store a n v = some s') : s'.gpr = s.gpr := by
  simp only [State.store] at h
  split at h
  · cases h; rfl
  · cases h

theorem store_eq {s s' : State} {a : Addr} {n : Nat} {v : BitVec (8 * n)} (h : s.store a n v = some s') :
    InRegions s.wr a n ∧ s' = { s with mem := s.mem.write a n v } := by
  simp only [State.store] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem frame_stp {t1 t2 : Reg} {off : Nat} {s s' : State}
    (he : exec (.stp t1 t2 xb off) s = some s') :
    Frame xb ⟨gbit xb ||| gbit t1 ||| gbit t2, 0, 0, 0, false, false, 0, range off 16, false⟩ s s' := by
  simp only [exec] at he
  split at he
  · cases e1 : s.store (s.gpr xb + BitVec.ofNat 64 off) 8 ((s.read .x t1).setWidth 64) with
    | none => rw [e1] at he; cases he
    | some s₁ =>
      rw [e1, Option.bind_some] at he
      have g1 := store_gpr e1
      have f1 : Frame xb ⟨gbit xb ||| gbit t1 ||| gbit t2, 0, 0, 0, false, false, 0, range off 16, false⟩ s s₁ :=
        Frame.store (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2]) e1
      have he' : s₁.store (s₁.gpr xb + BitVec.ofNat 64 (off + 8)) 8 ((s.read .x t2).setWidth 64) = some s' := by
        rw [g1, BitVec.ofNat_add, ← BitVec.add_assoc]; exact he
      exact f1.trans (Frame.store (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2]) he') (congrFun g1 xb)
  · cases he

theorem VOp.frame {op : VOp} {F : Fp} (hf : VOp.fp op = some F) {s s' : State}
    (he : (op.eval s).map (fun (p : VReg × BitVec 128) => s.setV p.1 p.2) = some s') : Frame xb F s s' := by
  cases op <;> cases hf
  case ins a d i n =>
    cases a <;> simp only [VOp.eval] at he <;> split at he <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he <;>
      subst he <;> exact Frame.setV _ _ (by simp)
  all_goals simp only [VOp.eval, Option.map_some, Option.some.injEq] at he
  all_goals first
    | (subst he; exact Frame.setV _ _ (by simp [vecFp]))
    | (split at he
       · simp only [Option.map_some, Option.some.injEq] at he
         subst he; exact Frame.setV _ _ (by simp [vecFp])
       · cases he)
    | (rename_i a _ _; cases a <;> simp only [Option.map_some, Option.some.injEq] at he <;> subst he <;>
        exact Frame.setV _ _ (by simp))

theorem frame {i : Instr} {F : Fp} (hf : fp xb i = some F) {s s' : State} (he : exec i s = some s') :
    Frame xb F s s' := by
  cases i <;> simp only [fp, reduceCtorEq] at hf
  case vop op => exact VOp.frame hf he
  case stp t1 t2 n off =>
    split at hf
    · rename_i hn; subst hn; cases hf; exact frame_stp he
    · cases hf
  case ldp t1 t2 n off =>
    split at hf <;> cases hf <;>
    · simp only [exec] at he
      split at he
      · cases e1 : s.load (s.gpr n + BitVec.ofNat 64 off) 8 with
        | none => rw [e1] at he; cases he
        | some v1 =>
          cases e2 : s.load (s.gpr n + BitVec.ofNat 64 off + 8) 8 with
          | none => rw [e1, e2] at he; cases he
          | some v2 =>
            rw [e1, e2] at he
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at he
            subst he
            exact {
              gpr := fun r hr => by
                simp only [Nat.testBit_or, testBit_gbit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
                simp only [State.write, hr.1, hr.2, ite_false]
              v := fun _ _ => rfl, c := fun _ => rfl, mem := fun _ _ => rfl, sp := rfl, rd := rfl, wr := rfl,
              unknowns := rfl, syms := rfl, dit := rfl }
      · cases he
  all_goals first
    | (cases hf; simp only [exec, Option.some.injEq] at he; subst he
       first
       | exact Frame.write _ _ _ (by simp [regFp])
       | exact Frame.awc _ _ _ _ _ (by simp) rfl)
    | (cases hf; simp only [exec] at he; split at he
       · simp only [Option.some.injEq] at he; subst he; exact Frame.write _ _ _ (by simp [regFp])
       · cases he)
    | (split at hf
       · rename_i hn; subst hn; cases hf
         simp only [exec, addr] at he
         split at he
         · simp only [Option.bind_some] at he
           first
           | exact Frame.store (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2]) he
           | (simp only [State.load] at he
              split at he
              · simp only [Option.map_some, Option.some.injEq] at he; subst he
                first
                | exact Frame.write _ _ _ (by simp)
                | exact Frame.setV _ _ (by simp)
              · cases he)
         · cases he
       · first
         | (cases hf; done)
         | (cases hf
            simp only [exec] at he
            cases ha : addr s _ _ _ with
            | none => rw [ha] at he; cases he
            | some a =>
              rw [ha] at he
              simp only [Option.bind_some, State.load] at he
              split at he
              · simp only [Option.map_some, Option.some.injEq] at he; subst he
                first
                | exact Frame.write _ _ _ (by simp)
                | exact Frame.setV _ _ (by simp)
              · cases he))

/-! ## Reads determine writes -/

theorem Reads.symm {F : Fp} {s t : State} (h : Reads xb F s t) : Reads xb F t s where
  gpr r hr := (h.gpr r hr).symm
  v r hr := (h.v r hr).symm
  c hc := (h.c hc).symm
  base := h.base.symm
  mem o ho := by rw [← h.base]; exact (h.mem o ho).symm
  any ha := (h.any ha).symm
  rd := h.rd.symm
  wr := h.wr.symm

theorem Writes.write {F : Fp} {s t : State} (sz : Size) (d : Reg) (v : BitVec sz.bits)
    (hF : ∀ r : Reg, F.gw.testBit r.ctorIdx → r = d) (hv : F.vw = 0) (hc : F.cw = false) (hm : F.mw = 0) :
    Writes xb F (s.write sz d v) (t.write sz d v) where
  gpr r hr := by rw [hF r hr]; simp only [State.write, ite_true]
  v r hr := by rw [hv] at hr; simp at hr
  c h := by rw [hc] at h; exact Bool.noConfusion h
  mem o ho := by rw [hm] at ho; simp at ho


theorem Writes.setV {F : Fp} {s t : State} (d : VReg) (x : BitVec 128)
    (hF : ∀ r : VReg, F.vw.testBit r.ctorIdx → r = d) (hg : F.gw = 0) (hc : F.cw = false) (hm : F.mw = 0) :
    Writes xb F (s.setV d x) (t.setV d x) where
  gpr r hr := by rw [hg] at hr; simp at hr
  v r hr := by rw [hF r hr]; simp only [State.setV, ite_true]
  c h := by rw [hc] at h; exact Bool.noConfusion h
  mem o ho := by rw [hm] at ho; simp at ho

theorem Writes.awc {F : Fp} {s t : State} (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool)
    (hF : ∀ r : Reg, F.gw.testBit r.ctorIdx → r = d) (hv : F.vw = 0) (hm : F.mw = 0) :
    Writes xb F (s.addWithCarry sz d a b c) (t.addWithCarry sz d a b c) where
  gpr r hr := by rw [hF r hr]; simp only [State.addWithCarry, State.write, ite_true]
  v r hr := by rw [hv] at hr; simp at hr
  c _ := rfl
  mem o ho := by rw [hm] at ho; simp at ho

/-- What two runs of a footprint's instruction from states that agree on its reads share. -/
def Det (xb : Reg) (i : Instr) (F : Fp) : Prop :=
  ∀ s t, Reads xb F s t → ∀ s', exec i s = some s' → ∃ t', exec i t = some t' ∧ Writes xb F s' t'

theorem only_gbit {d r : Reg} (h : (gbit d).testBit r.ctorIdx = true) : r = d := by simpa using h

theorem only_vbit {d r : VReg} (h : (vbit d).testBit r.ctorIdx = true) : r = d := by simpa using h


theorem load_congr {F : Fp} {s t : State} (h : Reads xb F s t) {off n : Nat}
    (hr : ∀ o, off ≤ o → o < off + n → F.mr.testBit o = true) :
    s.load (s.gpr xb + BitVec.ofNat 64 off) n = t.load (t.gpr xb + BitVec.ofNat 64 off) n := by
  simp only [State.load, ← h.base, ← h.rd, ← h.wr]
  rw [read_congr (m' := t.mem) fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.mem _ (hr _ (by omega_using []) (by omega_using [hk]))]

theorem store_det {F : Fp} {s t : State} (h : Reads xb F s t) {off n : Nat} (v : BitVec (8 * n))
    (hn : n ≤ 16) (hw : ∀ o, F.mw.testBit o = true → off ≤ o ∧ o < off + n)
    (hg : F.gw = 0) (hv : F.vw = 0) (hc : F.cw = false) (s' : State)
    (he : s.store (s.gpr xb + BitVec.ofNat 64 off) n v = some s') :
    ∃ t', t.store (t.gpr xb + BitVec.ofNat 64 off) n v = some t' ∧ Writes xb F s' t' := by
  simp only [State.store] at he ⊢
  rw [← h.base, ← h.wr]
  split at he
  · cases he
    rename_i hin
    refine ⟨_, by rw [ite_eq_left_iff.mpr fun h => absurd hin h], ?_⟩
    refine ⟨fun r hr => by rw [hg] at hr; simp at hr, fun r hr => by rw [hv] at hr; simp at hr,
      fun c => by rw [hc] at c; exact Bool.noConfusion c, fun o ho => ?_⟩
    · obtain ⟨h1, h2⟩ := hw o ho
      simp only
      rw [show s.gpr xb + BitVec.ofNat 64 o = (s.gpr xb + BitVec.ofNat 64 off) + BitVec.ofNat 64 (o - off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1]]
      rw [write_at _ _ _ _ (by omega_using [h1, h2]) (by omega_using [hn]), write_at _ _ _ _ (by omega_using [h1, h2]) (by omega_using [hn])]
  · cases he



theorem VOp.det {op : VOp} {F : Fp} (hf : VOp.fp op = some F) {s t : State} (h : Reads xb F s t) :
    VOp.eval s op = VOp.eval t op := by
  have hv := h.v
  have hg := h.gpr
  cases op <;> cases hf
  case dup a d n => cases a <;> simp (disch := simp) only [VOp.eval, hg]
  case ins a d i n => cases a <;> simp (disch := simp) only [VOp.eval, hg, hv]
  all_goals simp (disch := simp [vecFp, Nat.testBit_or]) only [VOp.eval, hv]

theorem VOp.fp_shape {op : VOp} {F : Fp} (hf : VOp.fp op = some F) : F.gw = 0 ∧ F.cw = false ∧ F.mw = 0 := by
  cases op <;> simp only [VOp.fp, reduceCtorEq, Option.some.injEq] at hf <;> subst hf <;>
    exact ⟨rfl, rfl, rfl⟩

theorem VOp.dst_eq {op : VOp} {F : Fp} (hf : VOp.fp op = some F) {s : State} {d : VReg} {x : BitVec 128}
    (he : VOp.eval s op = some (d, x)) : ∀ r : VReg, F.vw.testBit r.ctorIdx → r = d := by
  intro r hr
  cases op <;> cases hf
  case dup a d' n =>
    cases a <;> simp only [VOp.eval, Option.some.injEq, Prod.mk.injEq] at he <;>
      obtain ⟨rfl, -⟩ := he <;> simpa using hr
  case ins a d' i n =>
    cases a <;> simp only [VOp.eval] at he <;> split at he <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at he <;>
      obtain ⟨rfl, -⟩ := he <;> simpa using hr
  all_goals simp only [VOp.eval, Option.some.injEq, Prod.mk.injEq] at he
  all_goals first
    | (obtain ⟨rfl, -⟩ := he; simpa [vecFp] using hr)
    | (split at he
       · simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he; simpa [vecFp] using hr
       · cases he)

theorem det_add {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.add sz d n m) = some F) :
    Det xb (.add sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_sub {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.sub sz d n m) = some F) :
    Det xb (.sub sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_mul {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.mul sz d n m) = some F) :
    Det xb (.mul sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_umulh {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.umulh d n m) = some F) :
    Det xb (.umulh d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_madd {sz : Size} {d : Reg} {n : Reg} {m : Reg} {a : Reg} {F : Fp} (hf : fp xb (.madd sz d n m a) = some F) :
    Det xb (.madd sz d n m a) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_logic {op : LogicOp} {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.logic op sz d n m) = some F) :
    Det xb (.logic op sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_adc {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.adc sz d n m) = some F) :
    Det xb (.adc sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  have hc : s.c = t.c := by
    have := h.c (by simp only [fp, Option.some.injEq] at hf; subst hf; rfl)
    simp only [State.flags, Prod.mk.injEq] at this; exact this.2.2.1
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, hc, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_csel {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.csel sz d n m) = some F) :
    Det xb (.csel sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  have hc : s.c = t.c := by
    have := h.c (by simp only [fp, Option.some.injEq] at hf; subst hf; rfl)
    simp only [State.flags, Prod.mk.injEq] at this; exact this.2.2.1
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, hc, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_sbc {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.sbc sz d n m) = some F) :
    Det xb (.sbc sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  have hc : s.c = t.c := by
    have := h.c (by simp only [fp, Option.some.injEq] at hf; subst hf; rfl)
    simp only [State.flags, Prod.mk.injEq] at this; exact this.2.2.1
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, hc, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
  rfl

theorem det_adds {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.adds sz d n m) = some F) :
    Det xb (.adds sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.awc (t := t) _ _ _ _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  rfl

theorem det_subs {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.subs sz d n m) = some F) :
    Det xb (.subs sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.awc (t := t) _ _ _ _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  rfl

theorem det_adcs {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.adcs sz d n m) = some F) :
    Det xb (.adcs sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  have hc : s.c = t.c := by
    have := h.c (by simp only [fp, Option.some.injEq] at hf; subst hf; rfl)
    simp only [State.flags, Prod.mk.injEq] at this; exact this.2.2.1
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [Nat.testBit_or]) only [exec, State.read, hg, hc, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.awc (t := t) _ _ _ _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  rfl

theorem det_sbcs {sz : Size} {d : Reg} {n : Reg} {m : Reg} {F : Fp} (hf : fp xb (.sbcs sz d n m) = some F) :
    Det xb (.sbcs sz d n m) F := by
  intro s t h s' he
  have hg := h.gpr
  have hc : s.c = t.c := by
    have := h.c (by simp only [fp, Option.some.injEq] at hf; subst hf; rfl)
    simp only [State.flags, Prod.mk.injEq] at this; exact this.2.2.1
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [Nat.testBit_or]) only [exec, State.read, hg, hc, Option.some.injEq] at he
  subst he
  refine ⟨_, ?_, Writes.awc (t := t) _ _ _ _ _ (fun r hr => only_gbit hr) rfl rfl⟩
  rfl

theorem det_addImm {sz : Size} {d : Reg} {n : Reg} {imm : Nat} {F : Fp} (hf : fp xb (.addImm sz d n imm) = some F) :
    Det xb (.addImm sz d n imm) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_subImm {sz : Size} {d : Reg} {n : Reg} {imm : Nat} {F : Fp} (hf : fp xb (.subImm sz d n imm) = some F) :
    Det xb (.subImm sz d n imm) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_lsr {sz : Size} {d : Reg} {n : Reg} {sh : Nat} {F : Fp} (hf : fp xb (.lsr sz d n sh) = some F) :
    Det xb (.lsr sz d n sh) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_lsl {sz : Size} {d : Reg} {n : Reg} {sh : Nat} {F : Fp} (hf : fp xb (.lsl sz d n sh) = some F) :
    Det xb (.lsl sz d n sh) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_logicRor {op : LogicOp} {sz : Size} {d : Reg} {n : Reg} {m : Reg} {sh : Nat} {F : Fp} (hf : fp xb (.logicRor op sz d n m sh) = some F) :
    Det xb (.logicRor op sz d n m sh) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_bicRor {sz : Size} {d : Reg} {n : Reg} {m : Reg} {sh : Nat} {F : Fp} (hf : fp xb (.bicRor sz d n m sh) = some F) :
    Det xb (.bicRor sz d n m sh) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_ror {sz : Size} {d : Reg} {n : Reg} {sh : Nat} {F : Fp} (hf : fp xb (.ror sz d n sh) = some F) :
    Det xb (.ror sz d n sh) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_extr {sz : Size} {d : Reg} {n : Reg} {m : Reg} {lsb : Nat} {F : Fp} (hf : fp xb (.extr sz d n m lsb) = some F) :
    Det xb (.extr sz d n m lsb) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_movz {sz : Size} {d : Reg} {imm : BitVec 16} {hw : Nat} {F : Fp} (hf : fp xb (.movz sz d imm hw) = some F) :
    Det xb (.movz sz d imm hw) F := by
  intro s t h s' he
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp only [exec] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, hcond, ite_true]
  · cases he

theorem det_movn {sz : Size} {d : Reg} {imm : BitVec 16} {hw : Nat} {F : Fp} (hf : fp xb (.movn sz d imm hw) = some F) :
    Det xb (.movn sz d imm hw) F := by
  intro s t h s' he
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp only [exec] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, hcond, ite_true]
  · cases he

theorem det_movk {sz : Size} {d : Reg} {imm : BitVec 16} {hw : Nat} {F : Fp} (hf : fp xb (.movk sz d imm hw) = some F) :
    Det xb (.movk sz d imm hw) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg] at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, ?_, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    simp only [exec, State.read, hcond, ite_true]
  · cases he

theorem det_str {sz : Size} {r n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.str sz r n off) = some F) :
    Det xb (.str sz r n off) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    simp only [exec, addr] at he ⊢
    split at he
    · rename_i ha
      simp only [Option.bind_some, ha, and_self, ite_true] at he ⊢
      simp (disch := simp [Nat.testBit_or]) only [State.read, hg] at he
      rw [← h.base] at he
      exact store_det h _ (by cases sz <;> decide) (fun o ho => by simpa [testBit_range] using ho)
        rfl rfl rfl s' he
    · cases he
  · cases hf

theorem det_strq {r : VReg} {n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.strq r n off) = some F) :
    Det xb (.strq r n off) F := by
  intro s t h s' he
  have hv := h.v
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    simp only [exec, addr] at he ⊢
    split at he
    · rename_i ha
      simp only [Option.bind_some, ha, and_self, ite_true] at he ⊢
      simp (disch := simp) only [hv] at he
      exact store_det h _ (by decide) (fun o ho => by simpa [testBit_range] using ho) rfl rfl rfl s' he
    · cases he
  · cases hf

theorem det_ldr {sz : Size} {r n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.ldr sz r n off) = some F) :
    Det xb (.ldr sz r n off) F := by
  intro s t h s' he
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    simp only [exec, addr] at he ⊢
    split at he
    · rename_i ha
      simp only [Option.bind_some, ha, and_self, ite_true] at he ⊢
      rw [load_congr (off := off) (n := sz.bytes) h (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2])] at he
      cases e : t.load (t.gpr n + BitVec.ofNat 64 off) sz.bytes with
      | none => rw [e] at he; cases he
      | some x =>
        rw [e] at he
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        exact ⟨_, rfl, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩
    · cases he
  · simp only [Option.some.injEq] at hf
    subst hf
    have hn' : s.gpr n = t.gpr n := h.gpr n (by simp)
    have hm : s.mem = t.mem := h.any rfl
    have hl : ∀ a k, t.load a k = s.load a k := fun a k => by simp only [State.load, hm, h.rd, h.wr]
    have ha' : addr t sz.bytes n off = addr s sz.bytes n off := by simp only [addr, hn']
    simp only [exec, ha', hl] at he ⊢
    cases ha : addr s sz.bytes n off with
    | none => rw [ha] at he; cases he
    | some a =>
      rw [ha] at he
      simp only [Option.bind_some] at he ⊢
      cases el : s.load a sz.bytes with
      | none => rw [el] at he; cases he
      | some x =>
        rw [el] at he
        simp only [Option.map_some, Option.some.injEq] at he ⊢
        subst he
        exact ⟨_, rfl, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩

theorem det_ldrq {r : VReg} {n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.ldrq r n off) = some F) :
    Det xb (.ldrq r n off) F := by
  intro s t h s' he
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    simp only [exec, addr] at he ⊢
    split at he
    · rename_i ha
      simp only [Option.bind_some, ha, and_self, ite_true] at he ⊢
      rw [load_congr (off := off) (n := 16) h (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2])] at he
      cases e : t.load (t.gpr n + BitVec.ofNat 64 off) 16 with
      | none => rw [e] at he; cases he
      | some x =>
        rw [e] at he
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        exact ⟨_, rfl, Writes.setV (t := t) _ _ (fun r hr => only_vbit hr) rfl rfl rfl⟩
    · cases he
  · simp only [Option.some.injEq] at hf
    subst hf
    have hn' : s.gpr n = t.gpr n := h.gpr n (by simp)
    have hm : s.mem = t.mem := h.any rfl
    have hl : ∀ a k, t.load a k = s.load a k := fun a k => by simp only [State.load, hm, h.rd, h.wr]
    have ha' : addr t 16 n off = addr s 16 n off := by simp only [addr, hn']
    simp only [exec, ha', hl] at he ⊢
    cases ha : addr s 16 n off with
    | none => rw [ha] at he; cases he
    | some a =>
      rw [ha] at he
      simp only [Option.bind_some] at he ⊢
      cases el : s.load a 16 with
      | none => rw [el] at he; cases he
      | some x =>
        rw [el] at he
        simp only [Option.map_some, Option.some.injEq] at he ⊢
        subst he
        exact ⟨_, rfl, Writes.setV (t := t) _ _ (fun r hr => only_vbit hr) rfl rfl rfl⟩

theorem det_ldp {t1 t2 n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.ldp t1 t2 n off) = some F) :
    Det xb (.ldp t1 t2 n off) F := by
  intro s t h s' he
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    have l1 := load_congr (off := off) (n := 8) h (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2])
    have l2 : s.load (s.gpr n + BitVec.ofNat 64 off + 8) 8 = t.load (t.gpr n + BitVec.ofNat 64 off + 8) 8 := by
      have := load_congr (off := off + 8) (n := 8) h (fun o h1 h2 => by simp [testBit_range]; omega_using [h1, h2])
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
    simp only [exec] at he ⊢
    split at he
    · rename_i hc
      rw [ite_eq_left_iff.mpr fun h => absurd hc h]
      rw [l1, l2] at he
      cases e1 : t.load (t.gpr n + BitVec.ofNat 64 off) 8 with
      | none => rw [e1] at he; cases he
      | some v1 =>
        cases e2 : t.load (t.gpr n + BitVec.ofNat 64 off + 8) 8 with
        | none => rw [e1, e2] at he; cases he
        | some v2 =>
          rw [e1, e2] at he
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at he ⊢
          subst he
          refine ⟨_, rfl, fun r hr => ?_, fun r hr => by simp at hr, fun c => by simp at c, fun o ho => by simp at ho⟩
          simp only [Nat.testBit_or, testBit_gbit, Bool.or_eq_true, decide_eq_true_eq] at hr
          simp only [State.write]
          rcases hr with rfl | rfl <;> simp
    · cases he
  · simp only [Option.some.injEq] at hf
    subst hf
    have hn' : s.gpr n = t.gpr n := h.gpr n (by simp)
    have hm : s.mem = t.mem := h.any rfl
    have hl : ∀ a k, t.load a k = s.load a k := fun a k => by simp only [State.load, hm, h.rd, h.wr]
    simp only [exec, hl, hn'] at he ⊢
    split at he
    · rename_i hc
      rw [ite_eq_left hc]
      cases e1 : s.load (t.gpr n + BitVec.ofNat 64 off) 8 with
      | none => rw [e1] at he; cases he
      | some v1 =>
        cases e2 : s.load (t.gpr n + BitVec.ofNat 64 off + 8) 8 with
        | none => rw [e1, e2] at he; cases he
        | some v2 =>
          rw [e1, e2] at he
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at he ⊢
          subst he
          refine ⟨_, rfl, fun r hr => ?_, fun r hr => by simp at hr, fun c => by simp at c, fun o ho => by simp at ho⟩
          simp only [Nat.testBit_or, testBit_gbit, Bool.or_eq_true, decide_eq_true_eq] at hr
          simp only [State.write]
          rcases hr with rfl | rfl <;> simp
    · cases he

theorem det_stp {t1 t2 n : Reg} {off : Nat} {F : Fp} (hf : fp xb (.stp t1 t2 n off) = some F) :
    Det xb (.stp t1 t2 n off) F := by
  intro s t h s' he
  simp only [fp] at hf
  split at hf
  · rename_i hn; subst hn
    simp only [Option.some.injEq] at hf
    subst hf
    have r1 : s.read .x t1 = t.read .x t1 := by simp only [State.read]; rw [h.gpr t1 (by simp [Nat.testBit_or])]
    have r2 : s.read .x t2 = t.read .x t2 := by simp only [State.read]; rw [h.gpr t2 (by simp [Nat.testBit_or])]
    simp only [exec] at he ⊢
    split at he
    · rename_i hc
      rw [ite_eq_left_iff.mpr fun h => absurd hc h]
      cases e1 : s.store (s.gpr n + BitVec.ofNat 64 off) 8 ((s.read .x t1).setWidth 64) with
      | none => rw [e1] at he; cases he
      | some s₁ =>
        rw [e1, Option.bind_some] at he
        obtain ⟨i1, rfl⟩ := store_eq e1
        obtain ⟨i2, rfl⟩ := store_eq he
        rw [← r1, ← r2, ← h.base]
        simp only [State.store, ← h.wr, i1, ite_true, Option.bind_some]
        simp only at i2
        simp only [i2, ite_true]
        refine ⟨_, rfl, fun r hr => by simp at hr, fun r hr => by simp at hr, fun c => by simp at c, fun o ho => ?_⟩
        simp only [testBit_range, decide_eq_true_eq] at ho
        simp only
        by_cases hlo : o < off + 8
        · rw [show s.gpr n + BitVec.ofNat 64 o = (s.gpr n + BitVec.ofNat 64 off) + BitVec.ofNat 64 (o - off) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' ho.1]]
          have nf : ∀ k < 8, (s.gpr n + BitVec.ofNat 64 off) + BitVec.ofNat 64 (o - off) ≠ s.gpr n + BitVec.ofNat 64 off + 8 + BitVec.ofNat 64 k :=
            fun k hk e => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
                show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
              have e' := congrArg BitVec.toNat e
              have := (s.gpr n).isLt
              simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at e'
              omega
          rw [write_frame _ _ _ _ _ nf, write_frame _ _ _ _ _ nf, write_at _ _ _ _ (by omega_using [ho.1, hlo]) (by decide),
            write_at _ _ _ _ (by omega_using [ho.1, hlo]) (by decide)]
        · rw [show s.gpr n + BitVec.ofNat 64 o = (s.gpr n + BitVec.ofNat 64 off + 8) + BitVec.ofNat 64 (o - off - 8) by
            rw [BitVec.add_assoc, BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
            congr 2; omega_using [ho.1, hlo]]
          rw [write_at _ _ _ _ (by omega_using [ho.2, hlo]) (by decide), write_at _ _ _ _ (by omega_using [ho.2, hlo]) (by decide)]
    · cases he
  · cases hf

theorem det_rev32 {d n : Reg} {F : Fp} (hf : fp xb (.rev32 d n) = some F) : Det xb (.rev32 d n) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  exact ⟨_, rfl, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩

theorem det_rev {d n : Reg} {F : Fp} (hf : fp xb (.rev d n) = some F) : Det xb (.rev d n) F := by
  intro s t h s' he
  have hg := h.gpr
  simp only [fp, Option.some.injEq] at hf
  subst hf
  simp (disch := simp [regFp, Nat.testBit_or]) only [exec, State.read, hg, Option.some.injEq] at he
  subst he
  exact ⟨_, rfl, Writes.write (t := t) _ _ _ (fun r hr => only_gbit hr) rfl rfl rfl⟩

theorem det_vop {op : VOp} {F : Fp} (hf : fp xb (.vop op) = some F) : Det xb (.vop op) F := by
  intro s t h s' he
  simp only [fp] at hf
  simp only [exec] at he ⊢
  rw [← VOp.det hf h]
  cases e : VOp.eval s op with
  | none => rw [e] at he; cases he
  | some p =>
    rw [e] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    obtain ⟨h1, h2, h3⟩ := VOp.fp_shape hf
    exact ⟨_, rfl, Writes.setV (t := t) _ _ (VOp.dst_eq hf e) h1 h2 h3⟩

theorem det {i : Instr} {F : Fp} (hf : fp xb i = some F) : Det xb i F := by
  cases i
  case add => exact det_add hf
  case sub => exact det_sub hf
  case mul => exact det_mul hf
  case umulh => exact det_umulh hf
  case madd => exact det_madd hf
  case logic => exact det_logic hf
  case adc => exact det_adc hf
  case sbc => exact det_sbc hf
  case csel => exact det_csel hf
  case adds => exact det_adds hf
  case subs => exact det_subs hf
  case adcs => exact det_adcs hf
  case sbcs => exact det_sbcs hf
  case addImm => exact det_addImm hf
  case subImm => exact det_subImm hf
  case lsr => exact det_lsr hf
  case lsl => exact det_lsl hf
  case extr => exact det_extr hf
  case logicRor => exact det_logicRor hf
  case bicRor => exact det_bicRor hf
  case ror => exact det_ror hf
  case movz => exact det_movz hf
  case movn => exact det_movn hf
  case movk => exact det_movk hf
  case str => exact det_str hf
  case strq => exact det_strq hf
  case ldr => exact det_ldr hf
  case ldrq => exact det_ldrq hf
  case ldp => exact det_ldp hf
  case stp => exact det_stp hf
  case rev32 => exact det_rev32 hf
  case rev => exact det_rev hf
  case vop => exact det_vop hf
  all_goals simp only [fp, reduceCtorEq] at hf

/-! ## Interleavings -/

/-- `c` interleaves `a` and `b`. -/
inductive Merge : List Instr → List Instr → List Instr → Prop
  | nil : Merge [] [] []
  | left {x : Instr} {c a b : List Instr} : Merge c a b → Merge (x :: c) (x :: a) b
  | right {y : Instr} {c a b : List Instr} : Merge c a b → Merge (y :: c) a (y :: b)

theorem Merge.append (a b : List Instr) : Merge (a ++ b) a b := by
  induction a with
  | nil =>
    induction b with
    | nil => exact .nil
    | cons y b ih => exact .right ih
  | cons x a ih => exact .left ih


/-! ## Independent instructions commute -/

theorem and_zero {a b i : Nat} (h : a &&& b = 0) (ha : a.testBit i = true) : b.testBit i = false := by
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and, Nat.zero_testBit] at this
  exact this

theorem lt_pow {m o : Nat} (hm : m >>> 65536 = 0) (h : m.testBit o = true) : o < 2 ^ 64 := by
  have : o < 65536 := by
    by_contra hc
    have := Nat.testBit_shiftRight m (i := 65536) (j := o - 65536)
    rw [hm, Nat.zero_testBit, show 65536 + (o - 65536) = o by omega_using [hc], h] at this
    exact Bool.noConfusion this
  omega_using [this]

/-- What independence says, one location at a time. -/
structure Indep (xb : Reg) (F G : Fp) : Prop where
  gw_gr : ∀ i, F.gw.testBit i = true → G.gr.testBit i = false
  gw_gw : ∀ i, F.gw.testBit i = true → G.gw.testBit i = false
  gw_gr' : ∀ i, G.gw.testBit i = true → F.gr.testBit i = false
  vw_vr : ∀ i, F.vw.testBit i = true → G.vr.testBit i = false
  vw_vw : ∀ i, F.vw.testBit i = true → G.vw.testBit i = false
  vw_vr' : ∀ i, G.vw.testBit i = true → F.vr.testBit i = false
  cw : F.cw = true → G.cr = false ∧ G.cw = false
  cw' : G.cw = true → F.cr = false
  mw_mr : ∀ o, F.mw.testBit o = true → G.mr.testBit o = false
  mw_mw : ∀ o, F.mw.testBit o = true → G.mw.testBit o = false
  mw_mr' : ∀ o, G.mw.testBit o = true → F.mr.testBit o = false
  nb : F.gw.testBit xb.ctorIdx = false
  nb' : G.gw.testBit xb.ctorIdx = false
  fmr : ∀ o, F.mr.testBit o = true → o < 2 ^ 64
  fmw : ∀ o, F.mw.testBit o = true → o < 2 ^ 64
  gmr : ∀ o, G.mr.testBit o = true → o < 2 ^ 64
  gmw : ∀ o, G.mw.testBit o = true → o < 2 ^ 64
  ma_mw : F.ma = true → ∀ o, G.mw.testBit o = false
  ma_mw' : G.ma = true → ∀ o, F.mw.testBit o = false

theorem Indep.of {F G : Fp} (h : F.indep xb G = true) : Indep xb F G := by
  simp only [Fp.indep, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => and_zero h2 hi, fun i hi => ?_, fun i hi => ?_,
    fun i hi => and_zero h4 hi, fun hc => ?_, fun hc => ?_, fun o ho => ?_, fun o ho => ?_,
    fun o ho => and_zero h8 ho, h9, h10, fun o ho => lt_pow h11 ho, fun o ho => lt_pow h12 ho,
    fun o ho => lt_pow h13 ho, fun o ho => lt_pow h14 ho, fun ha o => ?_, fun ha o => ?_⟩
  · have := and_zero h1 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := and_zero h1 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2
  · have := and_zero h3 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := and_zero h3 hi; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2
  · simp only [hc, Bool.true_and, Bool.or_eq_false_iff] at h5; exact h5
  · simp only [hc, Bool.true_and] at h6; exact h6
  · have := and_zero h7 ho; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1
  · have := and_zero h7 ho; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.2
  · have e : G.mw = 0 := by revert h15; simp [ha]
    simp [e]
  · have e : F.mw = 0 := by revert h16; simp [ha]
    simp [e]

theorem addr_ne {b : Addr} {o o' : Nat} (h : o ≠ o') (ho : o < 2 ^ 64) (ho' : o' < 2 ^ 64) :
    b + BitVec.ofNat 64 o ≠ b + BitVec.ofNat 64 o' := by
  intro e
  have e' : BitVec.ofNat 64 o = BitVec.ofNat 64 o' := by
    have := congrArg (fun x => x - b) e
    simpa only [BitVec.add_comm b, BitVec.add_sub_cancel] using this
  have := congrArg BitVec.toNat e'
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] at this
  exact h this

/-- Running an instruction keeps what an independent footprint reads. -/
theorem reads_of_frame {F G : Fp} (hI : Indep xb F G) {s s' : State} (hfr : Frame xb F s s') : Reads xb G s s' where
  gpr r hr := (hfr.gpr r (by
    cases e : F.gw.testBit r.ctorIdx
    · rfl
    · rw [hI.gw_gr _ e] at hr; exact Bool.noConfusion hr)).symm
  v r hr := (hfr.v r (by
    cases e : F.vw.testBit r.ctorIdx
    · rfl
    · rw [hI.vw_vr _ e] at hr; exact Bool.noConfusion hr)).symm
  c hc := (hfr.c (by
    cases e : F.cw
    · rfl
    · rw [(hI.cw e).1] at hc; exact Bool.noConfusion hc)).symm
  base := (hfr.gpr _ hI.nb).symm
  mem o ho := (hfr.mem _ fun o' ho' e => by
    have hne : o ≠ o' := fun h => by rw [h, hI.mw_mr _ ho'] at ho; exact Bool.noConfusion ho
    exact addr_ne hne (hI.gmr _ ho) (hI.fmw _ ho') e).symm
  any hG := funext fun x => (hfr.mem x fun o ho => by rw [hI.ma_mw' hG o] at ho; cases ho).symm
  rd := hfr.rd.symm
  wr := hfr.wr.symm

theorem Indep.symm {F G : Fp} (h : Indep xb F G) : Indep xb G F where
  gw_gr := h.gw_gr'
  gw_gw i hi := by
    cases e : F.gw.testBit i
    · rfl
    · rw [h.gw_gw _ e] at hi; exact Bool.noConfusion hi
  gw_gr' := h.gw_gr
  vw_vr := h.vw_vr'
  vw_vw i hi := by
    cases e : F.vw.testBit i
    · rfl
    · rw [h.vw_vw _ e] at hi; exact Bool.noConfusion hi
  vw_vr' := h.vw_vr
  cw hc := ⟨h.cw' hc, by
    cases e : F.cw
    · rfl
    · rw [(h.cw e).2] at hc; exact Bool.noConfusion hc⟩
  cw' hc := (h.cw hc).1
  mw_mr := h.mw_mr'
  mw_mw o ho := by
    cases e : F.mw.testBit o
    · rfl
    · rw [h.mw_mw _ e] at ho; exact Bool.noConfusion ho
  mw_mr' := h.mw_mr
  nb := h.nb'
  nb' := h.nb
  fmr := h.gmr
  fmw := h.gmw
  gmr := h.fmr
  gmw := h.fmw
  ma_mw := h.ma_mw'
  ma_mw' := h.ma_mw


theorem exec_comm {i j : Instr} {F G : Fp} (hi : fp xb i = some F) (hj : fp xb j = some G) (hI : Indep xb F G)
    (s : State) : (exec i s).bind (exec j) = (exec j s).bind (exec i) := by
  cases ei : exec i s with
  | none =>
    cases ej : exec j s with
    | none => rfl
    | some t1 =>
      simp only [Option.bind_none, Option.bind_some]
      cases e2 : exec i t1 with
      | none => rfl
      | some t2 =>
        obtain ⟨_, h, _⟩ := det hi t1 s (reads_of_frame hI.symm (frame hj ej)).symm t2 e2
        rw [ei] at h; cases h
  | some s1 =>
    cases ej : exec j s with
    | none =>
      simp only [Option.bind_none, Option.bind_some]
      cases e2 : exec j s1 with
      | none => rfl
      | some s2 =>
        obtain ⟨_, h, _⟩ := det hj s1 s (reads_of_frame hI (frame hi ei)).symm s2 e2
        rw [ej] at h; cases h
    | some t1 =>
      simp only [Option.bind_some]
      obtain ⟨s2, hs2, wG⟩ := det hj s s1 (reads_of_frame hI (frame hi ei)) t1 ej
      obtain ⟨t2, ht2, wF⟩ := det hi s t1 (reads_of_frame hI.symm (frame hj ej)) s1 ei
      rw [hs2, ht2]
      congr 1
      have f1 := frame hi ei
      have f2 := frame hj hs2
      have g1 := frame hj ej
      have g2 := frame hi ht2
      have x1 : s1.gpr xb = s.gpr xb := f1.gpr _ hI.nb
      have y1 : t1.gpr xb = s.gpr xb := g1.gpr _ hI.nb'
      apply state_ext
      · funext r
        cases hF : F.gw.testBit r.ctorIdx
        · cases hG : G.gw.testBit r.ctorIdx
          · rw [f2.gpr r hG, f1.gpr r hF, g2.gpr r hF, g1.gpr r hG]
          · rw [← wG.gpr r hG, g2.gpr r hF]
        · rw [f2.gpr r (hI.gw_gw _ hF), wF.gpr r hF]
      · rw [f2.sp, f1.sp, g2.sp, g1.sp]
      · cases hF : F.cw
        · cases hG : G.cw
          · rw [f2.c hG, f1.c hF, g2.c hF, g1.c hG]
          · rw [← wG.c hG, g2.c hF]
        · rw [f2.c (hI.cw hF).2, wF.c hF]
      · funext r
        cases hF : F.vw.testBit r.ctorIdx
        · cases hG : G.vw.testBit r.ctorIdx
          · rw [f2.v r hG, f1.v r hF, g2.v r hF, g1.v r hG]
          · rw [← wG.v r hG, g2.v r hF]
        · rw [f2.v r (hI.vw_vw _ hF), wF.v r hF]
      · funext x
        by_cases hx : ∃ o, F.mw.testBit o = true ∧ x = s.gpr xb + BitVec.ofNat 64 o
        · obtain ⟨o, ho, rfl⟩ := hx
          have hFG : ∀ o', G.mw.testBit o' = true → o ≠ o' := fun o' ho' h => by
            subst h; rw [hI.mw_mw _ ho] at ho'; exact Bool.noConfusion ho'
          rw [f2.mem _ fun o' ho' e => addr_ne (hFG o' ho') (hI.fmw _ ho) (hI.gmw _ ho') (by rw [e, x1]),
            ← x1, wF.mem o ho]
        · by_cases hy : ∃ o, G.mw.testBit o = true ∧ x = s.gpr xb + BitVec.ofNat 64 o
          · obtain ⟨o, ho, rfl⟩ := hy
            have hGF : ∀ o', F.mw.testBit o' = true → o ≠ o' := fun o' ho' h => by
              subst h; rw [hI.symm.mw_mw _ ho] at ho'; exact Bool.noConfusion ho'
            rw [g2.mem _ fun o' ho' e => addr_ne (hGF o' ho') (hI.gmw _ ho) (hI.fmw _ ho') (by rw [e, y1])]
            have w := wG.mem o ho
            rw [y1] at w
            exact w.symm
          · have nF : ∀ o, F.mw.testBit o = true → x ≠ s.gpr xb + BitVec.ofNat 64 o :=
              fun o ho e => hx ⟨o, ho, e⟩
            have nG : ∀ o, G.mw.testBit o = true → x ≠ s.gpr xb + BitVec.ofNat 64 o :=
              fun o ho e => hy ⟨o, ho, e⟩
            rw [f2.mem x (by rw [x1]; exact nG), f1.mem x nF, g2.mem x (by rw [y1]; exact nF), g1.mem x nG]
      · rw [f2.rd, f1.rd, g2.rd, g1.rd]
      · rw [f2.wr, f1.wr, g2.wr, g1.wr]
      · rw [f2.unknowns, f1.unknowns, g2.unknowns, g1.unknowns]
      · rw [f2.syms, f1.syms, g2.syms, g1.syms]
      · rw [f2.dit, f1.dit, g2.dit, g1.dit]


/-! ## Blocks -/

/-- Every instruction of `a` is independent of every instruction of `b`. -/
def Indeps (xb : Reg) (a b : List Instr) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, ∃ F G, fp xb x = some F ∧ fp xb y = some G ∧ Indep xb F G

theorem comm_block {y : Instr} {a : List Instr}
    (ha : ∀ x ∈ a, ∃ F G, fp xb x = some F ∧ fp xb y = some G ∧ Indep xb F G) (s : State) :
    (exec y s).bind (runBlock isa a) = (runBlock isa a s).bind (exec y) := by
  induction a generalizing s with
  | nil =>
    show (exec y s).bind some = exec y s
    cases exec y s <;> rfl
  | cons x a ih =>
    obtain ⟨F, G, hx, hy, hI⟩ := ha x List.mem_cons_self
    show (exec y s).bind (fun u => (exec x u).bind (runBlock isa a)) =
      ((exec x s).bind (runBlock isa a)).bind (exec y)
    rw [← Option.bind_assoc, exec_comm hy hx hI.symm, Option.bind_assoc, Option.bind_assoc]
    congr 1
    funext u
    exact ih (fun x' hx' => ha x' (List.mem_cons_of_mem _ hx')) u

theorem runBlock_append (a b : List Instr) (s : State) :
    runBlock isa (a ++ b) s = (runBlock isa a s).bind (runBlock isa b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih =>
    show (exec x s).bind (runBlock isa (a ++ b)) = ((exec x s).bind (runBlock isa a)).bind (runBlock isa b)
    rw [Option.bind_assoc]
    congr 1
    funext u
    exact ih u

theorem run_merge {c a b : List Instr} (hm : Merge c a b) (hind : Indeps xb a b) (s : State) :
    runBlock isa c s = runBlock isa (a ++ b) s := by
  induction hm generalizing s with
  | nil => rfl
  | @left x c a b _ ih =>
    show (exec x s).bind (runBlock isa c) = (exec x s).bind (runBlock isa (a ++ b))
    congr 1
    funext u
    exact ih (fun x' hx' y hy => hind x' (List.mem_cons_of_mem _ hx') y hy) u
  | @right y c a b _ ih =>
    show (exec y s).bind (runBlock isa c) = runBlock isa (a ++ y :: b) s
    have ih' : runBlock isa c = runBlock isa (a ++ b) :=
      funext (ih (fun x hx y' hy' => hind x hx y' (List.mem_cons_of_mem _ hy')))
    have ap : runBlock isa (a ++ b) = fun u => (runBlock isa a u).bind (runBlock isa b) :=
      funext (runBlock_append a b)
    rw [ih', ap, runBlock_append, ← Option.bind_assoc,
      comm_block (fun x hx => hind x hx y List.mem_cons_self) s, Option.bind_assoc]
    rfl

/-! ## Checking independence on unions -/

/-- Everything `F` touches, `A` touches. -/
structure Sub (F A : Fp) : Prop where
  gr : ∀ i, F.gr.testBit i = true → A.gr.testBit i = true
  gw : ∀ i, F.gw.testBit i = true → A.gw.testBit i = true
  vr : ∀ i, F.vr.testBit i = true → A.vr.testBit i = true
  vw : ∀ i, F.vw.testBit i = true → A.vw.testBit i = true
  cr : F.cr = true → A.cr = true
  cw : F.cw = true → A.cw = true
  mr : ∀ i, F.mr.testBit i = true → A.mr.testBit i = true
  mw : ∀ i, F.mw.testBit i = true → A.mw.testBit i = true
  ma : F.ma = true → A.ma = true

theorem Sub.left (F B : Fp) : Sub F (F.union B) := by
  constructor <;> intros <;> simp_all [Fp.union, Nat.testBit_or]

theorem Sub.right (F B : Fp) : Sub B (F.union B) := by
  constructor <;> intros <;> simp_all [Fp.union, Nat.testBit_or]

theorem Sub.trans {F A B : Fp} (h₁ : Sub F A) (h₂ : Sub A B) : Sub F B :=
  ⟨fun i h => h₂.gr i (h₁.gr i h), fun i h => h₂.gw i (h₁.gw i h), fun i h => h₂.vr i (h₁.vr i h),
    fun i h => h₂.vw i (h₁.vw i h), fun h => h₂.cr (h₁.cr h), fun h => h₂.cw (h₁.cw h),
    fun i h => h₂.mr i (h₁.mr i h), fun i h => h₂.mw i (h₁.mw i h), fun h => h₂.ma (h₁.ma h)⟩

theorem false_of_sub {a b : Bool} (h : a = true → b = true) (hb : b = false) : a = false := by
  cases a <;> simp_all

theorem Indep.mono {A B F G : Fp} (h : Indep xb A B) (hF : Sub F A) (hG : Sub G B) : Indep xb F G where
  gw_gr i hi := false_of_sub (hG.gr i) (h.gw_gr i (hF.gw i hi))
  gw_gw i hi := false_of_sub (hG.gw i) (h.gw_gw i (hF.gw i hi))
  gw_gr' i hi := false_of_sub (hF.gr i) (h.gw_gr' i (hG.gw i hi))
  vw_vr i hi := false_of_sub (hG.vr i) (h.vw_vr i (hF.vw i hi))
  vw_vw i hi := false_of_sub (hG.vw i) (h.vw_vw i (hF.vw i hi))
  vw_vr' i hi := false_of_sub (hF.vr i) (h.vw_vr' i (hG.vw i hi))
  cw hc := ⟨false_of_sub hG.cr (h.cw (hF.cw hc)).1, false_of_sub hG.cw (h.cw (hF.cw hc)).2⟩
  cw' hc := false_of_sub hF.cr (h.cw' (hG.cw hc))
  mw_mr o ho := false_of_sub (hG.mr o) (h.mw_mr o (hF.mw o ho))
  mw_mw o ho := false_of_sub (hG.mw o) (h.mw_mw o (hF.mw o ho))
  mw_mr' o ho := false_of_sub (hF.mr o) (h.mw_mr' o (hG.mw o ho))
  nb := false_of_sub (hF.gw _) h.nb
  nb' := false_of_sub (hG.gw _) h.nb'
  fmr o ho := h.fmr o (hF.mr o ho)
  fmw o ho := h.fmw o (hF.mw o ho)
  gmr o ho := h.gmr o (hG.mr o ho)
  gmw o ho := h.gmw o (hG.mw o ho)
  ma_mw ha o := false_of_sub (hG.mw o) (h.ma_mw (hF.ma ha) o)
  ma_mw' ha o := false_of_sub (hF.mw o) (h.ma_mw' (hG.ma ha) o)

theorem blockFp_sub {a : List Instr} {A : Fp} (ha : blockFp xb a = some A) :
    ∀ x ∈ a, ∃ F, fp xb x = some F ∧ Sub F A := by
  induction a generalizing A with
  | nil => intro x hx; cases hx
  | cons y a ih =>
    simp only [blockFp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨F, hy, B, hb, rfl⟩ := ha
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨F, hy, Sub.left F B⟩
    · obtain ⟨F', hx', hs⟩ := ih hb x hx
      exact ⟨F', hx', hs.trans (Sub.right F B)⟩

theorem indeps_of {a b : List Instr} {A B : Fp} (ha : blockFp xb a = some A) (hb : blockFp xb b = some B)
    (h : A.indep xb B = true) : Indeps xb a b := by
  intro x hx y hy
  obtain ⟨F, hx', hF⟩ := blockFp_sub ha x hx
  obtain ⟨G, hy', hG⟩ := blockFp_sub hb y hy
  exact ⟨F, G, hx', hy', (Indep.of h).mono hF hG⟩

/-- Independence by evaluating both blocks' footprints. -/
theorem indeps_of_check {a b : List Instr}
    (h : ((blockFp xb a).bind fun A => (blockFp xb b).map fun B => A.indep xb B) = some true) : Indeps xb a b := by
  cases ha : blockFp xb a with
  | none => rw [ha] at h; cases h
  | some A =>
    cases hb : blockFp xb b with
    | none => rw [ha, hb] at h; cases h
    | some B =>
      rw [ha, hb] at h
      exact indeps_of ha hb (Option.some.inj h)

theorem Merge.nil_left : ∀ b : List Instr, Merge b [] b
  | [] => .nil
  | _ :: b => .right (Merge.nil_left b)

theorem Merge.nil_right : ∀ a : List Instr, Merge a a []
  | [] => .nil
  | _ :: a => .left (Merge.nil_right a)

theorem runBlock_of_WP {is : List Instr} {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    ∃ s', runBlock isa is s = some s' ∧ Q s' := by
  induction is generalizing s with
  | nil => exact ⟨s, rfl, WP.block_nil_iff.mp h⟩
  | cons i is ih =>
    obtain ⟨s₁, h₁, h₂⟩ := WP.block_cons_iff.mp h
    obtain ⟨s', h', hq⟩ := ih h₂
    have h₁' : exec i s = some s₁ := h₁
    exact ⟨s', by show (exec i s).bind (runBlock isa is) = _; rw [h₁']; exact h', hq⟩

/-- An interleaving of independent blocks runs as the first block and then the second. -/
theorem WP.merge {c a b : List Instr} (hm : Merge c a b) (hind : Indeps xb a b) {s : State}
    {Q : State → Prop} (h : WP isa (.block (a ++ b)) s Q) : WP isa (.block c) s Q := by
  obtain ⟨s', h', hq⟩ := runBlock_of_WP h
  exact WP.of_runBlock ⟨s', by rw [run_merge hm hind]; exact h', hq⟩

/-! ## Weaving -/

open VG.Impl.AArch64Weave (weave weaveGo) in
theorem weaveGo_merge (n m : Nat) : ∀ f i j (a b : List Instr), Merge (weaveGo n m f i j a b) a b
  | 0, _, _, a, b => Merge.append a b
  | _ + 1, _, _, [], b => Merge.nil_left b
  | _ + 1, _, _, x :: a, [] => Merge.nil_right (x :: a)
  | f + 1, i, j, x :: a, y :: b => by
    rw [weaveGo]
    split
    · exact .left (weaveGo_merge n m f _ _ _ _)
    · exact .right (weaveGo_merge n m f _ _ _ _)

theorem weave_merge (a b : List Instr) : Merge (VG.Impl.AArch64Weave.weave a b) a b :=
  weaveGo_merge _ _ _ _ _ _ _

/-- Independent blocks, interleaved, run as the first and then the second. -/
theorem WP.weave {a b : List Instr} (hind : Indeps xb a b) {s : State}
    {Q : State → Prop} (h : WP isa (.block a) s fun t => WP isa (.block b) t Q) :
    WP isa (.block (VG.Impl.AArch64Weave.weave a b)) s Q :=
  WP.merge (weave_merge a b) hind (WP.block_append_iff.mpr h)

end VG.AArch64.Interleave
