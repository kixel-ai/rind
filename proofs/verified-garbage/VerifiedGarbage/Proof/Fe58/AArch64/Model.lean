module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# AArch64: code that works in one area of words

A state as such code sees it (`M`): the registers, the carry, and the words of an area (`Area`: an address, which `x0`
holds, and a number of words, 512 or more; an address is the area of its 512 words). An
instruction on them is `ex`, which fails where the instruction is not one of those modelled or a load or store is not of
words of the area. `T b c m Q` says that the code `c`, run from any machine state that looks like `m`, ends in one that looks
like an `m'` with `Q m'`, and changes nothing else.
-/

-- separate module: the model of the machine, which the kernels' and the loop's proofs share
@[expose] public section

namespace VG.Proof.Fe58.AArch64

open VG VG.AArch64
open VG.Proof.Mont (off word ofs)
open VG.Proof.Weierstrass (Unch)

/-- The area: its address, and its number of words. -/
structure Area where
  base : Addr
  n : Nat
  le : 512 ≤ n
  hi : n ≤ 4096

/-- The 512 words from an address. -/
instance : Coe Addr Area := ⟨fun b => ⟨b, 512, Nat.le_refl _, by decide⟩⟩

/-- What such code does not change: the memory outside the area, where it can read, and the symbols' addresses. -/
structure Env where
  rg : List Region
  o : Mem
  sy : String → Addr

/-- The registers, the carry, and the area's words. -/
structure M where
  g : Reg → BitVec 64
  c : Bool
  v : VReg → BitVec 128
  w : Nat → BitVec 64
  e : Env

def env (b : Area) (s : State) : Env := ⟨s.rd ++ s.wr, fun a => if ofs b.base a < 8 * b.n then 0 else s.mem a, s.syms⟩

/-- The machine's state as the code sees it. -/
def look (b : Area) (s : State) : M := ⟨s.gpr, s.c, s.v, fun i => if i < b.n then word s.mem b.base (8 * i) else 0, env b s⟩

def M.set (m : M) (d : Reg) (x : BitVec 64) : M := { m with g := fun r => if r = d then x else m.g r }
def M.setV (m : M) (d : VReg) (x : BitVec 128) : M := { m with v := fun r => if r = d then x else m.v r }
def M.put (m : M) (i : Nat) (x : BitVec 64) : M := { m with w := fun j => if j = i then x else m.w j }
def M.awc (m : M) (d : Reg) (x y : BitVec 64) (c : Bool) : M :=
  { m.set d (x + y + BitVec.ofNat 64 c.toNat) with c := decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) }

/-- The word at `[n, #o]`: its number in the area. -/
def M.ix (b : Area) (m : M) (n : Reg) (o : Nat) : Option Nat :=
  if o % 8 = 0 ∧ (m.g n - b.base).toNat % 8 = 0 ∧ (m.g n - b.base).toNat + o < 8 * b.n then some (((m.g n - b.base).toNat + o) / 8) else none

/-- A state for the vector operations, which read only registers. -/
def M.st (m : M) : State := { gpr := m.g, sp := 0, v := m.v, mem := fun _ => 0, rd := [], wr := [] }

/-- The 16 bytes at `a`, outside the area. -/
def M.tab (b : Area) (m : M) (a : Addr) : Option (BitVec 128) :=
  if InRegions m.e.rg a 16 ∧ (∀ i : Fin 16, 8 * b.n ≤ ofs b.base (a + BitVec.ofNat 64 i)) then some (m.e.o.read a 16) else none

/-- An instruction. -/
def ex (b : Area) : Instr → M → Option M
  | .add .x d n k, m => some (m.set d (m.g n + m.g k))
  | .sub .x d n k, m => some (m.set d (m.g n - m.g k))
  | .adds .x d n k, m => some (m.awc d (m.g n) (m.g k) false)
  | .adcs .x d n k, m => some (m.awc d (m.g n) (m.g k) m.c)
  | .subs .x d n k, m => some (m.awc d (m.g n) (~~~m.g k) true)
  | .sbcs .x d n k, m => some (m.awc d (m.g n) (~~~m.g k) m.c)
  | .adc .x d n k, m => some (m.set d (m.g n + m.g k + BitVec.ofNat 64 m.c.toNat))
  | .sbc .x d n k, m => some (m.set d (m.g n + ~~~m.g k + BitVec.ofNat 64 m.c.toNat))
  | .csel .x d n k, m => some (m.set d (if m.c then m.g n else m.g k))
  | .addImm .x d n i, m => if i < 4096 then some (m.set d (m.g n + BitVec.ofNat 64 i)) else none
  | .subImm .x d n i, m => if i < 4096 then some (m.set d (m.g n - BitVec.ofNat 64 i)) else none
  | .logic .and .x d n k, m => some (m.set d (m.g n &&& m.g k))
  | .logic .orr .x d n k, m => some (m.set d (m.g n ||| m.g k))
  | .logic .eor .x d n k, m => some (m.set d (m.g n ^^^ m.g k))
  | .extr .x d n k l, m => if l < 64 then some (m.set d ((m.g n ++ m.g k).extractLsb' l 64)) else none
  | .lsr .x d n k, m => if k < 64 then some (m.set d (m.g n >>> k)) else none
  | .lsl .x d n k, m => if k < 64 then some (m.set d (m.g n <<< k)) else none
  | .mul .x d n k, m => some (m.set d (m.g n * m.g k))
  | .umulh d n k, m => some (m.set d (BitVec.ofNat 64 ((m.g n).toNat * (m.g k).toNat / 2 ^ 64)))
  | .movz .x d i 0, m => some (m.set d (i.setWidth 64))
  | .movn .x d i 0, m => some (m.set d (~~~i.setWidth 64))
  | .movk .x d i 3, m => some (m.set d ((m.g d &&& 0xFFFFFFFFFFFF) ||| i.setWidth 64 <<< 48))
  | .ldr .x t n o, m => (m.ix b n o).map fun i => m.set t (m.w i)
  | .str .x t n o, m => (m.ix b n o).map fun i => m.put i (m.g t)
  | .ldp t t' n o, m =>
    if t ≠ t' ∧ o ≤ 504 then
      match m.ix b n o, m.ix b n (o + 8) with
      | some i, some j => some ((m.set t (m.w i)).set t' (m.w j))
      | _, _ => none
    else none
  | .stp t t' n o, m =>
    if o ≤ 504 then
      match m.ix b n o, m.ix b n (o + 8) with
      | some i, some j => some ((m.put i (m.g t)).put j (m.g t'))
      | _, _ => none
    else none
  | .ldrq t n o, m =>
    if o % 16 = 0 then
      match m.ix b n o, m.ix b n (o + 8) with
      | some i, some j => some (m.setV t (ofVDwords (m.w i) (m.w j)))
      | _, _ => if o < 65536 then (m.tab b (m.g n + BitVec.ofNat 64 o)).map (m.setV t) else none
    else none
  | .strq t n o, m =>
    if o % 16 = 0 then
      match m.ix b n o, m.ix b n (o + 8) with
      | some i, some j => some ((m.put i (vdword (m.v t) 0)).put j (vdword (m.v t) 1))
      | _, _ => none
    else none
  | .umov .x d n i, m => if i < 2 then some (m.set d ((m.v n).extractLsb' (64 * i) 64)) else none
  | .vop op, m => (op.eval m.st).map fun x => m.setV x.1 x.2
  | .adrSym d n, m => some (m.set d (m.e.sy n))
  | _, _ => none

/-- The area can be read and written, and `x0` points to it. -/
structure Ar (b : Area) (s : State) : Prop where
  wrN : ∀ d n, d + n ≤ 8 * b.n → 0 < n → InRegions s.wr (off b.base d) n
  nowrapN : b.base.toNat + 8 * b.n ≤ 2 ^ 64

/-- What the code does not change. -/
structure Fr (b : Area) (s t : State) : Prop where
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  memN : Unch b.base [(0, 8 * b.n)] s.mem t.mem

/-- For the 512 words from an address. -/
theorem Ar.wr {b : Addr} {s : State} (h : Ar b s) : ∀ d n, d + n ≤ 4096 → 0 < n → InRegions s.wr (off b d) n := h.wrN
theorem Ar.nowrap {b : Addr} {s : State} (h : Ar b s) : b.toNat + 4096 ≤ 2 ^ 64 := h.nowrapN
theorem Fr.mem {b : Addr} {s t : State} (h : Fr b s t) : Unch b [(0, 4096)] s.mem t.mem := h.memN

theorem Fr.refl (b : Area) (s : State) : Fr b s s := ⟨rfl, rfl, rfl, Unch.refl _ _ _⟩
theorem Fr.trans {b : Area} {s t u : State} (h : Fr b s t) (k : Fr b t u) : Fr b s u :=
  ⟨k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, (h.memN.trans k.memN).mono (by simp)⟩
theorem Ar.of {b : Area} {s t : State} (h : Ar b s) (k : Fr b s t) : Ar b t := ⟨by rw [k.wr]; exact h.wrN, h.nowrapN⟩

theorem env_eq {b : Area} {s t : State} (f : Fr b s t) (h : t.syms = s.syms) : env b t = env b s := by
  unfold env
  rw [f.rd, f.wr, h]
  refine congrArg (fun o => Env.mk _ o _) (funext fun a => ?_)
  split
  · rfl
  · exact f.memN a fun w hw => by rw [List.mem_singleton.mp hw]; exact .inr (by omega_using [‹¬ _›])

theorem look_set (b : Area) (s : State) (d : Reg) (x : BitVec 64) : look b (s.write .x d x) = (look b s).set d x := by
  simp only [look, env, M.set, State.write, BitVec.setWidth_eq]

theorem look_awc (b : Area) (s : State) (d : Reg) (x y : BitVec 64) (c : Bool) :
    look b (s.addWithCarry .x d x y c) = (look b s).awc d x y c := by
  simp only [look, env, M.awc, M.set, State.addWithCarry, State.write, BitVec.setWidth_eq]

theorem look_put {b : Area} {s : State} (h : Ar b s) {i : Nat} (hi : i < b.n) (x : BitVec 64) :
    look b { s with mem := s.mem.writeW (off b.base (8 * i)) x } = (look b s).put i x ∧
      Fr b s { s with mem := s.mem.writeW (off b.base (8 * i)) x } := by
  have hn := h.nowrapN
  have f : Fr b s { s with mem := s.mem.writeW (off b.base (8 * i)) x } := ⟨rfl, rfl, rfl, (Mont.writeW_outside s.mem b.base x (by omega_using [hi, b.hi])).unch.cover fun w hw =>
    ⟨_, List.mem_singleton_self _, Nat.zero_le _, by rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hi]⟩⟩
  refine ⟨?_, f⟩
  simp only [look, M.put, M.mk.injEq, true_and, env_eq f rfl, and_true]
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [hi, ite_true]
    exact Mont.word_writeW_self ..
  · simp only [hj, ite_false]
    split
    · exact (Mont.writeW_outside s.mem b.base x (by omega_using [hi, b.hi])).word (by omega_using [hj]) (by omega_arith)
    · rfl

theorem ix_some {b : Area} {s : State} (h : Ar b s) {n : Reg} {o i : Nat} (hx : (look b s).ix b n o = some i) :
    i < b.n ∧ s.gpr n + BitVec.ofNat 64 o = off b.base (8 * i) ∧ o % 8 = 0 ∧ o < 32768 ∧
      InRegions s.wr (s.gpr n + BitVec.ofNat 64 o) 8 ∧ InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 o) 8 := by
  unfold M.ix at hx
  split at hx
  · rename_i hc
    obtain ⟨h1, h3, h4⟩ := hc
    simp only [Option.some.injEq] at hx
    have hl : 8 * i = ((look b s).g n - b.base).toNat + o := by omega_using [hx, h1, h3]
    have he : s.gpr n + BitVec.ofNat 64 o = off b.base (8 * i) := by
      rw [hl]
      show _ = b.base + BitVec.ofNat 64 ((s.gpr n - b.base).toNat + o)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
      have := b.base.isLt; have := (s.gpr n).isLt
      omega_arith
    have hi : i < b.n := by omega_using [hl, h4]
    have hr := h.wrN (8 * i) 8 (by omega_using [hi]) (by decide)
    refine ⟨hi, he, h1, by omega_using [h4, b.hi], he ▸ hr, he ▸ ?_⟩
    obtain ⟨r, hr, hc⟩ := hr
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · exact absurd hx (by simp)

theorem look_wN {b : Area} {s : State} {i : Nat} (hi : i < b.n) : (look b s).w i = word s.mem b.base (8 * i) := by
  simp only [look, hi, ite_true]

theorem look_w {b : Area} {s : State} {i : Nat} (hi : i < 512) : (look b s).w i = word s.mem b.base (8 * i) :=
  look_wN (Nat.lt_of_lt_of_le hi b.le)

theorem eval_st (b : Area) (s : State) (op : VOp) : op.eval s = op.eval (look b s).st := by
  cases op <;> first | rfl | (rename_i a _ _; cases a <;> rfl) | (rename_i a _ _ _; cases a <;> rfl)

theorem put2 {b : Area} {s : State} (h : Ar b s) {i j : Nat} (hi : i < b.n) (hj : j < b.n) {p q : Addr} (hp : p = off b.base (8 * i))
    (hq : q = off b.base (8 * j)) (x y : BitVec 64) :
    look b { s with mem := (s.mem.writeW p x).writeW q y } = ((look b s).put i x).put j y ∧
      Fr b s { s with mem := (s.mem.writeW p x).writeW q y } := by
  subst hp hq
  obtain ⟨e1, f1⟩ := look_put h hi x
  obtain ⟨e2, f2⟩ := look_put (h.of f1) hj y
  exact ⟨e2.trans (congrArg (M.put · j y) e1), f1.trans f2⟩

theorem in16 {b : Area} {s : State} (h : Ar b s) {n : Reg} {o i j : Nat} (hi : (look b s).ix b n o = some i)
    (hj : (look b s).ix b n (o + 8) = some j) : InRegions s.wr (s.gpr n + BitVec.ofNat 64 o) 16 ∧
      InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 o) 16 := by
  obtain ⟨_, p2, _⟩ := ix_some h hi
  obtain ⟨q1, _⟩ := ix_some h hj
  have e : j = i + 1 := by
    unfold M.ix at hi hj
    split at hi
    · split at hj
      · simp only [Option.some.injEq] at hi hj
        omega_using [hi, hj]
      · exact absurd hj (by simp)
    · exact absurd hi (by simp)
  have hr := h.wrN (8 * i) 16 (by omega_using [e, q1]) (by decide)
  rw [p2]
  refine ⟨hr, ?_⟩
  obtain ⟨r, hr, hc⟩ := hr
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem exec_ldp {s : State} {t1 t2 n : Reg} {off : Nat} (ht : t1 ≠ t2) (ho : off % 8 = 0 ∧ off ≤ 504)
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 8)
    (h2 : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off + 8) 8) :
    exec (.ldp t1 t2 n off) s =
      some ((s.write .x t1 (s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 64)).write .x t2
        (s.mem.readW (s.gpr n + BitVec.ofNat 64 off + 8) 64)) := by
  obtain hc : t1 ≠ t2 ∧ off % 8 = 0 ∧ off ≤ 504 := ⟨ht, ho⟩
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true hc), State.load, h1, h2, ite_true, Option.bind_some,
    Option.map_some, Mem.readW]

theorem exec_stp {s : State} {t1 t2 n : Reg} {off : Nat} (ho : off % 8 = 0 ∧ off ≤ 504)
    (h1 : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 8)
    (h2 : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off + 8) 8) :
    exec (.stp t1 t2 n off) s = some { s with mem :=
      ((s.mem.writeW (s.gpr n + BitVec.ofNat 64 off) (s.gpr t1)).writeW
        (s.gpr n + BitVec.ofNat 64 off + 8) (s.gpr t2)) } := by
  simp only [exec, ite_eq_left_of_eq_true _ _ (eq_true ho), State.store, State.read, h1, h2, ite_true,
    Option.bind_some, Mem.writeW, Size.bits, BitVec.setWidth_eq]

theorem tab_some {b : Area} {s : State} {a : Addr} {x : BitVec 128} (h : (look b s).tab b a = some x) : InRegions (s.rd ++ s.wr) a 16 ∧ x = s.mem.read a 16 := by
  unfold M.tab at h
  split at h
  · rename_i hc
    exact ⟨hc.1, (Option.some.inj h).symm.trans (Mem.read_congr fun i hi => ite_eq_right (Nat.not_lt.mpr (hc.2 ⟨i, hi⟩)))⟩
  · cases h

/-- An instruction on the machine. -/
theorem ex_ok {b : Area} {s : State} (h : Ar b s) {i : Instr} {m : M} (hx : ex b i (look b s) = some m) :
    ∃ t, exec i s = some t ∧ look b t = m ∧ Fr b s t := by
  have wr (d : Reg) (x : BitVec 64) : look b (s.write .x d x) = (look b s).set d x ∧ Fr b s (s.write .x d x) :=
    ⟨look_set .., rfl, rfl, rfl, Unch.refl _ _ _⟩
  have aw (d : Reg) (x y : BitVec 64) (c : Bool) :
      look b (s.addWithCarry .x d x y c) = (look b s).awc d x y c ∧ Fr b s (s.addWithCarry .x d x y c) :=
    ⟨look_awc .., rfl, rfl, rfl, Unch.refl _ _ _⟩
  unfold ex at hx
  split at hx
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact aw ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact aw ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact aw ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact aw ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · split at hx
    · rename_i hi; cases hx; exact ⟨_, exec_addImm_x hi, by simp only [State.read, BitVec.setWidth_eq]; exact wr ..⟩
    · cases hx
  · split at hx
    · rename_i hi; cases hx; exact ⟨_, exec_subImm_x hi, by simp only [State.read, BitVec.setWidth_eq]; exact wr ..⟩
    · cases hx
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · split at hx
    · rename_i hi; cases hx; exact ⟨_, exec_extr hi, by simp only [State.read, BitVec.setWidth_eq]; exact wr ..⟩
    · cases hx
  · split at hx
    · rename_i hi; cases hx; exact ⟨_, exec_lsr_x hi, by simp only [State.read, BitVec.setWidth_eq]; exact wr ..⟩
    · cases hx
  · split at hx
    · rename_i hi; cases hx
      simp only [exec, Size.bits, hi, ite_true, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
    · cases hx
  · cases hx; simp only [exec, State.read, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']; exact wr ..
  · cases hx; exact ⟨_, rfl, wr ..⟩
  · cases hx; exact ⟨_, by simp only [exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Nat.mul_zero, BitVec.shiftLeft_zero, Size.bits], wr ..⟩
  · cases hx; exact ⟨_, by simp only [exec, show 16 * 0 < Size.x.bits from by decide, ite_true, Nat.mul_zero, BitVec.shiftLeft_zero, Size.bits], wr ..⟩
  · cases hx; exact ⟨_, by simp only [exec, show 16 * 3 < Size.x.bits from by decide, ite_true]; rfl, wr ..⟩
  · rename_i t n o _
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := ix_some h hk
    exact ⟨_, exec_ldr_x ⟨h3, h4⟩ h6, by rw [h2, look_wN h1]; exact wr ..⟩
  · rename_i t n o _
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := ix_some h hk
    exact ⟨_, exec_str_x ⟨h3, h4⟩ h5, by rw [h2]; exact look_put h h1 _⟩
  · rename_i _ t t' n o
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j hi hj
        cases hx
        obtain ⟨p1, p2, p3, _, p5, p6⟩ := ix_some h hi
        obtain ⟨q1, q2, _, _, _, q6⟩ := ix_some h hj
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at q2 q6
        refine ⟨_, exec_ldp hc.1 ⟨p3, hc.2⟩ p6 q6, ?_⟩
        rw [p2] at q2 ⊢
        rw [look_wN p1, look_wN q1, show word s.mem b.base (8 * j) = s.mem.readW (off b.base (8 * i) + 8) 64 from
          congrArg (s.mem.readW · 64) q2.symm]
        exact ⟨(look_set ..).trans (congrArg (fun m => M.set m t' _) (look_set ..)), rfl, rfl, rfl, Unch.refl _ _ _⟩
      · cases hx
    · cases hx
  · rename_i _ t t' n o
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j hi hj
        cases hx
        obtain ⟨p1, p2, p3, _, p5, _⟩ := ix_some h hi
        obtain ⟨q1, q2, _, _, q5, _⟩ := ix_some h hj
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at q2 q5
        refine ⟨_, exec_stp ⟨p3, hc⟩ p5 q5, ?_⟩
        exact put2 h p1 q1 p2 q2 _ _
      · cases hx
    · cases hx
  · rename_i _ t n o
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j hi hj
        cases hx
        obtain ⟨p1, p2, p3, p4, _, _⟩ := ix_some h hi
        obtain ⟨q1, q2, _, _, _, _⟩ := ix_some h hj
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at q2
        have hr := (in16 h hi hj).2
        refine ⟨s.setV t (s.mem.read (s.gpr n + BitVec.ofNat 64 o) 16), ?_, ?_⟩
        · simp only [exec, addr, hc, show o < 4096 * 16 by omega_using [p4], and_self, ite_true, Option.bind_some, State.load, hr, Option.map_some]
        · rw [read16_dwords, q2, p2, look_wN p1, look_wN q1]
          exact ⟨rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
      · split at hx
        · rename_i ho
          obtain ⟨x, ht, rfl⟩ := Option.map_eq_some_iff.mp hx
          obtain ⟨hr, rfl⟩ := tab_some ht
          obtain hr : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 o) 16 := hr
          refine ⟨s.setV t (s.mem.read (s.gpr n + BitVec.ofNat 64 o) 16), ?_, rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
          simp only [exec, addr, hc, show o < 4096 * 16 from ho, and_self, ite_true, Option.bind_some, State.load, hr, Option.map_some]
        · cases hx
    · cases hx
  · rename_i _ t n o
    split at hx
    · rename_i hc
      split at hx
      · rename_i i j hi hj
        cases hx
        obtain ⟨p1, p2, p3, p4, _, _⟩ := ix_some h hi
        obtain ⟨q1, q2, _, _, _, _⟩ := ix_some h hj
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at q2
        have hr := (in16 h hi hj).1
        refine ⟨{ s with mem := s.mem.write (s.gpr n + BitVec.ofNat 64 o) 16 (s.v t) }, ?_, ?_⟩
        · simp only [exec, addr, hc, show o < 4096 * 16 by omega_using [p4], and_self, ite_true, Option.bind_some, State.store, hr]
        · have e : s.v t = ofVDwords (vdword (s.v t) 0) (vdword (s.v t) 1) :=
            vec64_ext (by rw [vdword_ofVDwords_0]) (by rw [vdword_ofVDwords_1])
          rw [show s.mem.write (s.gpr n + BitVec.ofNat 64 o) 16 (s.v t) = _ from
            (congrArg (s.mem.write _ 16) e).trans (write16_dwords ..)]
          exact put2 h p1 q1 p2 q2 _ _
      · cases hx
    · cases hx
  · split at hx
    · rename_i i hi
      cases hx
      exact ⟨_, by simp only [exec, Size.bits, show i * 64 < 128 by omega_using [hi], ite_true]; rfl, wr ..⟩
    · cases hx
  · rename_i op
    obtain ⟨x, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [← eval_st] at hv
    exact ⟨s.setV x.1 x.2, by simp only [exec, hv, Option.map_some], rfl, rfl, rfl, rfl, Unch.refl _ _ _⟩
  · cases hx; exact ⟨_, rfl, wr ..⟩
  · cases hx

/-! ## Programs -/

/-- From a state that looks like `m`, the code ends in one that looks like an `m'` with `Q m'`. -/
def T (b : Area) (c : Prog isa) (m : M) (Q : M → Prop) : Prop :=
  ∀ s, Ar b s → look b s = m → WP isa c s fun t => Q (look b t) ∧ Fr b s t

/-- A list of instructions. -/
def run (b : Area) : List Instr → M → Option M
  | [], m => some m
  | i :: is, m => (ex b i m).bind (run b is)

theorem T.mono {b : Area} {c : Prog isa} {m : M} {Q R : M → Prop} (h : T b c m Q) (k : ∀ m', Q m' → R m') : T b c m R :=
  fun s hs hm => WP.mono (h s hs hm) fun _ ⟨q, f⟩ => ⟨k _ q, f⟩

theorem T.seq {b : Area} {c d : Prog isa} {m : M} {Q : M → Prop} (h : T b c m fun m' => T b d m' Q) : T b (.seq c d) m Q :=
  fun s hs hm => WP.seq (WP.mono (h s hs hm) fun t ⟨q, f⟩ => WP.mono (q t (hs.of f) rfl) fun _ ⟨r, k⟩ => ⟨r, f.trans k⟩)

theorem T.nil {b : Area} {m : M} {Q : M → Prop} (h : Q m) : T b (.block []) m Q :=
  fun s _ hm => WP.block_nil ⟨hm ▸ h, Fr.refl b s⟩

theorem T.cons {b : Area} {i : Instr} {is : List Instr} {m m' : M} {Q : M → Prop} (h : ex b i m = some m')
    (k : T b (.block is) m' Q) : T b (.block (i :: is)) m Q := fun s hs hm => by
  obtain ⟨t, ht, hl, hf⟩ := ex_ok hs (hm ▸ h)
  exact WP.block_cons_iff.mpr ⟨t, ht, WP.mono (k t (hs.of hf) hl) fun _ ⟨r, k⟩ => ⟨r, hf.trans k⟩⟩

theorem T.run {b : Area} : ∀ {is : List Instr} {m m' : M} {Q : M → Prop}, run b is m = some m' → Q m' → T b (.block is) m Q
  | [], _, _, _, h, k => T.nil (Option.some.inj h ▸ k)
  | _ :: _, _, _, _, h, k => by
    obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact T.cons h1 (T.run h2 k)

theorem T.app {b : Area} {is js : List Instr} {m : M} {Q : M → Prop} (h : T b (.block is) m fun m' => T b (.block js) m' Q) :
    T b (.block (is ++ js)) m Q :=
  fun s hs hm => WP.block_append_iff.mpr (WP.mono (h s hs hm) fun t ⟨q, f⟩ => WP.mono (q t (hs.of f) rfl) fun _ ⟨r, k⟩ => ⟨r, f.trans k⟩)

/-- No code changes what is outside the area. -/
theorem T.env {b : Area} {c : Prog isa} {m : M} {Q : M → Prop} (h : T b c m fun m' => m'.e = m.e → Q m') : T b c m Q :=
  fun s hs hm => WP.mono_syms (h s hs hm) fun _ ⟨q, f⟩ e => ⟨q ((env_eq f e).trans (congrArg M.e hm)), f⟩

/-- A call, of code that returns with `x30` as it was entered. -/
theorem T.callE {b : Area} {name : String} {c : Prog isa} {m : M} {Q : M → Prop}
    (h : ∀ n : M, (∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → n.g r = m.g r) → n.v = m.v → n.w = m.w → n.e = m.e → T b c n fun m' => m'.g .x30 = n.g .x30 ∧ Q m') :
    T b (.call name c) m Q := fun s hs hm => by
  obtain ⟨tr, t, et, ⟨q30, q⟩, f⟩ := h (look b s.callEntry) (fun r h1 h2 h3 => by
      rw [← hm]; exact State.callEntry_gpr s (by simp [linkRegs, h1, h2, h3]))
    (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) s.callEntry ⟨hs.wrN, hs.nowrapN⟩ rfl
  have ret : isa.ret s.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, show t.gpr .x30 = s.callEntry.gpr .x30 from q30, ite_true]
  exact ⟨_, t, Exec.call (call_callEntry s) et ret, q, f.rd, f.wr, f.sp, f.memN⟩

theorem T.call {b : Area} {name : String} {c : Prog isa} {m : M} {Q : M → Prop}
    (h : ∀ n : M, (∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → n.g r = m.g r) → n.v = m.v → n.w = m.w → T b c n fun m' => m'.g .x30 = n.g .x30 ∧ Q m') :
    T b (.call name c) m Q := T.callE fun n g v w _ => h n g v w

/-- A loop on a register, run `n + 1` times. -/
theorem T.loop {b : Area} {c : Prog isa} {r : Reg} (I : Nat → M → Prop) {Q : M → Prop}
    (h : ∀ i m, I (i + 1) m → T b c m fun m' => I i m' ∧ (m'.g r = 0 ↔ i = 0)) (hQ : ∀ m, I 0 m → Q m)
    {n : Nat} {m : M} (hi : I (n + 1) m) : T b (.loop c (.nonzero .x r)) m Q := fun s hs hm => by
  refine WP.loop (M := isa) (fun k t => ∃ i, k = i + 1 ∧ I (i + 1) (look b t) ∧ Fr b s t) (fun k t ⟨i, hk, ht, f⟩ => ?_) (n + 1) s
    ⟨n, rfl, hm ▸ hi, Fr.refl b s⟩
  refine WP.mono (h i _ ht t (hs.of f) rfl) fun u ⟨⟨q, hz⟩, fu⟩ => ?_
  have hv : isa.eval (.nonzero .x r) u = some (u.gpr r != 0) :=
    congrArg (fun x : BitVec 64 => some (x != 0)) (BitVec.setWidth_eq _)
  match i with
  | 0 => exact .inl ⟨by rw [hv, show u.gpr r = 0 from hz.mpr rfl]; rfl, hQ _ q, f.trans fu⟩
  | i + 1 =>
    refine .inr ⟨by rw [hv, show (u.gpr r != 0) = true from bne_iff_ne.mpr fun e => absurd (hz.mp e) (Nat.succ_ne_zero i)], i + 1, by omega_using [hk], i, rfl, q, f.trans fu⟩

/-- What code leaves as it was: all but the registers `rs` and the words `W`. -/
structure Kp (rs : List Reg) (W : Nat → Prop) (m m' : M) : Prop where
  g : ∀ r, r ∉ rs → m'.g r = m.g r
  v : m'.v = m.v
  w : ∀ i, ¬ W i → m'.w i = m.w i

abbrev nW : Nat → Prop := fun _ => False

theorem Kp.refl (rs : List Reg) (W : Nat → Prop) (m : M) : Kp rs W m m := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
theorem Kp.trans {rs rs' : List Reg} {W W' : Nat → Prop} {m m' m'' : M} (h : Kp rs W m m') (k : Kp rs' W' m' m'')
    (hr : ∀ r ∈ rs', r ∈ rs) (hW : ∀ i, W' i → W i) : Kp rs W m m'' :=
  ⟨fun r h' => (k.g r fun c => h' (hr r c)).trans (h.g r h'), k.v.trans h.v, fun i hi => (k.w i fun c => hi (hW i c)).trans (h.w i hi)⟩
theorem Kp.mono {rs rs' : List Reg} {W W' : Nat → Prop} {m m' : M} (h : Kp rs W m m') (k : ∀ r ∈ rs, r ∈ rs') (hW : ∀ i, W i → W' i) : Kp rs' W' m m' :=
  ⟨fun r hr => h.g r fun hc => hr (k r hc), h.v, fun i hi => h.w i fun c => hi (hW i c)⟩

/-- The number of the word at `[n, #8 j]`, for `n` at word `u`. -/
theorem ix_atN {b : Area} {m : M} {n : Reg} {u o : Nat} (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (j : Nat) (ho : o = 8 * j) (hj : u + j < b.n) :
    m.ix b n o = some (u + j) := by
  unfold M.ix
  have e : (m.g n - b.base).toNat = 8 * u := by
    rw [h, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega_using [hj, b.hi]
  rw [e, ho, ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [hj]))]
  exact congrArg some (by omega_using [])

theorem ix_atA {b : Area} {m : M} {n : Reg} {u o : Nat} (h : m.g n = b.base + BitVec.ofNat 64 (8 * u)) (j : Nat) (ho : o = 8 * j) (hj : u + j < 512) :
    m.ix b n o = some (u + j) := ix_atN h j ho (Nat.lt_of_lt_of_le hj b.le)

/-- For the 512 words from an address. -/
theorem ix_at {b : Addr} {m : M} {n : Reg} {u o : Nat} (h : m.g n = b + BitVec.ofNat 64 (8 * u)) (j : Nat) (ho : o = 8 * j) (hj : u + j < 512) :
    m.ix b n o = some (u + j) := ix_atN (b := b) h j ho hj

end VG.Proof.Fe58.AArch64
