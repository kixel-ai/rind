module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64.KeccakLanes
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ZSym
public import VerifiedGarbage.Proof.Ed25519.X86_64.Zmm.Select
public import VerifiedGarbage.Proof.Framework.X86_64.StraightY
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-!
# Running code that only moves 64-bit words

`run` follows a block's loads, shuffles and stores, recording which word each
quadword of each vector register, RAX, and each word stored came from. It fails
on any other instruction, and on an address outside the source or destination.
`run_sound` proves that where it succeeds the machine runs the block and moves
those words, so the kernel can check a transpose by evaluating `run`.
-/

open VG VG.X86_64 rind.x86_64.asm
open VG.Proof.Bignum.X86_64.Ifma (qz qz_setVz vi vi_inj vreg_vi)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)

namespace rind.x86_64.keccakWords

theorem add_ofNat (a : Addr) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem contains_offset {base : Addr} {o n len : Nat} (h : o + n ≤ len) :
    Region.Contains ⟨base, len⟩ (base + BitVec.ofNat 64 o) n := by
  simp only [Region.Contains, rind.asm.add_sub_left, BitVec.toNat_ofNat]
  omega

theorem inRegions_left {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_left _ hr, hc⟩

theorem inRegions_right {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions ws a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem eval_ne (s : S) : Rind.X86_64.isa.eval (.vg .ne) s = s.vg.zf.map (!·) := rfl

/-- Where a word came from. -/
inductive W
  /-- Word `n` of the source. -/
  | src (n : Nat)
  /-- Quadword `k` of the vector register numbered `r`, when the block began. -/
  | reg (r k : Nat)
  /-- RAX, when the block began. -/
  | rax
  deriving DecidableEq, Repr

/-- The source and destination: the registers that point at them, and their lengths in words. -/
structure Bufs where
  sb : Reg
  db : Reg
  n : Nat
  m : Nat

structure Sym where
  reg : Nat → Nat → W
  rax : W
  out : Nat → Option W
  /-- Whether the block has left `zmm16`–`zmm31` alone. -/
  low : Bool

def init : Sym := ⟨.reg, .rax, fun _ => none, true⟩

def Sym.set (σ : Sym) (d : VReg) (f : Nat → W) : Sym :=
  { σ with
    reg := fun r => bif Nat.beq r (vi d) then f else σ.reg r
    low := σ.low && match d with | .lo _ => true | .hi _ => false }

def Sym.store (σ : Sym) (o c : Nat) (f : Nat → W) : Sym :=
  { σ with out := fun n => bif Nat.ble o n && Nat.blt n (o + c) then some (f (n - o)) else σ.out n }

/-- The first of the `c` words `m` addresses in the `len`-word buffer at `base`. -/
def slot (base : Reg) (len c : Nat) (m : MemOp) : Option Nat :=
  match m with
  | ⟨b, none, _, .ofNat d⟩ => if b = base ∧ d % 8 = 0 ∧ d / 8 + c ≤ len then some (d / 8) else none
  | _ => none

/-- Quadword `k` of a shuffle that takes 128-bit lane `sel j` of `a` for `j < c`, and of `b` after. -/
def lanes (a b : Nat → W) (c : Nat) (sel : Nat → Nat) (k : Nat) : W :=
  if k / 2 < c then a (2 * sel (k / 2) + k % 2) else b (2 * sel (k / 2) + k % 2)

/-- Quadword `k` of `vpunpcklqdq` (`h = 0`) or `vpunpckhqdq` (`h = 1`). -/
def unpck (h : Nat) (a b : Nat → W) (k : Nat) : W :=
  if k % 2 = 0 then a (2 * (k / 2) + h) else b (2 * (k / 2) + h)

def step (B : Bufs) (σ : Sym) : Rind.X86_64.Instr → Option Sym
  | .vg (.e5Load d m) => (slot B.sb B.n 8 m).map fun o => σ.set d fun k => .src (o + k)
  | .vg (.mov .rax (.mem m)) => (slot B.sb B.n 1 m).map fun o => { σ with rax := .src o }
  | .vg (.store m .rax) => (slot B.db B.m 1 m).map fun o => σ.store o 1 fun _ => σ.rax
  | .vg (.e5Store m r) => (slot B.db B.m 8 m).map fun o => σ.store o 8 (σ.reg (vi r))
  | .zv (.bin .vpunpcklqdq d a b) => some (σ.set d (unpck 0 (σ.reg (vi a)) (σ.reg (vi b))))
  | .zv (.bin .vpunpckhqdq d a b) => some (σ.set d (unpck 1 (σ.reg (vi a)) (σ.reg (vi b))))
  | .vshufi64x2 d a b n =>
    some (σ.set (.lo d) (lanes (σ.reg (vi (.lo a))) (σ.reg (vi (.lo b))) 2 fun j =>
      (n.extractLsb' (2 * j) 2).toNat))
  | _ => none

def run (B : Bufs) (σ : Sym) : List Rind.X86_64.Instr → Option Sym
  | [] => some σ
  | i :: is => (step B σ i).bind fun σ' => run B σ' is

/-! ## Soundness -/

def W.eval (B : Bufs) (s₀ : VG.X86_64.State) : W → BitVec 64
  | .src n => s₀.mem.readW (s₀.gpr B.sb + BitVec.ofNat 64 (8 * n)) 64
  | .reg r k => qz s₀ (vreg r) k
  | .rax => s₀.gpr .rax

def Bufs.src (B : Bufs) (s : S) : Region := ⟨s.vg.gpr B.sb, 8 * B.n⟩
def Bufs.dst (B : Bufs) (s : S) : Region := ⟨s.vg.gpr B.db, 8 * B.m⟩

/-- The source is readable, the destination writable, and the two apart. -/
structure Ctx (B : Bufs) (s : S) : Prop where
  srcIn : 0 < B.n → InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr B.sb) (8 * B.n)
  dstIn : 0 < B.m → InRegions s.vg.wr (s.vg.gpr B.db) (8 * B.m)
  apart : (B.src s).Disjoint (B.dst s)
  small : B.n < 2 ^ 32 ∧ B.m < 2 ^ 32
  notRax : B.sb ≠ .rax ∧ B.db ≠ .rax

/-- `s₀` with what a block may change taken from `s`: vector registers, memory and RAX. -/
def keep (s₀ s : S) : S :=
  { s₀ with vg := { s₀.vg with
      xmm := s.vg.xmm, ymmHi := s.vg.ymmHi, zmmHi := s.vg.zmmHi, ymmH := s.vg.ymmH, zmmHiH := s.vg.zmmHiH
      mem := s.vg.mem
      gpr := fun r => if r = .rax then s.vg.gpr .rax else s₀.vg.gpr r } }

/-- What `σ` says of `s`, `s₀` being where the block began. -/
structure Rel (B : Bufs) (s₀ : S) (σ : Sym) (s : S) : Prop where
  reg : ∀ r k, k < 8 → qz s.vg r k = (σ.reg (vi r) k).eval B s₀.vg
  rax : s.vg.gpr .rax = σ.rax.eval B s₀.vg
  out : ∀ n t, σ.out n = some t →
    n < B.m ∧ s.vg.mem.readW (s₀.vg.gpr B.db + BitVec.ofNat 64 (8 * n)) 64 = t.eval B s₀.vg
  mem : ∀ x, ¬ (B.dst s₀).Contains x 1 → s.vg.mem x = s₀.vg.mem x
  low : σ.low = true → s.vg.ymmH = s₀.vg.ymmH ∧ s.vg.zmmHiH = s₀.vg.zmmHiH
  eq : keep s₀ s = s

theorem Rel.init (B : Bufs) (s : S) : Rel B s init s where
  reg r k _ := by simp only [keccakWords.init, W.eval, vreg_vi]
  rax := rfl
  out _ _ h := by cases h
  mem _ _ := rfl
  low _ := ⟨rfl, rfl⟩
  eq := by
    simp only [keep]
    congr 2
    funext r; split <;> simp_all

theorem Rel.gpr {B : Bufs} {s₀ s : S} {σ : Sym} (h : Rel B s₀ σ s) {r : Reg} (hr : r ≠ .rax) :
    s.vg.gpr r = s₀.vg.gpr r := by rw [← h.eq]; simp [keep, hr]
theorem Rel.rd {B : Bufs} {s₀ s : S} {σ : Sym} (h : Rel B s₀ σ s) : s.vg.rd = s₀.vg.rd := by rw [← h.eq]; rfl
theorem Rel.wr {B : Bufs} {s₀ s : S} {σ : Sym} (h : Rel B s₀ σ s) : s.vg.wr = s₀.vg.wr := by rw [← h.eq]; rfl

theorem keep_setVz {s₀ s : S} (h : keep s₀ s = s) (d : VReg) (a b c e : BitVec 128) :
    keep s₀ { s with vg := s.vg.setVz d a b c e } = { s with vg := s.vg.setVz d a b c e } := by
  rw [← h]; cases d <;> rfl

variable {B : Bufs} {s₀ s : S} {σ : Sym}

theorem Rel.set (h : Rel B s₀ σ s) (d : VReg) (f : Nat → W) {g : VG.X86_64.State}
    (hq : ∀ r k, k < 8 → qz g r k = if r = d then (f k).eval B s₀.vg else qz s.vg r k)
    (hk : keep s₀ { s with vg := g } = { s with vg := g }) (hr : g.gpr = s.vg.gpr) (hm : g.mem = s.vg.mem)
    (hl : ∀ r, d = .lo r → g.ymmH = s.vg.ymmH ∧ g.zmmHiH = s.vg.zmmHiH) :
    Rel B s₀ (σ.set d f) { s with vg := g } where
  reg r k h8 := by
    rw [show ({ s with vg := g } : S).vg = g from rfl, hq r k h8]
    simp only [Sym.set, Bool.cond_eq_ite, Nat.beq_eq, vi_inj]
    split
    · rfl
    · exact h.reg r k h8
  rax := by
    rw [show ({ s with vg := g } : S).vg = g from rfl, hr]; exact h.rax
  out n t ht := by
    rw [show ({ s with vg := g } : S).vg = g from rfl, hm]; exact h.out n t ht
  mem x hx := by
    rw [show ({ s with vg := g } : S).vg = g from rfl, hm]; exact h.mem x hx
  low hw := by
    simp only [Sym.set, Bool.and_eq_true] at hw
    cases d with
    | lo r => exact ⟨(hl r rfl).1.trans (h.low hw.1).1, (hl r rfl).2.trans (h.low hw.1).2⟩
    | hi r => exact absurd hw.2 (by simp)
  eq := hk

/-- A 512-bit write of the lanes `L`. -/
theorem Rel.setZ (h : Rel B s₀ σ s) (d : VReg) (f : Nat → W) (L : Nat → BitVec 128)
    (hv : ∀ k, k < 8 → qword (L (k / 2)) (k % 2) = (f k).eval B s₀.vg) :
    Rel B s₀ (σ.set d f) { s with vg := s.vg.setVz d (L 0) (L 1) (L 2) (L 3) } := by
  refine h.set d f (fun r k hk => ?_) (keep_setVz h.eq ..) (by cases d <;> rfl) (by cases d <;> rfl)
    (by rintro r rfl; exact ⟨rfl, rfl⟩)
  rw [qz_setVz s.vg d r L hk]
  split
  · exact hv k hk
  · rfl

/-- Quadword `2j + q` is quadword `q` of lane `j`. -/
theorem qz_at (g : VG.X86_64.State) (r : VReg) (j : Nat) {q : Nat} (hq : q < 2) :
    qz g r (2 * j + q) = qword (g.vz r j) q := by
  rw [qz, show (2 * j + q) / 2 = j by omega, show (2 * j + q) % 2 = q by omega]

theorem slot_spec {b : Reg} {len c : Nat} {m : MemOp} {o : Nat} (h : slot b len c m = some o)
    (g : VG.X86_64.State) : o + c ≤ len ∧ g.ea m = g.gpr b + BitVec.ofNat 64 (8 * o) := by
  unfold slot at h
  split at h
  · rename_i b' sc d
    split at h
    · rename_i hm
      obtain ⟨rfl, h8, hl⟩ := hm
      cases h
      refine ⟨hl, ?_⟩
      simp only [State.ea, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
      congr 2
      omega
    · cases h
  · cases h

/-- What a load of `c` source words reads, and that it is allowed. -/
theorem Rel.load (ctx : Ctx B s₀) (h : Rel B s₀ σ s) {m : MemOp} {c o : Nat} (hc : 0 < c)
    (e : slot B.sb B.n c m = some o) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea m) (8 * c) ∧
      ∀ k < c, s.vg.mem.readW (s.vg.ea m + BitVec.ofNat 64 (8 * k)) 64 = (W.src (o + k)).eval B s₀.vg := by
  obtain ⟨hl, ha⟩ := slot_spec e s.vg
  rw [ha, h.gpr ctx.notRax.1, h.rd, h.wr]
  refine ⟨inRegions_sub (ctx.srcIn (by omega)) (by omega), fun k hk => ?_⟩
  rw [add_ofNat, show 8 * o + 8 * k = 8 * (o + k) by omega]
  simp only [W.eval, Mem.readW, Nat.reduceDiv]
  congr 1
  exact rind.asm.read_in (r := B.src s₀) (contains_offset (by omega)) fun x hx => h.mem x (ctx.apart x hx)

/-- A store of `c` destination words. -/
theorem Rel.stored (ctx : Ctx B s₀) (h : Rel B s₀ σ s) {m : MemOp} {c o w : Nat} (hc : 0 < c)
    (e : slot B.db B.m c m = some o) (v : BitVec w) (hw : w = 64 * c) (f : Nat → W)
    (hv : ∀ k < c, v.extractLsb' (64 * k) 64 = (f k).eval B s₀.vg) :
    InRegions s.vg.wr (s.vg.ea m) (8 * c) ∧
      Rel B s₀ (σ.store o c f) { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.ea m) v } } := by
  obtain ⟨hl, ha⟩ := slot_spec e s.vg
  have hs := ctx.small.2
  rw [ha, h.gpr ctx.notRax.2, h.wr]
  refine ⟨inRegions_sub (ctx.dstIn (by omega)) (by omega), h.reg, h.rax, ?_, ?_, h.low, ?_⟩
  · intro n t ht
    simp only [Sym.store, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
    split at ht
    · rename_i hn
      cases ht
      refine ⟨by omega, ?_⟩
      rw [← hv (n - o) (by omega)]
      have := readW_writeW_inside s.vg.mem (s₀.vg.gpr B.db + BitVec.ofNat 64 (8 * o)) v (k := 8 * (n - o)) (n := 8)
        (by omega) (by omega)
      rw [add_ofNat, show 8 * o + 8 * (n - o) = 8 * n by omega, show 8 * (8 * (n - o)) = 64 * (n - o) by omega] at this
      exact this
    · rename_i hn
      obtain ⟨hm, hv'⟩ := h.out n t ht
      refine ⟨hm, ?_⟩
      rw [← hv']
      exact readW_writeW_off s.vg.mem (s₀.vg.gpr B.db) v (d := 8 * n) (e := 8 * o) (n := 8) (by omega) (by omega) (by omega)
  · intro x hx
    have hx' := rind.asm.outside hx
    subst hw
    refine (writeW_byte_off s.vg.mem _ v x ?_).trans (h.mem x hx)
    have : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by simp; omega
    bv_omega
  · have := h.eq
    rw [← this]; rfl

/-! ### Each instruction -/

theorem qword_readW512 (mem : Mem) (a : Addr) {k : Nat} (hk : k < 8) :
    qword ((mem.readW a 512).extractLsb' (128 * (k / 2)) 128) (k % 2) = mem.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  rw [VG.Proof.Ed25519.X86_64.Zmm.qword_load512 mem a (by omega) (by omega)]
  congr 3; omega

theorem word_vz (g : VG.X86_64.State) (r : VReg) {k : Nat} (hk : k < 8) :
    (g.vz r 3 ++ g.vz r 2 ++ g.vz r 1 ++ g.vz r 0).extractLsb' (64 * k) 64 = qz g r k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [qz, qword]; apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
       Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul]
     repeat' split
     all_goals first | omega | exact congrArg _ (by omega))

theorem unpckl_ok (h : Rel B s₀ σ s) (a b : VReg) {k : Nat} (hk : k < 8) :
    qword (XBinOp.eval .punpcklqdq (s.vg.vz a (k / 2)) (s.vg.vz b (k / 2))) (k % 2) =
      (unpck 0 (σ.reg (vi a)) (σ.reg (vi b)) k).eval B s₀.vg := by
  simp only [XBinOp.eval]
  rw [StraightY.qword_app _ _ (by omega)]
  unfold unpck
  split
  · rw [← h.reg a _ (by omega), qz_at _ _ _ (by omega)]
  · rw [← h.reg b _ (by omega), qz_at _ _ _ (by omega)]

theorem unpckh_ok (h : Rel B s₀ σ s) (a b : VReg) {k : Nat} (hk : k < 8) :
    qword (XBinOp.eval .punpckhqdq (s.vg.vz a (k / 2)) (s.vg.vz b (k / 2))) (k % 2) =
      (unpck 1 (σ.reg (vi a)) (σ.reg (vi b)) k).eval B s₀.vg := by
  simp only [XBinOp.eval]
  rw [StraightY.qword_app _ _ (by omega)]
  unfold unpck
  split
  · rw [← h.reg a _ (by omega), qz_at _ _ _ (by omega)]
  · rw [← h.reg b _ (by omega), qz_at _ _ _ (by omega)]

theorem lanes_ok (h : Rel B s₀ σ s) (a b : VReg) (c : Nat) (sel : Nat → Nat) (hs : ∀ j, sel j < 4) (k : Nat) :
    qword (if k / 2 < c then s.vg.vz a (sel (k / 2)) else s.vg.vz b (sel (k / 2))) (k % 2) =
      (lanes (σ.reg (vi a)) (σ.reg (vi b)) c sel k).eval B s₀.vg := by
  have := hs (k / 2)
  unfold lanes
  split
  · rw [← h.reg a _ (by omega), qz_at _ _ _ (by omega)]
  · rw [← h.reg b _ (by omega), qz_at _ _ _ (by omega)]

theorem step_sound (ctx : Ctx B s₀) (h : Rel B s₀ σ s) {i : Rind.X86_64.Instr} {σ' : Sym}
    (e : step B σ i = some σ') : ∃ s', Rind.X86_64.exec i s = some s' ∧ Rel B s₀ σ' s' := by
  unfold step at e
  split at e
  · rename_i d m
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hin, hr⟩ := h.load ctx (by decide) ho
    refine ⟨_, by
      change (((s.vg.load512 (s.vg.ea m)).map _).map _) = _
      simp only [State.load512, hin, ↓reduceIte, Option.map_some]
      rfl, ?_⟩
    exact h.setZ d _ (fun j => (s.vg.mem.readW (s.vg.ea m) 512).extractLsb' (128 * j) 128) fun k hk => by
      rw [qword_readW512 _ _ hk]; exact hr k hk
  · rename_i m
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hin, hr⟩ := h.load ctx (by decide) ho
    refine ⟨{ s with vg := s.vg.setReg .rax (s.vg.mem.readW (s.vg.ea m) 64) }, by
      change (((s.vg.load64 (s.vg.ea m)).map _).map _) = _
      simp only [State.load64, hin, ↓reduceIte, Option.map_some], ?_⟩
    refine ⟨h.reg, ?_, h.out, h.mem, h.low, ?_⟩
    · have := hr 0 (by decide)
      simpa [State.setReg] using this
    · rw [← h.eq]
      simp only [keep, State.setReg]
      congr 2
      funext r; split <;> simp_all
  · rename_i m
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hin, hr⟩ := h.stored ctx (by decide) ho (s.vg.gpr .rax) rfl (fun _ => σ.rax) fun k hk => by
      rw [show k = 0 by omega, ← h.rax]
      exact BitVec.extractLsb'_eq_self
    exact ⟨_, by
      change ((s.vg.store64 (s.vg.ea m) _).map _) = _
      simp only [State.store64, hin, ↓reduceIte, Option.map_some], hr⟩
  · rename_i m r
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hin, hr⟩ := h.stored ctx (by decide) ho (s.vg.vz r 3 ++ s.vg.vz r 2 ++ s.vg.vz r 1 ++ s.vg.vz r 0) rfl
      (σ.reg (vi r)) fun k hk => by rw [word_vz _ _ hk]; exact h.reg r k hk
    exact ⟨_, by
      change ((s.vg.store512 (s.vg.ea m) _).map _) = _
      simp only [State.store512, hin, ↓reduceIte, Option.map_some], hr⟩
  · rename_i d a b
    cases e
    exact ⟨_, rfl, h.setZ d _ (fun j => XBinOp.eval .punpcklqdq (s.vg.vz a j) (s.vg.vz b j)) fun k hk =>
      unpckl_ok h a b hk⟩
  · rename_i d a b
    cases e
    exact ⟨_, rfl, h.setZ d _ (fun j => XBinOp.eval .punpckhqdq (s.vg.vz a j) (s.vg.vz b j)) fun k hk =>
      unpckh_ok h a b hk⟩
  · rename_i d a b n
    cases e
    exact ⟨_, rfl, h.setZ (.lo d) _ (shuf4Lanes (s.vg.zlane a) (s.vg.zlane b) n) fun k _ =>
      lanes_ok h (.lo a) (.lo b) 2 _ (fun j => (n.extractLsb' (2 * j) 2).isLt) k⟩
  · cases e

theorem run_sound (ctx : Ctx B s₀) :
    ∀ (is : List Rind.X86_64.Instr) (σ σ' : Sym) (s : S), Rel B s₀ σ s → run B σ is = some σ' →
      ∃ s' tr, execBlock I is s = some (s', tr) ∧ Rel B s₀ σ' s'
  | [], σ, σ', s, h, e => by cases e; exact ⟨s, [], rfl, h⟩
  | i :: is, σ, σ', s, h, e => by
    simp only [run, Option.bind_eq_some_iff] at e
    obtain ⟨b, hb, e⟩ := e
    obtain ⟨s₁, hs₁, h₁⟩ := step_sound ctx h hb
    obtain ⟨s', tr, hs', h'⟩ := run_sound ctx is b σ' s₁ h₁ e
    refine ⟨s', (Rind.X86_64.addrs i s).map Leak.addr ++ tr, ?_, h'⟩
    simp only [execBlock, hs₁, hs', Option.map_some]

end rind.x86_64.keccakWords
