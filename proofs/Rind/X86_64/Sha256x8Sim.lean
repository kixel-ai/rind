module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64.Sha256x8
public import Rind.X86_64.InlineBlock
public import Mathlib.Tactic.IntervalCases
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.X86_64.Sse
@[expose] public section

/-!
# Running `sha256x8::compress`'s vector code on terms

Each YMM register of `sha256x8::compress` holds eight 32-bit elements. `arun`
runs a straight run of its vector instructions on what is known of each
element of each register and of each 32-byte slot the run stored, as terms
`T` over variables `V`: a working variable as a round starts, or an element of
a slot as the run starts. It fails on any instruction or operand the block
does not use, on a read of a slot the run has stored, and on a read or store
outside the slots a `Plan` names. `arun_sound` proves that where it
succeeds, the machine runs the instructions, and each register, stored slot,
and other byte of memory holds what the terms say. So the kernel can check
a stretch of the block by evaluating `arun`.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.block

namespace rind.x86_64.sha256x8

/-! ## Terms -/

/-- A value a run starts from: working variable `p` (`a` = 0 to `h` = 7)
of lane `l` as a round starts, or element `l` of the slot `j` 32-byte
slots past register `b` as the run starts. -/
inductive V where
  | reg (p l : Nat)
  | mem (b : Reg) (j l : Nat)
  deriving DecidableEq

/-- The 32-bit value whose big-endian bytes are `x`'s little-endian ones. -/
def bswap (x : BitVec 32) : BitVec 32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

/-- A 32-bit value computed from `V`s. -/
inductive T where
  | var (v : V)
  | add (a b : T)
  | xor (a b : T)
  | and (a b : T)
  | andn (a b : T)
  | or (a b : T)
  | shl (a : T) (n : Nat)
  | shr (a : T) (n : Nat)
  | rotr (a : T) (n : Nat)
  | bswap (a : T)
  deriving DecidableEq

def T.eval (E : V → BitVec 32) : T → BitVec 32
  | .var v => E v
  | .add a b => a.eval E + b.eval E
  | .xor a b => a.eval E ^^^ b.eval E
  | .and a b => a.eval E &&& b.eval E
  | .andn a b => ~~~a.eval E &&& b.eval E
  | .or a b => a.eval E ||| b.eval E
  | .shl a n => a.eval E <<< n
  | .shr a n => a.eval E >>> n
  | .rotr a n => (a.eval E).rotateRight n
  | .bswap a => sha256x8.bswap (a.eval E)

/-- `vpxor`, which completes a rotation when its operands are a value
shifted right and left by complementary counts. -/
def T.xor' (a b : T) : T :=
  match a, b with
  | .shr x n, .shl y m => if x = y ∧ n + m = 32 ∧ 0 < n ∧ n < 32 then .rotr x n else .xor a b
  | _, _ => .xor a b

theorem rotr_shifts (x : BitVec 32) {n : Nat} (h0 : 0 < n) (h : n < 32) :
    x >>> n ^^^ x <<< (32 - n) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateRight]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, Bool.true_and, Nat.mod_eq_of_lt h]
  by_cases hl : i < 32 - n
  · rw [decide_eq_true hl, Nat.add_comm]
    simp only [Bool.not_true, Bool.false_and, Bool.xor_false, hl, ↓reduceIte]
  · rw [BitVec.getLsbD_of_ge x (n + i) (by omega), decide_eq_false hl, Bool.not_false, Bool.true_and,
      Bool.false_xor]
    simp only [hl, ↓reduceIte]

theorem T.eval_xor' (E : V → BitVec 32) (a b : T) : (T.xor' a b).eval E = (T.xor a b).eval E := by
  unfold T.xor'
  split
  · rename_i x n y m
    split
    · rename_i h
      obtain ⟨rfl, hm, h0, hn⟩ := h
      simp only [T.eval]
      rw [show m = 32 - n by omega, rotr_shifts _ h0 hn]
    · rfl
  · rfl

/-! ## Eight elements -/

/-- A YMM register's or slot's eight elements, element 0 lowest. -/
structure Y where
  e0 : T
  e1 : T
  e2 : T
  e3 : T
  e4 : T
  e5 : T
  e6 : T
  e7 : T
  deriving DecidableEq

def Y.of (f : Nat → T) : Y := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def Y.zip (f : T → T → T) (x y : Y) : Y :=
  ⟨f x.e0 y.e0, f x.e1 y.e1, f x.e2 y.e2, f x.e3 y.e3, f x.e4 y.e4, f x.e5 y.e5, f x.e6 y.e6,
    f x.e7 y.e7⟩

def Y.map (f : T → T) (x : Y) : Y := ⟨f x.e0, f x.e1, f x.e2, f x.e3, f x.e4, f x.e5, f x.e6, f x.e7⟩

/-- Elements 0 to 3, the low 128 bits. -/
def Y.lo (E : V → BitVec 32) (y : Y) : BitVec 128 :=
  ofDwords (y.e0.eval E) (y.e1.eval E) (y.e2.eval E) (y.e3.eval E)

/-- Elements 4 to 7, the high 128 bits. -/
def Y.hi (E : V → BitVec 32) (y : Y) : BitVec 128 :=
  ofDwords (y.e4.eval E) (y.e5.eval E) (y.e6.eval E) (y.e7.eval E)

/-- The 256 bits that hold `y`'s elements. -/
def pack (E : V → BitVec 32) (y : Y) : BitVec 256 := y.hi E ++ y.lo E

/-- A YMM register holds `y`'s elements. -/
def Holds (g : VG.X86_64.State) (r : XReg) (E : V → BitVec 32) (y : Y) : Prop :=
  g.xmm r = y.lo E ∧ g.ymmHi r = y.hi E

theorem Holds.ymm {g : VG.X86_64.State} {r : XReg} {E : V → BitVec 32} {y : Y} (h : Holds g r E y) :
    g.ymm r = pack E y := by
  rw [State.ymm, h.1, h.2]; rfl

/-! ## Each operation on four elements -/

theorem paddd_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .paddd (ofDwords a b c d) (ofDwords e f g h) = ofDwords (a + e) (b + f) (c + g) (d + h) := by
  simp only [XBinOp.eval, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem dword_and (a b : BitVec 128) (i : Nat) : dword (a &&& b) i = dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [dword, hj]

theorem dword_andn (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (~~~a &&& b) i = ~~~dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [dword, hj, show 32 * i + j < 128 by omega]

theorem pxor_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .pxor (ofDwords a b c d) (ofDwords e f g h) = ofDwords (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  rw [← ofDwords_dword (XBinOp.eval .pxor _ _)]
  simp only [dword_pxor, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem por_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .por (ofDwords a b c d) (ofDwords e f g h) = ofDwords (a ||| e) (b ||| f) (c ||| g) (d ||| h) := by
  rw [← ofDwords_dword (XBinOp.eval .por _ _)]
  simp only [dword_por, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem pand_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .pand (ofDwords a b c d) (ofDwords e f g h) = ofDwords (a &&& e) (b &&& f) (c &&& g) (d &&& h) := by
  rw [← ofDwords_dword (XBinOp.eval .pand _ _)]
  simp only [XBinOp.eval, dword_and, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem pandn_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .pandn (ofDwords a b c d) (ofDwords e f g h) =
      ofDwords (~~~a &&& e) (~~~b &&& f) (~~~c &&& g) (~~~d &&& h) := by
  rw [← ofDwords_dword (XBinOp.eval .pandn _ _)]
  simp only [XBinOp.eval, dword_andn _ _ (show 0 < 4 by decide), dword_andn _ _ (show 1 < 4 by decide),
    dword_andn _ _ (show 2 < 4 by decide), dword_andn _ _ (show 3 < 4 by decide), dword_ofDwords_0,
    dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem punpckldq_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckldq (ofDwords a b c d) (ofDwords e f g h) = ofDwords a e b f := by
  simp only [XBinOp.eval, dword_ofDwords_0, dword_ofDwords_1]

theorem punpckhdq_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckhdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords c g d h := by
  simp only [XBinOp.eval, dword_ofDwords_2, dword_ofDwords_3]

theorem punpcklqdq_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpcklqdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords a b e f := by
  rw [punpcklqdq_eq]; simp only [dword_ofDwords_0, dword_ofDwords_1]

theorem punpckhqdq_q (a b c d e f g h : BitVec 32) :
    XBinOp.eval .punpckhqdq (ofDwords a b c d) (ofDwords e f g h) = ofDwords c d g h := by
  rw [punpckhqdq_eq]; simp only [dword_ofDwords_2, dword_ofDwords_3]

theorem pslld_q (a b c d : BitVec 32) (n : BitVec 8) (h : n.toNat < 32) :
    XShiftOp.eval .pslld (ofDwords a b c d) n =
      ofDwords (a <<< n.toNat) (b <<< n.toNat) (c <<< n.toNat) (d <<< n.toNat) := by
  simp only [XShiftOp.eval, show ¬ 31 < n.toNat by omega, ↓reduceIte, dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3]

theorem psrld_q (a b c d : BitVec 32) (n : BitVec 8) (h : n.toNat < 32) :
    XShiftOp.eval .psrld (ofDwords a b c d) n =
      ofDwords (a >>> n.toNat) (b >>> n.toNat) (c >>> n.toNat) (d >>> n.toNat) := by
  simp only [XShiftOp.eval, show ¬ 31 < n.toNat by omega, ↓reduceIte, dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3]

/-- The `vpshufb` mask that reverses the bytes of each element, as `TABLE`
starts with it in both halves. -/
def maskWord (l : Nat) : BitVec 32 :=
  if l % 4 = 0 then 0x00010203 else if l % 4 = 1 then 0x04050607 else if l % 4 = 2 then 0x08090a0b
  else 0x0c0d0e0f

abbrev bswapMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203#128

theorem bswapMask_eq : ofDwords (maskWord 0) (maskWord 1) (maskWord 2) (maskWord 3) = bswapMask := by
  decide

theorem pshufb_bswap_bytes (a : BitVec 128) :
    XBinOp.eval .pshufb a bswapMask = ofBytes fun j => byte a (4 * (j / 4) + (3 - j % 4)) := by
  simp only [XBinOp.eval, ofBytes]
  rfl

theorem getLsbD_bswap (x : BitVec 32) {m : Nat} (hm : m < 32) :
    (bswap x).getLsbD m = x.getLsbD (8 * (3 - m / 8) + m % 8) := by
  unfold bswap
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases m <;> simp

theorem dword_pshufb_bswap (a : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pshufb a bswapMask) i = bswap (dword a i) := by
  rw [pshufb_bswap_bytes]
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  rw [getLsbD_dword_ofBytes _ hi hm, getLsbD_bswap _ hm, getLsbD_dword]
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt m (by decide : 8 > 0)), Bool.true_and,
    decide_eq_true (show 8 * (3 - m / 8) + m % 8 < 32 by omega)]
  congr 1
  omega

theorem pshufb_q (a b c d : BitVec 32) :
    XBinOp.eval .pshufb (ofDwords a b c d) bswapMask = ofDwords (bswap a) (bswap b) (bswap c) (bswap d) := by
  rw [← ofDwords_dword (XBinOp.eval .pshufb _ _), dword_pshufb_bswap _ (by decide),
    dword_pshufb_bswap _ (by decide), dword_pshufb_bswap _ (by decide), dword_pshufb_bswap _ (by decide),
    dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem perm20_0 (a b : Nat → BitVec 128) : perm2Lanes a b 0x20 0 = a 0 := rfl
theorem perm20_1 (a b : Nat → BitVec 128) : perm2Lanes a b 0x20 1 = b 0 := rfl
theorem perm31_0 (a b : Nat → BitVec 128) : perm2Lanes a b 0x31 0 = a 1 := rfl
theorem perm31_1 (a b : Nat → BitVec 128) : perm2Lanes a b 0x31 1 = b 1 := rfl

/-! ## The interpreter -/

/-- The operations on two registers the block uses, element by element. -/
def vbinY : VBinOp → Y → Y → Option Y
  | .vpaddd, x, y => some (Y.zip .add x y)
  | .vpxor, x, y => some (Y.zip T.xor' x y)
  | .vpand, x, y => some (Y.zip .and x y)
  | .vpandn, x, y => some (Y.zip .andn x y)
  | .vpor, x, y => some (Y.zip .or x y)
  | .vpunpckldq, x, y => some ⟨x.e0, y.e0, x.e1, y.e1, x.e4, y.e4, x.e5, y.e5⟩
  | .vpunpckhdq, x, y => some ⟨x.e2, y.e2, x.e3, y.e3, x.e6, y.e6, x.e7, y.e7⟩
  | .vpunpcklqdq, x, y => some ⟨x.e0, x.e1, y.e0, y.e1, x.e4, x.e5, y.e4, y.e5⟩
  | .vpunpckhqdq, x, y => some ⟨x.e2, x.e3, y.e2, y.e3, x.e6, x.e7, y.e6, y.e7⟩
  | _, _, _ => none

/-- `vperm2i128` with the two selectors the transposes use. -/
def permY (n : BitVec 8) (x y : Y) : Option Y :=
  if n = 0x20 then some ⟨x.e0, x.e1, x.e2, x.e3, y.e0, y.e1, y.e2, y.e3⟩
  else if n = 0x31 then some ⟨x.e4, x.e5, x.e6, x.e7, y.e4, y.e5, y.e6, y.e7⟩
  else none

/-- What a run knows: each vector register's elements, and those of each
slot of the base it stores to that it has stored. -/
structure Abs where
  regs : XReg → Option Y
  out : Nat → Option Y

def Abs.set (a : Abs) (r : XReg) (y : Y) : Abs :=
  ⟨fun q => if q = r then some y else a.regs q, a.out⟩

def Abs.store (a : Abs) (k : Nat) (y : Y) : Abs :=
  ⟨a.regs, fun j => if j = k then some y else a.out j⟩

/-- The slots a run may read, and the base register and slots it may
store to. -/
structure Plan where
  ok : Reg → Nat → Bool
  wb : Reg
  wok : Nat → Bool

/-- The slot `m` addresses: a base register and a multiple of 32 below 4096. -/
def slot (m : MemOp) : Option (Reg × Nat) :=
  match m with
  | ⟨b, none, _, .ofNat d⟩ => if d < 4096 ∧ d % 32 = 0 then some (b, d / 32) else none
  | _ => none

/-- A slot's elements as the run starts. -/
def fresh (b : Reg) (j : Nat) : Y := Y.of fun l => .var (.mem b j l)

/-- A slot the plan lets the run read, which it has not stored. -/
def memY (p : Plan) (a : Abs) (m : MemOp) : Option Y :=
  match slot m with
  | some (b, j) => if p.ok b j ∧ (b = p.wb → a.out j = none) then some (fresh b j) else none
  | none => none

/-- An operation with a memory operand: an addition of a slot, or the
byte reversal by the mask at RDX. -/
def loadY (p : Plan) (a : Abs) (op : VBinOp) (x : Y) (m : MemOp) : Option Y :=
  match op with
  | .vpaddd => (memY p a m).map (Y.zip .add x)
  | .vpshufb => if slot m = some (.rdx, 0) ∧ p.ok .rdx 0 ∧ p.wb ≠ .rdx then some (x.map .bswap) else none
  | _ => none

def astep (p : Plan) (a : Abs) : Rind.X86_64.Instr → Option Abs
  | .vg (.vop (.vbin op .l256 d x y)) =>
    (a.regs x).bind fun tx => (a.regs y).bind fun ty => (vbinY op tx ty).map (a.set d)
  | .vg (.vop (.vshift .pslld .l256 d x n)) =>
    (a.regs x).bind fun tx => if n.toNat < 32 then some (a.set d (tx.map (.shl · n.toNat))) else none
  | .vg (.vop (.vshift .psrld .l256 d x n)) =>
    (a.regs x).bind fun tx => if n.toNat < 32 then some (a.set d (tx.map (.shr · n.toNat))) else none
  | .vg (.vop (.vperm2i128 d x y n)) =>
    (a.regs x).bind fun tx => (a.regs y).bind fun ty => (permY n tx ty).map (a.set d)
  | .vg (.vbinLoad op .l256 d x m) => (a.regs x).bind fun tx => (loadY p a op tx m).map (a.set d)
  | .vg (.vmovdquLoad .l256 d m) => (memY p a m).map (a.set d)
  | .vg (.vmovdquStore .l256 m r) =>
    (a.regs r).bind fun t => match slot m with
      | some (b, k) => if b = p.wb ∧ p.wok k then some (a.store k t) else none
      | none => none
  | _ => none

def arun (p : Plan) (a : Abs) : List Rind.X86_64.Instr → Option Abs
  | [] => some a
  | i :: is => (astep p a i).bind fun a' => arun p a' is

/-! ## Soundness -/

/-- Slot `j` past register `b` in `s`. -/
def at_ (s : S) (b : Reg) (j : Nat) : Addr := s.vg.gpr b + BitVec.ofNat 64 (32 * j)

def slotR (s : S) (b : Reg) (j : Nat) : Region := ⟨at_ s b j, 32⟩

/-- What a run reads, fixed when it starts: each slot the plan lets it
read holds its variables, readable, and apart from each slot it may
store, which is writable; and the mask, if it may read it. -/
structure Ctx (p : Plan) (E : V → BitVec 32) (s : S) : Prop where
  rd : ∀ b j, p.ok b j = true → InRegions (s.vg.rd ++ s.vg.wr) (at_ s b j) 32
  val : ∀ b j, p.ok b j = true → s.vg.mem.readW (at_ s b j) 256 = pack E (fresh b j)
  apart : ∀ b j k, p.ok b j = true → b ≠ p.wb → p.wok k = true → (slotR s b j).Disjoint (slotR s p.wb k)
  wr : ∀ k, p.wok k = true → InRegions s.vg.wr (at_ s p.wb k) 32
  mask : p.ok .rdx 0 = true → ∀ l < 8, E (.mem .rdx 0 l) = maskWord l

/-- The machine state `s` matches `a`, `s₀` being where the run started. -/
structure Rel (p : Plan) (E : V → BitVec 32) (s₀ : S) (a : Abs) (s : S) : Prop where
  same : Same s₀ s
  mem : ∀ x, (∀ k, (a.out k).isSome → ¬ (slotR s₀ p.wb k).Contains x 1) → s.vg.mem x = s₀.vg.mem x
  regs : ∀ r y, a.regs r = some y → Holds s.vg r E y
  out : ∀ k y, a.out k = some y → p.wok k = true ∧ k < 128 ∧ s.vg.mem.readW (at_ s₀ p.wb k) 256 = pack E y

theorem slot_spec {m : MemOp} {b : Reg} {j : Nat} (h : slot m = some (b, j)) (g : VG.X86_64.State) :
    j < 128 ∧ g.ea m = g.gpr b + BitVec.ofNat 64 (32 * j) := by
  unfold slot at h
  split at h
  · rename_i b' sc d
    split at h
    · rename_i hm
      obtain ⟨h1, h2⟩ := hm
      cases h
      refine ⟨by omega, ?_⟩
      simp only [State.ea, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
      congr 2
      omega
    · cases h
  · cases h

theorem slot_disjoint (base : Addr) {j k : Nat} (hj : j < 128) (hk : k < 128) (h : j ≠ k) :
    Region.Disjoint ⟨base + BitVec.ofNat 64 (32 * j), 32⟩ ⟨base + BitVec.ofNat 64 (32 * k), 32⟩ := by
  intro x h1 h2
  simp only [Region.Contains] at h1 h2
  have e1 : (BitVec.ofNat 64 (32 * j)).toNat = 32 * j := by simp; omega
  have e2 : (BitVec.ofNat 64 (32 * k)).toNat = 32 * k := by simp; omega
  bv_omega

theorem slot_contains (base : Addr) (j : Nat) :
    Region.Contains ⟨base + BitVec.ofNat 64 (32 * j), 32⟩ (base + BitVec.ofNat 64 (32 * j)) 32 := by
  simp [Region.Contains]

theorem halves (E : V → BitVec 32) (y : Y) :
    (pack E y).extractLsb' 0 128 = y.lo E ∧ (pack E y).extractLsb' 128 128 = y.hi E :=
  ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

theorem holds_set {g : VG.X86_64.State} {d r : XReg} {lo hi : BitVec 128} {E : V → BitVec 32} {y : Y}
    (h : Holds g r E y) (hr : r ≠ d) : Holds (g.setV .l256 d lo hi) r E y := by
  simp only [Holds, State.setV, hr, ↓reduceIte]; exact h

theorem holds_new {g : VG.X86_64.State} {d : XReg} {E : V → BitVec 32} {y : Y} :
    Holds (g.setV .l256 d (y.lo E) (y.hi E)) d E y := by
  simp [Holds, State.setV]

variable {p : Plan} {E : V → BitVec 32}

theorem rel_set {s₀ s : S} {a : Abs} (h : Rel p E s₀ a s) (d : XReg) (y : Y) :
    Rel p E s₀ (a.set d y) { s with vg := s.vg.setV .l256 d (y.lo E) (y.hi E) } := by
  refine ⟨h.same.trans ⟨rfl, rfl, rfl⟩, h.mem, ?_, h.out⟩
  intro r u hu
  simp only [Abs.set] at hu
  by_cases hr : r = d
  · subst hr
    simp only [↓reduceIte, Option.some.injEq] at hu
    cases hu
    exact holds_new
  · simp only [hr, ↓reduceIte] at hu
    exact holds_set (h.regs r u hu) hr

theorem vbinY_q {op : VBinOp} {x y t : Y} (h : vbinY op x y = some t) :
    op.sse.eval (x.lo E) (y.lo E) = t.lo E ∧ op.sse.eval (x.hi E) (y.hi E) = t.hi E := by
  unfold vbinY at h
  split at h <;> cases h <;>
    simp only [VBinOp.sse, Y.lo, Y.hi, Y.zip, paddd_q, pxor_q, pand_q, pandn_q, por_q, punpckldq_q, punpckhdq_q,
      punpcklqdq_q, punpckhqdq_q, T.eval_xor', T.eval, and_self]

theorem astep_vbin {s₀ s : S} {a a' : Abs} {op : VBinOp} {d x y : XReg}
    (h : Rel p E s₀ a s) (e : astep p a (.vg (.vop (.vbin op .l256 d x y))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vbin op .l256 d x y))) s = some s' ∧ Rel p E s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨tx, hx, ty, hy, t, ht, rfl⟩ := e
  have Hx := h.regs x tx hx
  have Hy := h.regs y ty hy
  obtain ⟨lo, hi⟩ := vbinY_q (E := E) ht
  refine ⟨_, exec_vop s _, ?_⟩
  simp only [VOp.exec, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, Hy.1, Hy.2, lo, hi]
  exact rel_set h d t

theorem astep_shift {s₀ s : S} {a a' : Abs} {op : XShiftOp} {d x : XReg} {n : BitVec 8}
    (hop : op = .pslld ∨ op = .psrld)
    (h : Rel p E s₀ a s) (e : astep p a (.vg (.vop (.vshift op .l256 d x n))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vshift op .l256 d x n))) s = some s' ∧ Rel p E s₀ a' s' := by
  refine ⟨_, exec_vop s _, ?_⟩
  rcases hop with rfl | rfl <;>
  · simp only [astep, Option.bind_eq_some_iff] at e
    obtain ⟨tx, hx, e⟩ := e
    split at e
    · rename_i hn
      cases e
      have Hx := h.regs x tx hx
      have := rel_set h d (tx.map (.shl · n.toNat))
      have := rel_set h d (tx.map (.shr · n.toNat))
      simp only [VOp.exec, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, Y.lo, Y.hi, pslld_q _ _ _ _ _ hn,
        psrld_q _ _ _ _ _ hn]
      simp only [Y.lo, Y.hi, Y.map, T.eval] at this ⊢
      assumption
    · cases e

theorem astep_perm {s₀ s : S} {a a' : Abs} {d x y : XReg} {n : BitVec 8}
    (h : Rel p E s₀ a s) (e : astep p a (.vg (.vop (.vperm2i128 d x y n))) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vop (.vperm2i128 d x y n))) s = some s' ∧ Rel p E s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨tx, hx, ty, hy, t, ht, rfl⟩ := e
  have Hx := h.regs x tx hx
  have Hy := h.regs y ty hy
  refine ⟨_, exec_vop s _, ?_⟩
  unfold permY at ht
  split at ht
  · rename_i hn
    subst hn
    cases ht
    simp only [VOp.exec, perm20_0, perm20_1, State.lane, ↓reduceIte, Hx.1, Hy.1]
    exact rel_set h d _
  · split at ht
    · rename_i hn
      subst hn
      cases ht
      simp only [VOp.exec, perm31_0, perm31_1, State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.2, Hy.2]
      exact rel_set h d _
    · cases ht

/-- A slot the run reads still holds its variables. -/
theorem read_slot {s₀ s : S} {a : Abs} (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) {b : Reg} {j : Nat}
    (hj : j < 128) (hok : p.ok b j = true) (hfree : b = p.wb → a.out j = none) :
    s.vg.mem.readW (at_ s₀ b j) 256 = pack E (fresh b j) := by
  refine Eq.trans ?_ (ctx.val b j hok)
  unfold Mem.readW
  congr 1
  apply rind.asm.read_in (r := slotR s₀ b j) (slot_contains _ _)
  intro x hx
  apply h.mem x
  intro k hk hc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨hw, hk128, -⟩ := h.out k y hy
  by_cases hb : b = p.wb
  · subst hb
    have hjk : j ≠ k := by
      rintro rfl
      rw [hfree rfl] at hy
      cases hy
    exact slot_disjoint _ hj hk128 hjk x hx hc
  · exact ctx.apart b j k hok hb hw x hx hc

theorem load_ok {s₀ s : S} {a : Abs} (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) {m : MemOp} {b : Reg} {j : Nat}
    (hs : slot m = some (b, j)) (hok : p.ok b j = true) (hfree : b = p.wb → a.out j = none) :
    s.vg.load256 (s.vg.ea m) = some (pack E (fresh b j)) := by
  obtain ⟨hj, hea⟩ := slot_spec hs s.vg
  have hp : s.vg.ea m = at_ s₀ b j := by rw [hea, h.same.gpr]; rfl
  simp only [hp, State.load256, h.same.rd, h.same.wr, ctx.rd b j hok, ↓reduceIte]
  exact congrArg some (read_slot ctx h hj hok hfree)

theorem memY_spec {a : Abs} {m : MemOp} {y : Y} (h : memY p a m = some y) :
    ∃ b j, slot m = some (b, j) ∧ p.ok b j = true ∧ (b = p.wb → a.out j = none) ∧ y = fresh b j := by
  unfold memY at h
  split at h
  · rename_i b j hs
    split at h
    · rename_i hc
      cases h
      exact ⟨b, j, hs, by simpa using hc.1, hc.2, rfl⟩
    · cases h
  · cases h

theorem astep_load {s₀ s : S} {a a' : Abs} {op : VBinOp} {d x : XReg} {m : MemOp}
    (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) (e : astep p a (.vg (.vbinLoad op .l256 d x m)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vbinLoad op .l256 d x m)) s = some s' ∧ Rel p E s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨tx, hx, t, ht, rfl⟩ := e
  have Hx := h.regs x tx hx
  suffices ∃ v, s.vg.load256 (s.vg.ea m) = some v ∧
      op.sse.eval (tx.lo E) (v.extractLsb' 0 128) = t.lo E ∧
      op.sse.eval (tx.hi E) (v.extractLsb' 128 128) = t.hi E by
    obtain ⟨v, hv, lo, hi⟩ := this
    refine ⟨_, exec_load hv, ?_⟩
    simp only [State.lane, ↓reduceIte, Nat.one_ne_zero, Hx.1, Hx.2, lo, hi]
    exact rel_set h d t
  unfold loadY at ht
  split at ht
  · simp only [Option.map_eq_some_iff] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    obtain ⟨b, j, hs, hok, hfree, rfl⟩ := memY_spec hy
    obtain ⟨lo, hi⟩ := halves E (fresh b j)
    refine ⟨_, load_ok ctx h hs hok hfree, ?_, ?_⟩
    · rw [lo]; simp only [VBinOp.sse, Y.lo, Y.zip, paddd_q, T.eval]
    · rw [hi]; simp only [VBinOp.sse, Y.hi, Y.zip, paddd_q, T.eval]
  · split at ht
    · rename_i hc
      cases ht
      obtain ⟨hs, hok, hwb⟩ := hc
      have hv := load_ok ctx h hs hok (fun hb => absurd hb.symm hwb)
      obtain ⟨lo, hi⟩ := halves E (fresh .rdx 0)
      have hm := ctx.mask hok
      refine ⟨_, hv, ?_, ?_⟩
      · rw [lo]
        simp only [Y.lo, fresh, Y.of, T.eval, hm 0 (by decide), hm 1 (by decide), hm 2 (by decide),
          hm 3 (by decide), bswapMask_eq, VBinOp.sse, pshufb_q, Y.map]
      · rw [hi]
        simp only [Y.hi, fresh, Y.of, T.eval, hm 4 (by decide), hm 5 (by decide), hm 6 (by decide),
          hm 7 (by decide)]
        rw [show maskWord 4 = maskWord 0 from rfl, show maskWord 5 = maskWord 1 from rfl,
          show maskWord 6 = maskWord 2 from rfl, show maskWord 7 = maskWord 3 from rfl, bswapMask_eq]
        simp only [VBinOp.sse, pshufb_q, Y.map, T.eval]
    · cases ht
  · cases ht

theorem astep_movLoad {s₀ s : S} {a a' : Abs} {d : XReg} {m : MemOp}
    (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) (e : astep p a (.vg (.vmovdquLoad .l256 d m)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vmovdquLoad .l256 d m)) s = some s' ∧ Rel p E s₀ a' s' := by
  simp only [astep, Option.map_eq_some_iff] at e
  obtain ⟨y, hy, rfl⟩ := e
  obtain ⟨b, j, hs, hok, hfree, rfl⟩ := memY_spec hy
  obtain ⟨lo, hi⟩ := halves E (fresh b j)
  refine ⟨_, exec_movLoad (load_ok ctx h hs hok hfree), ?_⟩
  rw [lo, hi]
  exact rel_set h d _

theorem astep_store {s₀ s : S} {a a' : Abs} {r : XReg} {m : MemOp}
    (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) (e : astep p a (.vg (.vmovdquStore .l256 m r)) = some a') :
    ∃ s', Rind.X86_64.exec (.vg (.vmovdquStore .l256 m r)) s = some s' ∧ Rel p E s₀ a' s' := by
  simp only [astep, Option.bind_eq_some_iff] at e
  obtain ⟨t, ht, e⟩ := e
  split at e
  · rename_i b k hs
    split at e
    · rename_i hc
      cases e
      obtain ⟨rfl, hw⟩ := hc
      obtain ⟨hk, hea⟩ := slot_spec hs s.vg
      have Ht := h.regs r t ht
      have hp : s.vg.ea m = at_ s₀ p.wb k := by rw [hea, h.same.gpr]; rfl
      have hin : InRegions s.vg.wr (at_ s₀ p.wb k) 32 := by rw [h.same.wr]; exact ctx.wr k hw
      refine ⟨{ s with vg := { s.vg with mem := s.vg.mem.writeW (at_ s₀ p.wb k) (s.vg.ymm r) } }, ?_, ?_⟩
      · change ((s.vg.store256 (s.vg.ea m) (s.vg.ymm r)).map _) = _
        simp only [State.store256, hp, hin, ↓reduceIte, Option.map_some]
      · refine ⟨h.same.trans ⟨rfl, rfl, rfl⟩, ?_, h.regs, ?_⟩
        · intro x hx
          have hk' := hx k (by simp [Abs.store])
          refine (write_other _ _ _ _ _ (rind.asm.outside hk')).trans (h.mem x fun j hj => hx j ?_)
          simp only [Abs.store]
          split <;> simp_all
        · intro j u hu
          simp only [Abs.store] at hu
          by_cases hj : j = k
          · subst hj
            simp only [↓reduceIte, Option.some.injEq] at hu
            cases hu
            refine ⟨hw, hk, ?_⟩
            change (s.vg.mem.writeW (at_ s₀ p.wb j) (s.vg.ymm r)).readW (at_ s₀ p.wb j) (8 * 32) = _
            rw [Mem.readW_writeW_self _ _ 32 _ (by decide)]
            exact Ht.ymm
          · simp only [hj, ↓reduceIte] at hu
            obtain ⟨hwj, hj128, hv⟩ := h.out j u hu
            refine ⟨hwj, hj128, ?_⟩
            change (s.vg.mem.writeW (at_ s₀ p.wb k) (s.vg.ymm r)).readW (at_ s₀ p.wb j) 256 = _
            rw [at_, at_, readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega)
              (by omega)]
            exact hv
    · cases e
  · cases e

theorem astep_sound {s₀ s : S} {a a' : Abs} {i : Rind.X86_64.Instr}
    (ctx : Ctx p E s₀) (h : Rel p E s₀ a s) (e : astep p a i = some a') :
    ∃ s', Rind.X86_64.exec i s = some s' ∧ Rel p E s₀ a' s' := by
  unfold astep at e
  split at e
  · exact astep_vbin h e
  · exact astep_shift (.inl rfl) h e
  · exact astep_shift (.inr rfl) h e
  · exact astep_perm h e
  · exact astep_load ctx h e
  · exact astep_movLoad ctx h e
  · exact astep_store ctx h e
  · cases e

theorem arun_sound {s₀ : S} (ctx : Ctx p E s₀) :
    ∀ (is : List Rind.X86_64.Instr) (a a' : Abs) (s : S), Rel p E s₀ a s → arun p a is = some a' →
      ∃ s' tr, execBlock I is s = some (s', tr) ∧ Rel p E s₀ a' s'
  | [], a, a', s, h, e => by cases e; exact ⟨s, [], rfl, h⟩
  | i :: is, a, a', s, h, e => by
    simp only [arun, Option.bind_eq_some_iff] at e
    obtain ⟨b, hb, e⟩ := e
    obtain ⟨s₁, hs₁, h₁⟩ := astep_sound ctx h hb
    obtain ⟨s', tr, hs', h'⟩ := arun_sound ctx is b a' s₁ h₁ e
    refine ⟨s', (Rind.X86_64.addrs i s).map Leak.addr ++ tr, ?_, h'⟩
    simp only [execBlock, hs₁, hs', Option.map_some]

end rind.x86_64.sha256x8
