module

-- separate module: its proofs (about 2 s, the terms' evaluation) are not checked again when `Stage` changes

public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
public import VerifiedGarbage.Proof.Framework.SymRun
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Mem

/-!
# P-256 on x86-64 with AVX512_IFMA: straight-line vector code, lane by lane

The vector code of the joint multiplication computes on the four quadwords
(lanes) of all thirty-two `ymm` registers, with `EVEX.256` instructions
only. It loads and stores 32 bytes at offsets of the working space (`rdi`)
that are multiples of 32, loads its constants from a table (at `cb`), and
loads from other registers' addresses (a table's entry).

`VSym.run` computes each quadword after a block of such instructions as a
term (`T`) in the quadwords of the registers and of the memory before it,
and the stores as a list of terms; a load of 32 bytes that the block stored
is the term stored, and a load of constants is their numbers. `run_ok`
proves the machine agrees.
-/

@[expose] public section

namespace VG.Proof.P256.X86_64.Ifma

open VG VG.X86_64
open VG.Proof.Bignum.X86_64.AmmSym (baseOff baseOff_ok)
open VG.Proof.Bignum.X86_64.Ifma (vi vreg_vi vi_lt vi_inj qv qv_setVy qword256_lanes qword_lane256 qword256_madd
  lane_app0 lane_app1 gpr_setVy)
open VG.Proof.Poly1305.X86_64.Avx2 (qword_app0 qword_app1 qword_paddq qword_psrlq qword_psllq mod2_lt qword256_eq qword256_cat
  qword_and qword256_perm sel4 sel4_lt lo32 qword_pmuludq qw qw_lane qw_vpblendd pick2)
open VG.Proof.X25519.X86_64.Ifma (mad52 qword_madd52 qword_psubq)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)

/-! ## Terms -/

/-- One of four, by lane. -/
def pick4 {α : Type} (a b c d : α) (k : Nat) : α :=
  match k with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- A quadword of a vector register, in terms of the start. -/
inductive T
  /-- Quadword `k` of the vector register numbered `r`. -/
  | reg (r : Nat)
  /-- The numbers `w0`, …, `w3`. -/
  | lit (w0 w1 w2 w3 : Nat)
  /-- Quadword `k` of the 32 bytes at `b + d`. -/
  | ld (b : Reg) (d : Nat)
  | add (a b : T)
  | sub (a b : T)
  | shl (a : T) (n : Nat)
  | shr (a : T) (n : Nat)
  /-- The arithmetic shift right. -/
  | sra (a : T) (n : Nat)
  /-- The low `j_k` bits of quadword `k`. -/
  | mask (a : T) (j0 j1 j2 j3 : Nat)
  /-- Quadword `k` of `b` where bit `k` of `m` is set, else of `a`. -/
  | blend (a b : T) (m : Nat)
  /-- `vpermq`: quadword `sel4 o k` of `a`. -/
  | perm (a : T) (o : Nat)
  /-- The product of the low halves. -/
  | mul (a b : T)
  /-- `vpmadd52luq`, `vpmadd52huq` (`h`). -/
  | mad (h : Bool) (c a b : T)
  /-- Shifted left by `n` (in 64 bits), then right by `k`. -/
  | slr (a : T) (n k : Nat)
  /-- `b` where `c` is set, else `a` (`c` all ones or zero, where it means anything). -/
  | sel (c a b : T)
  deriving DecidableEq, Repr

def T.eval (s₀ : State) : T → Nat → BitVec 64
  | .reg r, k => qv s₀ (vreg r) k
  | .lit a b c d, k => BitVec.ofNat 64 (pick4 a b c d k)
  | .ld b d, k => s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64
  | .add a b, k => a.eval s₀ k + b.eval s₀ k
  | .sub a b, k => a.eval s₀ k - b.eval s₀ k
  | .shl a n, k => a.eval s₀ k <<< n
  | .shr a n, k => a.eval s₀ k >>> n
  | .sra a n, k => (a.eval s₀ k).sshiftRight n
  | .mask a j0 j1 j2 j3, k => a.eval s₀ k &&& BitVec.ofNat 64 (2 ^ pick4 j0 j1 j2 j3 k - 1)
  | .blend a b m, k => if m.testBit k then b.eval s₀ k else a.eval s₀ k
  | .perm a o, k => a.eval s₀ (sel4 o k)
  | .mul a b, k => lo32 (a.eval s₀ k) * lo32 (b.eval s₀ k)
  | .mad h c a b, k => mad52 h (c.eval s₀ k) (a.eval s₀ k) (b.eval s₀ k)
  | .slr a n j, k => (a.eval s₀ k <<< n) >>> j
  | .sel c a b, k => (c.eval s₀ k &&& b.eval s₀ k) ||| (~~~c.eval s₀ k &&& a.eval s₀ k)

/-- The 32 bytes of a term. -/
def T.val (s₀ : State) (t : T) : BitVec 256 := t.eval s₀ 3 ++ t.eval s₀ 2 ++ t.eval s₀ 1 ++ t.eval s₀ 0

theorem qword256_val (s₀ : State) (t : T) {k : Nat} (hk : k < 4) : qword256 (t.val s₀) k = t.eval s₀ k := by
  rw [T.val, qword256_cat _ _ _ _ hk]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> rfl

/-! ## The machine -/

/-- What a block runs with: the register its constants are at and their
quadwords, the bytes it may load from each other register's address, and
the bytes of the working space at `rdi` that it loads and stores. -/
structure Par where
  cb : Reg
  cst : List Nat
  lim : Reg → Nat
  win : Nat
  /-- The parts of the working space that the stores are in: where each starts, and its length. -/
  zs : List (Nat × Nat)
  /-- The offsets of the working space that are loaded from and stored to, modulo 32. -/
  al : Nat

/-- Whether the 32 bytes at `o` are in one of the parts `zs`. -/
def inZ (zs : List (Nat × Nat)) (o : Nat) : Bool := zs.any fun z => Nat.ble z.1 o && Nat.ble (o + 32) (z.1 + z.2)

theorem inZ_ok {zs : List (Nat × Nat)} {o : Nat} (h : inZ zs o = true) : ∃ z ∈ zs, z.1 ≤ o ∧ o + 32 ≤ z.1 + z.2 := by
  obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨z, hz, h⟩

/-- The parts `ys` are in the parts `zs`. -/
def SubZ (zs ys : List (Nat × Nat)) : Prop := ∀ y ∈ ys, ∃ z ∈ zs, z.1 ≤ y.1 ∧ y.1 + y.2 ≤ z.1 + z.2

instance (zs ys : List (Nat × Nat)) : Decidable (SubZ zs ys) := inferInstanceAs (Decidable (∀ y ∈ ys, ∃ z ∈ zs, _))

/-- What is true of the only part. -/
theorem all1 {p : Nat × Nat → Prop} {z : Nat × Nat} (h : p z) : ∀ y ∈ [z], p y := fun _ hy => List.mem_singleton.1 hy ▸ h

/-- The terms of the thirty-two vector registers (by number), and the stores
into the working space, the last first: the offset and what was stored. -/
structure VSym where
  reg : Nat → T
  st : List (Nat × T)

def VSym.init : VSym := ⟨.reg, []⟩

/-- (`Nat.beq`, as `ESym.set`.) -/
def VSym.set (σ : VSym) (d : VReg) (t : T) : VSym :=
  { σ with reg := fun r => bif Nat.beq r (vi d) then t else σ.reg r }

def VSym.get (σ : VSym) (r : VReg) : T := σ.reg (vi r)

/-- The 32 bytes at offset `o` of the working space after the stores `st`. -/
def look : List (Nat × T) → Nat → T
  | [], o => .ld .rdi o
  | (e, t) :: st, o => bif Nat.beq e o then t else look st o

/-- The four constants at offset `o` of the table. -/
def litOf (cst : List Nat) (o : Nat) : Option T :=
  if o % 8 = 0 ∧ o / 8 + 4 ≤ cst.length then
    some (.lit (cst.getD (o / 8) 0) (cst.getD (o / 8 + 1) 0) (cst.getD (o / 8 + 2) 0) (cst.getD (o / 8 + 3) 0))
  else none

/-- The term of 32 bytes of memory. -/
def VSym.src (P : Par) (σ : VSym) (m : MemOp) : Option T :=
  (baseOff m).bind fun bo =>
    if bo.1 = .rdi then (if bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win then some (look σ.st bo.2) else none)
    else if bo.1 = P.cb then litOf P.cst bo.2
    else if bo.2 + 32 ≤ P.lim bo.1 then some (.ld bo.1 bo.2) else none

/-- The term of the 32 bytes of the working space that hold the `w` quadwords at `m`, after the stores `st`, and the first one's number there. -/
def partOf (P : Par) (st : List (Nat × T)) (m : MemOp) (w : Nat) : Option (T × Nat) :=
  (baseOff m).bind fun bo =>
    let k := (bo.2 + 32 - P.al) % 32 / 8
    let q := bo.2 - 8 * k
    if bo.1 = .rdi ∧ q % 32 = P.al ∧ q + 8 * k = bo.2 ∧ q + 32 ≤ P.win ∧ k + w ≤ 4 then some (look st q, k) else none

/-- A quadword of memory, in all lanes; and one or two, with zeros above them. -/
def bcT (x : T × Nat) : T := .perm x.1 (85 * x.2)
def lo1T (x : T × Nat) : T := .mask (.perm x.1 x.2) 64 0 0 0
def lo2T (x : T × Nat) : T := .mask (.perm x.1 (x.2 + 4 * (x.2 + 1))) 64 64 0 0

/-- What a shift left by `w` does, for a `w` that is 0, 1 or at least 64: whether it shifts by one, and the bits it leaves. -/
def cntBit (w : Nat) : Option (Nat × Nat) :=
  if w = 0 then some (0, 64) else if w = 1 then some (1, 64) else if 64 ≤ w ∧ w < 2 ^ 64 then some (0, 0) else none

/-- `a`, each lane shifted left by that of `c`. -/
def shlvOf (a : T) : T → Option T
  | .lit c0 c1 c2 c3 =>
    (cntBit c0).bind fun x => (cntBit c1).bind fun y => (cntBit c2).bind fun z => (cntBit c3).map fun u =>
      .mask (.blend a (.shl a 1) (x.1 + 2 * y.1 + 4 * z.1 + 8 * u.1)) x.2 y.2 z.2 u.2
  | _ => none

/-- `j` with `w = 2^j - 1`, `j ≤ 64`. -/
def maskBits (w : Nat) : Option Nat := (List.range 65).find? fun j => 2 ^ j - 1 == w

/-- The widths of a term of constants `2^j - 1`. -/
def maskOf : T → Option (Nat × Nat × Nat × Nat)
  | .lit a b c d =>
    (maskBits a).bind fun x => (maskBits b).bind fun y => (maskBits c).bind fun z => (maskBits d).map fun u =>
      (x, y, z, u)
  | _ => none

/-- `vpshufb` with the order that shifts quadwords left by 32 bits and keeps the low 48. -/
def shufOf (a : T) : T → Option T
  | .lit w0 w1 w2 w3 =>
    if w0 = 0x8080010080808080 ∧ w1 = 0x8080090880808080 ∧ w2 = 0x8080010080808080 ∧ w3 = 0x8080090880808080 then
      some (.mask (.shl a 32) 48 48 48 48) else none
  | _ => none

/-- Whether a quadword is all ones (`some true`) or zero. -/
def laneBit (w : Nat) : Option Nat :=
  if w = 0 then some 0 else if w = 2 ^ 64 - 1 then some 1 else none

/-- The lanes a term of constants selects: bit `k` for all ones in quadword
`k`, which is otherwise zero. -/
def blendOf : T → Option Nat
  | .lit a b c d =>
    (laneBit a).bind fun x => (laneBit b).bind fun y => (laneBit c).bind fun z => (laneBit d).map fun u =>
      x + 2 * y + 4 * z + 8 * u
  | _ => none

/-- A shift right, of a shift left, of constants or of anything else. -/
def shrOf (t : T) (n : Nat) : T :=
  match t with
  | .shl x m => .slr x m n
  | .lit a b c d => .lit (a % 2 ^ 64 / 2 ^ n) (b % 2 ^ 64 / 2 ^ n) (c % 2 ^ 64 / 2 ^ n) (d % 2 ^ 64 / 2 ^ n)
  | t => .shr t n

/-- `b` in the lanes of the mask `c`, else `a`: by the mask's lanes if it is of constants. -/
def selOf (c a b : T) : T :=
  match blendOf c with
  | some m => .blend a b m
  | none => .sel c a b

def VSym.eop (σ : VSym) : EOp → Option VSym
  | .bin .vpaddq d a b => some (σ.set d (.add (σ.get a) (σ.get b)))
  | .bin .vpsubq d a b => some (σ.set d (.sub (σ.get a) (σ.get b)))
  | .bin .vpxorq d a b => if a = b then some (σ.set d (.lit 0 0 0 0)) else none
  | .bin .vpandq d a b => (maskOf (σ.get b)).map fun j => σ.set d (.mask (σ.get a) j.1 j.2.1 j.2.2.1 j.2.2.2)
  | .bin .vpshufb d a b => (shufOf (σ.get a) (σ.get b)).map (σ.set d)
  | .shift .vpsrlq d a n => if n.toNat < 64 then some (σ.set d (shrOf (σ.get a) n.toNat)) else none
  | .shift .vpsllq d a n => if n.toNat < 64 then some (σ.set d (.shl (σ.get a) n.toNat)) else none
  | .vpsraq d a n => if n.toNat < 64 then some (σ.set d (.sra (σ.get a) n.toNat)) else none
  | .vpermq d a o => some (σ.set d (.perm (σ.get a) o.toNat))
  | .vpternlogq d a b n =>
    if n = 0xD8 then some (σ.set d (selOf (σ.get b) (σ.get d) (σ.get a))) else none
  | .vmovdqa64 d a => some (σ.set d (σ.get a))
  | .vpmadd52 h d a b => some (σ.set d (.mad h (σ.get d) (σ.get a) (σ.get b)))
  | _ => none

/-- The result of an AVX2 instruction of two operands. -/
def binT : VBinOp → T → T → Option T
  | .vpaddq, a, b => some (.add a b)
  | .vpsubq, a, b => some (.sub a b)
  | .vpmuludq, a, b => some (.mul a b)
  | .vpand, a, b => (maskOf b).map fun j => .mask a j.1 j.2.1 j.2.2.1 j.2.2.2
  | _, _, _ => none

/-- The quadwords of the second operand that `vpblendd` takes, where they are whole. -/
def blendQ (n : Nat) : Option Nat :=
  (List.range 16).find? fun m => (if m.testBit 0 then 3 else 0) + (if m.testBit 1 then 12 else 0) + (if m.testBit 2 then 48 else 0) +
    (if m.testBit 3 then 192 else 0) == n

/-- The lanes `m` of `b`, and the others of `a`. -/
def blendT (a b : T) (m : Nat) : T :=
  match a, b with
  | .lit a0 a1 a2 a3, .lit b0 b1 b2 b3 =>
    .lit (bif m.testBit 0 then b0 else a0) (bif m.testBit 1 then b1 else a1) (bif m.testBit 2 then b2 else a2) (bif m.testBit 3 then b3 else a3)
  | a, b => .blend a b m

theorem blendT_eval (s₀ : State) (a b : T) (m : Nat) {k : Nat} (hk : k < 4) : (blendT a b m).eval s₀ k = if m.testBit k then b.eval s₀ k else a.eval s₀ k := by
  unfold blendT
  split
  · rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [T.eval, pick4, Bool.cond_eq_ite] <;> split <;> rfl
  · rfl

/-- AVX2 instructions. -/
def VSym.vop (σ : VSym) : VOp → Option VSym
  | .vbin .vpxor .l256 d a b => if a = b then some (σ.set (.lo d) (.lit 0 0 0 0)) else none
  | .vbin op .l256 d a b => (binT op (σ.get (.lo a)) (σ.get (.lo b))).map (σ.set (.lo d))
  | .vbin op .l128 d a b => (binT op (σ.get (.lo a)) (σ.get (.lo b))).map fun t => σ.set (.lo d) (.mask t 64 64 0 0)
  | .vshift .psrldq .l128 d a n => if n = 8 then some (σ.set (.lo d) (.mask (.perm (σ.get (.lo a)) 1) 64 0 0 0)) else none
  | .vpshufd .l256 d a o => if o = 78 then some (σ.set (.lo d) (.perm (σ.get (.lo a)) 177)) else none
  | .vvar .vpsllvq .l256 d a b => (shlvOf (σ.get (.lo a)) (σ.get (.lo b))).map (σ.set (.lo d))
  | .vshift .psrlq .l256 d a n => if n.toNat < 64 then some (σ.set (.lo d) (shrOf (σ.get (.lo a)) n.toNat)) else none
  | .vshift .psllq .l256 d a n => if n.toNat < 64 then some (σ.set (.lo d) (.shl (σ.get (.lo a)) n.toNat)) else none
  | .vpermq d a o => some (σ.set (.lo d) (.perm (σ.get (.lo a)) o.toNat))
  | .vpblendd .l256 d a b n => (blendQ n.toNat).map fun m => σ.set (.lo d) (blendT (σ.get (.lo a)) (σ.get (.lo b)) m)
  | .vmovdqa .l256 d a => some (σ.set (.lo d) (σ.get (.lo a)))
  | _ => none

/-- One instruction. -/
def VSym.step (P : Par) (σ : VSym) : Instr → Option VSym
  | .eop o => σ.eop o
  | .evLoad d m => (σ.src P m).map fun t => σ.set d t
  | .evMadd52Load h d a m => (σ.src P m).map fun t => σ.set d (.mad h (σ.get d) (σ.get a) t)
  | .evStore m r => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some { σ with st := (bo.2, σ.get r) :: σ.st }
    else none
  | .vop o => σ.vop o
  | .vbinLoad op .l256 d a m => (σ.src P m).bind fun t => (binT op (σ.get (.lo a)) t).map (σ.set (.lo d))
  | .vmovdquLoad .l256 d m => (σ.src P m).map fun t => σ.set (.lo d) t
  | .vmovdquStore .l256 m r => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some { σ with st := (bo.2, σ.get (.lo r)) :: σ.st }
    else none
  | .evBroadcastLoad d m => (partOf P σ.st m 1).map fun x => σ.set d (bcT x)
  | .vpbroadcastqLoad d m => (partOf P σ.st m 1).map fun x => σ.set (.lo d) (bcT x)
  | .vmovqLoad d m => (partOf P σ.st m 1).map fun x => σ.set (.lo d) (lo1T x)
  | .vmovdquLoad .l128 d m => (partOf P σ.st m 2).map fun x => σ.set (.lo d) (lo2T x)
  | .vmovdquStore .l128 m r => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then
      some { σ with st := (bo.2, .blend (look σ.st bo.2) (σ.get (.lo r)) 3) :: σ.st }
    else none
  | _ => none

def VSym.run (P : Par) (σ : VSym) : List Instr → Option VSym
  | [] => some σ
  | i :: is => (σ.step P i).bind fun σ' => σ'.run P is

/-! ### For the kernel -/

open VG.SymRun (Act)

/-- `VSym.src`, of the stores. -/
def srcOf (P : Par) (st : List (Nat × T)) (m : MemOp) : Option T :=
  (baseOff m).bind fun bo =>
    if bo.1 = .rdi then (if bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win then some (look st bo.2) else none)
    else if bo.1 = P.cb then litOf P.cst bo.2
    else if bo.2 + 32 ≤ P.lim bo.1 then some (.ld bo.1 bo.2) else none

/-- `VSym.eop`, as an `Act`. -/
def VSym.eact : EOp → Act T (List (Nat × T))
  | .bin .vpaddq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => some (.add x y)
  | .bin .vpsubq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => some (.sub x y)
  | .bin .vpxorq d a b => if a = b then .r0 (vi d) fun _ => some (.lit 0 0 0 0) else .bad
  | .bin .vpandq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y =>
    (maskOf y).map fun j => .mask x j.1 j.2.1 j.2.2.1 j.2.2.2
  | .bin .vpshufb d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => shufOf x y
  | .shift .vpsrlq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => some (shrOf x n.toNat) else .bad
  | .shift .vpsllq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => some (.shl x n.toNat) else .bad
  | .vpsraq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => some (.sra x n.toNat) else .bad
  | .vpermq d a o => .r1 (vi d) (vi a) fun _ x => some (.perm x o.toNat)
  | .vpternlogq d a b n =>
    if n = 0xD8 then .r3 (vi d) (vi b) (vi d) (vi a) fun _ x y z => some (selOf x y z) else .bad
  | .vmovdqa64 d a => .r1 (vi d) (vi a) fun _ x => some x
  | .vpmadd52 h d a b => .r3 (vi d) (vi d) (vi a) (vi b) fun _ w x y => some (.mad h w x y)
  | _ => .bad

/-- `VSym.vop`, as an `Act`. -/
def VSym.vact : VOp → Act T (List (Nat × T))
  | .vbin .vpxor .l256 d a b => if a = b then .r0 (vi (.lo d)) fun _ => some (.lit 0 0 0 0) else .bad
  | .vbin op .l256 d a b => .r2 (vi (.lo d)) (vi (.lo a)) (vi (.lo b)) fun _ x y => binT op x y
  | .vbin op .l128 d a b => .r2 (vi (.lo d)) (vi (.lo a)) (vi (.lo b)) fun _ x y => (binT op x y).map fun t => .mask t 64 64 0 0
  | .vshift .psrldq .l128 d a n => if n = 8 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (.mask (.perm x 1) 64 0 0 0) else .bad
  | .vpshufd .l256 d a o => if o = 78 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (.perm x 177) else .bad
  | .vvar .vpsllvq .l256 d a b => .r2 (vi (.lo d)) (vi (.lo a)) (vi (.lo b)) fun _ x y => shlvOf x y
  | .vshift .psrlq .l256 d a n => if n.toNat < 64 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (shrOf x n.toNat) else .bad
  | .vshift .psllq .l256 d a n => if n.toNat < 64 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (.shl x n.toNat) else .bad
  | .vpermq d a o => .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (.perm x o.toNat)
  | .vpblendd .l256 d a b n => .r2 (vi (.lo d)) (vi (.lo a)) (vi (.lo b)) fun _ x y => (blendQ n.toNat).map fun m => blendT x y m
  | .vmovdqa .l256 d a => .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some x
  | _ => .bad

/-- `VSym.step`, as an `Act`. -/
def VSym.act (P : Par) : Instr → Act T (List (Nat × T))
  | .eop o => VSym.eact o
  | .evLoad d m => .r0 (vi d) fun st => srcOf P st m
  | .evMadd52Load h d a m => .r2 (vi d) (vi d) (vi a) fun st w x => (srcOf P st m).map fun t => .mad h w x t
  | .evStore m r => .s1 (vi r) fun st x => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some ((bo.2, x) :: st) else none
  | .vop o => VSym.vact o
  | .vbinLoad op .l256 d a m => .r1 (vi (.lo d)) (vi (.lo a)) fun st x => (srcOf P st m).bind fun t => binT op x t
  | .vmovdquLoad .l256 d m => .r0 (vi (.lo d)) fun st => srcOf P st m
  | .vmovdquStore .l256 m r => .s1 (vi (.lo r)) fun st x => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some ((bo.2, x) :: st) else none
  | .evBroadcastLoad d m => .r0 (vi d) fun st => (partOf P st m 1).map bcT
  | .vpbroadcastqLoad d m => .r0 (vi (.lo d)) fun st => (partOf P st m 1).map bcT
  | .vmovqLoad d m => .r0 (vi (.lo d)) fun st => (partOf P st m 1).map lo1T
  | .vmovdquLoad .l128 d m => .r0 (vi (.lo d)) fun st => (partOf P st m 2).map lo2T
  | .vmovdquStore .l128 m r => .s1 (vi (.lo r)) fun st x => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some ((bo.2, .blend (look st bo.2) x 3) :: st) else none
  | _ => .bad

theorem VSym.eact_below (o : EOp) : (VSym.eact o).Below (2 ^ 5) := by
  unfold VSym.eact
  split <;> (try split) <;> first
    | trivial | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩
    | exact ⟨vi_lt _, vi_lt _, vi_lt _, vi_lt _⟩

theorem VSym.vact_below (o : VOp) : (VSym.vact o).Below (2 ^ 5) := by
  unfold VSym.vact
  split <;> (try split) <;> first
    | trivial | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩

theorem VSym.act_below (P : Par) (i : Instr) : (VSym.act P i).Below (2 ^ 5) := by
  unfold VSym.act
  split <;> first
    | trivial | exact VSym.eact_below _ | exact VSym.vact_below _ | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩

theorem VSym.eop_act (g : Nat → T) (st : List (Nat × T)) (o : EOp) :
    (VSym.mk g st).eop o = ((VSym.eact o).app g st).map fun p => ⟨p.1, p.2⟩ := by
  unfold VSym.eop VSym.eact
  split <;> first
    | rfl | (split <;> rfl)
    | (simp only [Act.app, Option.map_map]; rfl)

theorem VSym.vop_act (g : Nat → T) (st : List (Nat × T)) (o : VOp) :
    (VSym.mk g st).vop o = ((VSym.vact o).app g st).map fun p => ⟨p.1, p.2⟩ := by
  unfold VSym.vop VSym.vact
  split <;> first
    | rfl | (split <;> rfl)
    | (simp only [Act.app, Option.map_map]; rfl)

theorem VSym.step_act (P : Par) (g : Nat → T) (st : List (Nat × T)) (i : Instr) :
    (VSym.mk g st).step P i = ((VSym.act P i).app g st).map fun p => ⟨p.1, p.2⟩ := by
  unfold VSym.step VSym.act
  split
  · exact VSym.eop_act g st _
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]
    cases baseOff _ with
    | none => rfl
    | some bo => simp only [Option.bind_some]; split <;> rfl
  · exact VSym.vop_act g st _
  · rename_i op d a m
    simp only [Act.app, Option.map_map, VSym.src, srcOf]
    cases (baseOff m).bind _ with
    | none => rfl
    | some t => simp only [Option.bind_some]; rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]
    cases baseOff _ with
    | none => rfl
    | some bo => simp only [Option.bind_some]; split <;> rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]; rfl
  · simp only [Act.app, Option.map_map]
    cases baseOff _ with
    | none => rfl
    | some bo => simp only [Option.bind_some]; split <;> rfl
  · rfl

/-- `k t`, with `t` evaluated. -/
noncomputable def T.seq {β : Type} (t : T) (k : T → β) : β :=
  T.rec (motive := fun _ => (T → β) → β) (fun r k => k (.reg r)) (fun a b c d k => k (.lit a b c d))
    (fun b d k => k (.ld b d)) (fun a b _ _ k => k (.add a b)) (fun a b _ _ k => k (.sub a b))
    (fun a n _ k => k (.shl a n)) (fun a n _ k => k (.shr a n)) (fun a n _ k => k (.sra a n))
    (fun a j0 j1 j2 j3 _ k => k (.mask a j0 j1 j2 j3)) (fun a b m _ _ k => k (.blend a b m))
    (fun a o _ k => k (.perm a o)) (fun a b _ _ k => k (.mul a b)) (fun h c a b _ _ _ k => k (.mad h c a b)) (fun a n j _ k => k (.slr a n j))
    (fun c a b _ _ _ k => k (.sel c a b)) t k

theorem T.seq_eq {β : Type} (t : T) (k : T → β) : t.seq k = k t := by cases t <;> rfl

/-- What `f` makes of the terms of the registers and the stores after a block, as the kernel runs it. -/
noncomputable def VSym.runK {β : Type} (P : Par) (is : List Instr)
    (f : SymRun.Tree T → List (Nat × T) → Option β) : Option β :=
  SymRun.run T.seq (VSym.act P) is (SymRun.Tree.ofFn 5 .reg) [] f

theorem VSym.runK_ok {β : Type} {P : Par} {is : List Instr} {f : SymRun.Tree T → List (Nat × T) → Option β} {b : β}
    (h : VSym.runK P is f = some b) :
    ∃ σ t, VSym.init.run P is = some σ ∧ SymRun.Tree.Holds 5 t σ.reg ∧ f t σ.st = some b := by
  obtain ⟨g, st, t, e, ht, hc⟩ := SymRun.run_sound T.seq_eq (VSym.act_below P) is (SymRun.Tree.holds_ofFn 5 T.reg) h
  refine ⟨⟨g, st⟩, t, ?_, ht, hc⟩
  have := SymRun.runs (run := fun σ is => VSym.run P σ is) (step := fun σ i => VSym.step P σ i) VSym.mk
    (VSym.step_act P) (fun _ => rfl) (fun _ _ _ => rfl) is T.reg []
  exact this.trans (by rw [e]; rfl)

/-! ## The machine agrees -/

/-- The memory after the stores `st` (the last first). -/
def stores (s₀ : State) : List (Nat × T) → Mem
  | [] => s₀.mem
  | (d, t) :: st => (stores s₀ st).writeW (s₀.gpr .rdi + BitVec.ofNat 64 d) (t.val s₀)

/-- `s₀` with the vector registers and memory of `s`. -/
def vm (s₀ s : State) : State :=
  { s₀ with xmm := s.xmm, ymmHi := s.ymmHi, zmmHi := s.zmmHi, ymmH := s.ymmH, zmmHiH := s.zmmHiH, mem := s.mem }

/-- The terms `σ` hold in `s`, which differs from `s₀` only in its vector
registers and the stores of `σ`. -/
structure SRel (P : Par) (σ : VSym) (s₀ s : State) : Prop where
  reg : ∀ r k, k < 4 → qv s r k = (σ.reg (vi r)).eval s₀ k
  eq : vm s₀ s = s
  mem : s.mem = stores s₀ σ.st
  al : ∀ e ∈ σ.st, e.1 % 32 = P.al ∧ e.1 + 32 ≤ P.win
  lo : ∀ e ∈ σ.st, inZ P.zs e.1 = true

theorem SRel.gpr {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) : s.gpr = s₀.gpr := by
  rw [← h.eq]; rfl
theorem SRel.rd {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem SRel.wr {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) : s.wr = s₀.wr := by rw [← h.eq]; rfl
theorem SRel.mxcsr {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) : s.mxcsr = s₀.mxcsr := by
  rw [← h.eq]; rfl
theorem SRel.flags {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) :
    s.cf = s₀.cf ∧ s.zf = s₀.zf ∧ s.sf = s₀.sf ∧ s.of = s₀.of := by
  rw [← h.eq]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem SRel.init (P : Par) (s₀ : State) : SRel P VSym.init s₀ s₀ :=
  ⟨fun r k _ => by simp only [VSym.init, T.eval, vreg_vi], rfl, rfl, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩

theorem vm_setVy {s₀ s : State} (h : vm s₀ s = s) (d : VReg) (v : BitVec 256) :
    vm s₀ (s.setVy d v) = s.setVy d v := by
  rw [← h]; cases d <;> rfl

theorem mem_setVy (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).mem = s.mem := by
  cases d <;> rfl

theorem SRel.set {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) {d : VReg} {t : T} {v : BitVec 256}
    (hv : ∀ k, k < 4 → qword256 v k = t.eval s₀ k) : SRel P (σ.set d t) s₀ (s.setVy d v) := by
  refine ⟨fun r k hk => ?_, vm_setVy h.eq d v, (mem_setVy s d v).trans h.mem, h.al, h.lo⟩
  rw [qv_setVy]
  simp only [VSym.set, Bool.cond_eq_ite, Nat.beq_eq, vi_inj]
  split
  · exact hv k hk
  · exact h.reg r k hk

/-- What a block may read and write: the working space is writable; the
other addresses it loads from are readable and apart from the working space;
and the table of constants holds `P.cst`. -/
structure Ctx (P : Par) (s₀ : State) : Prop where
  win : ∀ d, d + 32 ≤ P.win → InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 d) 32
  small : P.win < 2 ^ 62
  rd : ∀ b d, b ≠ .rdi → b ≠ P.cb → d + 32 ≤ P.lim b →
    InRegions (s₀.rd ++ s₀.wr) (s₀.gpr b + BitVec.ofNat 64 d) 32
  sep : ∀ b d, b ≠ .rdi → b ≠ P.cb → d + 32 ≤ P.lim b →
    ∀ z ∈ P.zs, Mem.Sep (s₀.gpr b + BitVec.ofNat 64 d) 32 (s₀.gpr .rdi + BitVec.ofNat 64 z.1) z.2
  crd : ∀ d, d + 32 ≤ 8 * P.cst.length → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr P.cb + BitVec.ofNat 64 d) 32
  csep : ∀ d, d + 32 ≤ 8 * P.cst.length →
    ∀ z ∈ P.zs, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 d) 32 (s₀.gpr .rdi + BitVec.ofNat 64 z.1) z.2
  cst : ∀ i, i < P.cst.length →
    s₀.mem.readW (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (P.cst.getD i 0)
  cb : P.cb ≠ .rdi

/-- A quadword of 32 bytes apart from the stores' part of the working space, after the stores. -/
theorem stores_sep {P : Par} {s₀ : State} {a : Addr}
    (hs : ∀ z ∈ P.zs, Mem.Sep a 32 (s₀.gpr .rdi + BitVec.ofNat 64 z.1) z.2) (hw : P.win < 2 ^ 62)
    {k : Nat} (hk : k < 4) :
    ∀ (st : List (Nat × T)), (∀ e ∈ st, e.1 % 32 = P.al ∧ e.1 + 32 ≤ P.win) → (∀ e ∈ st, inZ P.zs e.1 = true) →
      (stores s₀ st).readW (a + BitVec.ofNat 64 (8 * k)) 64 = s₀.mem.readW (a + BitVec.ofNat 64 (8 * k)) 64
  | [], _, _ => rfl
  | (e, t) :: st, he, hl => by
    have he0 := he (e, t) List.mem_cons_self
    obtain ⟨z, hz, hl0⟩ := inZ_ok (hl (e, t) List.mem_cons_self)
    simp only [stores]
    rw [Mem.readW_writeW_sep (w := 64) (w' := 256) ?_ (by decide)]
    · exact stores_sep hs hw hk st (fun x hx => he x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    · intro x hx hy
      simp only [Nat.reduceDiv] at hx hy
      refine hs z hz x ?_ ?_
      · simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat] at hx
        have := (x - a).isLt
        omega_using [hk, hx]
      · simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat] at hy ⊢
        have := (x - s₀.gpr .rdi).isLt
        omega_using [he0, hl0, hy]

/-- A quadword of 32 bytes of the working space, after the stores. -/
theorem stores_look {P : Par} {s₀ : State} (hw : P.win < 2 ^ 62) {o k : Nat} (ho : o % 32 = P.al)
    (ho2 : o + 32 ≤ P.win) (hk : k < 4) :
    ∀ (st : List (Nat × T)), (∀ e ∈ st, e.1 % 32 = P.al ∧ e.1 + 32 ≤ P.win) →
      (stores s₀ st).readW (s₀.gpr .rdi + BitVec.ofNat 64 (o + 8 * k)) 64 = (look st o).eval s₀ k
  | [], _ => rfl
  | (e, t) :: st, he => by
    have he0 := he (e, t) List.mem_cons_self
    simp only [stores, look, Bool.cond_eq_ite, Nat.beq_eq]
    split
    · rename_i heq
      subst heq
      have r1 := readW_writeW_inside (stores s₀ st) (s₀.gpr .rdi + BitVec.ofNat 64 e) (t.val s₀)
        (k := 8 * k) (n := 8) (by omega_using [hk]) (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1
      rw [r1, ← qword256_val s₀ t hk, qword256, show 64 * k = 8 * (8 * k) by omega_using []]
    · rename_i hne
      have r1 := readW_writeW_off (stores s₀ st) (s₀.gpr .rdi) (t.val s₀) (d := o + 8 * k) (e := e) (n := 8)
        (by omega_using [hw, ho2, hk]) (by simp only [Nat.reduceDiv]; omega) (by simp only [Nat.reduceDiv]; omega)
      rw [r1]
      exact stores_look hw ho ho2 hk st fun x hx => he x (List.mem_cons_of_mem _ hx)

theorem litOf_eval {P : Par} {s₀ : State} (hc : Ctx P s₀) {o : Nat} {t : T} (h : litOf P.cst o = some t)
    {k : Nat} (hk : k < 4) :
    s₀.mem.readW (s₀.gpr P.cb + BitVec.ofNat 64 (o + 8 * k)) 64 = t.eval s₀ k := by
  unfold litOf at h
  split at h
  case isFalse => cases h
  rename_i ho
  cases h
  have e := hc.cst (o / 8 + k) (by omega_using [hk, ho])
  rw [show 8 * (o / 8 + k) = o + 8 * k by omega_using [ho]] at e
  rw [e]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> rfl

/-- The 32 bytes of a memory operand are readable, and their quadwords are
its term's. -/
theorem src_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) {σ : VSym} {s : State} (h : SRel P σ s₀ s)
    {m : MemOp} {t : T} (e : σ.src P m = some t) :
    InRegions (s.rd ++ s.wr) (s.ea m) 32 ∧
      ∀ k, k < 4 → qword256 (s.mem.readW (s.ea m) 256) k = t.eval s₀ k := by
  obtain ⟨⟨b, o⟩, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  have ea : s.ea m = s₀.gpr b + BitVec.ofNat 64 o := by rw [baseOff_ok hbo, h.gpr]
  have hq (k : Nat) (hk : k < 4) : qword256 (s.mem.readW (s₀.gpr b + BitVec.ofNat 64 o) 256) k =
      s.mem.readW (s₀.gpr b + BitVec.ofNat 64 (o + 8 * k)) 64 := by
    have r1 := readW_extract s.mem (s₀.gpr b + BitVec.ofNat 64 o) (w := 256) (k := 8 * k) (n := 8) (by omega_using [hk])
    rw [qword256, show 64 * k = 8 * (8 * k) by omega_using [], r1, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h.rd, h.wr, ea]
  dsimp only at e
  split at e
  · rename_i hb
    subst hb
    split at e
    case isFalse => cases e
    rename_i ho
    cases e
    refine ⟨?_, fun k hk => ?_⟩
    · obtain ⟨r, hr, hcn⟩ := hc.win o ho.2
      exact ⟨r, List.mem_append_right _ hr, hcn⟩
    · rw [hq k hk, h.mem]
      exact stores_look hc.small ho.1 ho.2 hk σ.st h.al
  · rename_i hb
    split at e
    · rename_i hcb
      subst hcb
      have hlen : o + 32 ≤ 8 * P.cst.length := by
        unfold litOf at e
        split at e
        · rename_i ho; omega_using [ho]
        · cases e
      refine ⟨hc.crd o hlen, fun k hk => ?_⟩
      rw [hq k hk, h.mem, BitVec.ofNat_add, ← BitVec.add_assoc,
        stores_sep (hc.csep o hlen) hc.small hk σ.st h.al h.lo, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact litOf_eval hc e hk
    · rename_i hcb
      split at e
      case isFalse => cases e
      rename_i ho
      cases e
      refine ⟨hc.rd b o hb hcb ho, fun k hk => ?_⟩
      rw [hq k hk, h.mem, BitVec.ofNat_add, ← BitVec.add_assoc,
        stores_sep (hc.sep b o hb hcb ho) hc.small hk σ.st h.al h.lo, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl

/-- The quadwords of `partOf` are readable, and those of its term. -/
theorem part_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) {σ : VSym} {s : State} (h : SRel P σ s₀ s) {m : MemOp} {w : Nat} {x : T × Nat}
    (e : partOf P σ.st m w = some x) : x.2 + w ≤ 4 ∧ InRegions (s.rd ++ s.wr) (s.ea m) (8 * w) ∧
      ∀ i, i < w → s.mem.readW (s.ea m + BitVec.ofNat 64 (8 * i)) 64 = x.1.eval s₀ (x.2 + i) := by
  obtain ⟨⟨b, o⟩, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  generalize (o + 32 - P.al) % 32 / 8 = k at e
  generalize hq : o - 8 * k = q at e
  split at e
  case isFalse => cases e
  rename_i ho
  obtain ⟨rfl, o1, o2, o3, o4⟩ := ho
  cases e
  have ea : s.ea m = s₀.gpr .rdi + BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * k) := by
    rw [baseOff_ok hbo, h.gpr, BitVec.add_assoc, ← BitVec.ofNat_add, o2]
  refine ⟨o4, ?_, fun i hi => ?_⟩
  · rw [ea, h.rd, h.wr]
    obtain ⟨r, hr, hcn⟩ := hc.win q o3
    exact CallLay.inRegions_sub ⟨r, List.mem_append_right _ hr, hcn⟩ (by omega_using [o4]) (by decide)
  · rw [ea, h.mem, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact stores_look hc.small o1 o3 (by omega_using [o4, hi]) σ.st h.al

theorem sel_bc : ∀ k < 4, ∀ j < 4, sel4 (85 * k) j = k := by decide

theorem sel_lo2 : ∀ k < 3, ∀ j < 2, sel4 (k + 4 * (k + 1)) j = k + j := by decide

theorem m64 (x : BitVec 64) : x &&& BitVec.ofNat 64 (2 ^ 64 - 1) = x := by
  rw [show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

theorem m0 (x : BitVec 64) : x &&& BitVec.ofNat 64 (2 ^ 0 - 1) = 0 := BitVec.and_zero

/-- A quadword in the low half of a register, and zeros. -/
theorem lo_ok {s₀ : State} {t : T} {x : BitVec 128} {b : Nat} (hb : b = 0 ∧ qword x 1 = 0 ∨ b = 64 ∧ qword x 1 = t.eval s₀ 1)
    (h0 : qword x 0 = t.eval s₀ 0) : ∀ k, k < 4 → qword256 ((0 : BitVec 128) ++ x) k = (T.mask t 64 b 0 0).eval s₀ k := fun k hk => by
  rw [qword256_eq]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, lane_app0, lane_app1, T.eval, pick4]
  · rw [m64, h0]
  · rcases hb with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [m0, e]
    · rw [m64, e]
  · rw [m0]; rfl
  · rw [m0]; rfl

theorem setV_lo128 (s : State) (d : XReg) (x y : BitVec 128) : s.setV .l128 d x y = s.setVy (.lo d) ((0 : BitVec 128) ++ x) := by
  simp only [State.setVy, lane_app0, lane_app1]; rfl

theorem lanes_bc {y : BitVec 128} {q : BitVec 64} (h0 : qword y 0 = q) (h1 : qword y 1 = q) {k : Nat} (hk : k < 4) : qword256 (y ++ y) k = q := by
  rw [qword256_eq]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, lane_app0, lane_app1, h0, h1]

theorem cat_bc (q : BitVec 64) {k : Nat} (hk : k < 4) : qword256 (q ++ q ++ q ++ q) k = q := by
  rw [qword256_cat _ _ _ _ hk]; simp only [ite_self]

/-- A quadword of memory in all lanes. -/
theorem bc_ok {s₀ : State} {m : Mem} {a : Addr} {x : T × Nat} (hk : x.2 + 1 ≤ 4)
    (h : ∀ i, i < 1 → m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = x.1.eval s₀ (x.2 + i)) {k : Nat} (hk' : k < 4) :
    m.readW a 64 = (bcT x).eval s₀ k := by
  have q := h 0 (by decide)
  rw [BitVec.add_zero] at q
  exact q.trans (congrArg (x.1.eval s₀) (sel_bc x.2 hk k hk').symm)

/-- A store of 16 bytes is one of 32, whose last 16 were there. -/
theorem writeW_lo (m : Mem) (a : Addr) (v : BitVec 128) (w : BitVec 256) (h0 : ∀ k, k < 2 → qword256 w k = qword v k)
    (h1 : ∀ k, 2 ≤ k → k < 4 → qword256 w k = m.readW (a + BitVec.ofNat 64 (8 * k)) 64) : m.writeW a v = m.writeW a w := by
  funext x
  obtain ⟨d, hd, e⟩ : ∃ d, d < 2 ^ 64 ∧ x = a + BitVec.ofNat 64 d :=
    ⟨(x - a).toNat, (x - a).isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have off : (x - a).toNat = d := by rw [e, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have byte (hd : d < 32) : w.extractLsb' (8 * d) 8 = (qword256 w (d / 8)).extractLsb' (8 * (d % 8)) 8 := by
    rw [qword256, extract_extract _ _ _ _ _ (by omega)]; exact congrArg (w.extractLsb' · 8) (by omega)
  by_cases h16 : d < 16
  · rw [e, writeW_byte _ _ _ (by omega_using [h16]) (by decide), writeW_byte _ _ _ (by omega_using [h16]) (by decide), byte (by omega), h0 _ (by omega), qword,
      extract_extract _ _ _ _ _ (by omega)]
    exact congrArg (v.extractLsb' · 8) (by omega)
  · rw [writeW_byte_off _ _ _ _ (by omega)]
    by_cases h32 : d < 32
    · rw [e, writeW_byte _ _ _ (by omega_using [h32]) (by decide), byte h32, h1 _ (by omega) (by omega), byte_readW _ _ (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (d / 8) + d % 8 = d by omega]
    · rw [writeW_byte_off _ _ _ _ (by omega)]

theorem maskBits_ok {w j : Nat} (h : maskBits w = some j) : w = 2 ^ j - 1 := by
  have := List.find?_some h
  simp only [beq_iff_eq] at this
  exact this.symm

theorem laneBit_ok {w x : Nat} (h : laneBit w = some x) :
    (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 2 ^ 64 - 1) := by
  unfold laneBit at h
  split at h
  · cases h; exact Or.inl ⟨rfl, by assumption⟩
  · split at h
    · cases h; exact Or.inr ⟨rfl, by assumption⟩
    · cases h

/-- `vpternlogq` with `0xD8`: `b` where `c` is set, else `a`. -/
theorem ternlogD8 (a b c : BitVec 128) : ternlog a b c 0xD8 = (c &&& b) ||| (~~~c &&& a) := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0xD8 : BitVec 8).getLsbD 0 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 1 = false from rfl, show (0xD8 : BitVec 8).getLsbD 2 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 3 = true from rfl, show (0xD8 : BitVec 8).getLsbD 4 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 5 = false from rfl, show (0xD8 : BitVec 8).getLsbD 6 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd,
    Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

theorem qword_not (x : BitVec 128) {i : Nat} (hi : i < 2) : qword (~~~x) i = ~~~qword x i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [qword, hj, show 64 * i + j < 128 by omega_using [hi, hj]]

theorem qword_or' (x y : BitVec 128) (i : Nat) : qword (x ||| y) i = qword x i ||| qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [qword, hj]

theorem qword256_ternD8 (dv av bv : BitVec 256) {k : Nat} (hk : k < 4) :
    qword256 (ternlog (lane256 dv 1) (lane256 av 1) (lane256 bv 1) 0xD8 ++
      ternlog (lane256 dv 0) (lane256 av 0) (lane256 bv 0) 0xD8) k =
      (qword256 bv k &&& qword256 av k) ||| (~~~qword256 bv k &&& qword256 dv k) := by
  rw [qword256_eq, ← qword_lane256 dv, ← qword_lane256 av, ← qword_lane256 bv]
  simp only [lane256]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, lane_app0, lane_app1, ternlogD8, qword_or',
      qword_and, qword_not _ (show (0 : Nat) < 2 by decide), qword_not _ (show (1 : Nat) < 2 by decide)]

theorem qword_sraq (x : BitVec 128) {n : BitVec 8} (hn : n.toNat < 64) {i : Nat} (hi : i < 2) :
    qword (sraQwords x n) i = (qword x i).sshiftRight n.toNat := by
  simp only [sraQwords, show min n.toNat 64 = n.toNat by omega_using [hn]]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem blend_sel {x : Nat} {w : Nat} (h : (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 2 ^ 64 - 1)) (a d : BitVec 64) :
    (BitVec.ofNat 64 w &&& a) ||| (~~~BitVec.ofNat 64 w &&& d) = if x = 1 then a else d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_and, BitVec.zero_or, BitVec.not_zero,
      BitVec.allOnes_and]
    rfl
  · have e : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 := by decide
    rw [e, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero]
    rfl

theorem bits4 {x y z u : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hu : u ≤ 1) {k : Nat} (hk : k < 4) :
    (x + 2 * y + 4 * z + 8 * u).testBit k = decide (pick4 x y z u k = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;>
    simp only [pick4, decide_eq_decide, Nat.reducePow, Nat.div_one] <;> omega_arith

theorem lit_shr (w n : Nat) : BitVec.ofNat 64 (w % 2 ^ 64 / 2 ^ n) = BitVec.ofNat 64 w >>> n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (by decide)))

theorem shrOf_eval (s₀ : State) (t : T) (n k : Nat) : (shrOf t n).eval s₀ k = t.eval s₀ k >>> n := by
  unfold shrOf
  split
  · rfl
  · simp only [T.eval, pick4]
    split <;> exact lit_shr _ n
  · rfl

theorem selOf_eval (s₀ : State) (c a b : T) {k : Nat} (hk : k < 4) :
    (selOf c a b).eval s₀ k = (c.eval s₀ k &&& b.eval s₀ k) ||| (~~~c.eval s₀ k &&& a.eval s₀ k) := by
  unfold selOf
  split
  · rename_i mm hm
    cases c with
    | lit w0 w1 w2 w3 =>
      simp only [blendOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
      obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := hm
      have bx := laneBit_ok hx; have by' := laneBit_ok hy; have bz := laneBit_ok hz; have bu := laneBit_ok hu
      have x1 : x ≤ 1 := by rcases bx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      have y1 : y ≤ 1 := by rcases by' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      have z1 : z ≤ 1 := by rcases bz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      have u1 : u ≤ 1 := by rcases bu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      simp only [T.eval]
      rw [bits4 x1 y1 z1 u1 hk]
      rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [pick4, decide_eq_true_eq]
      · exact (blend_sel bx _ _).symm
      · exact (blend_sel by' _ _).symm
      · exact (blend_sel bz _ _).symm
      · exact (blend_sel bu _ _).symm
    | _ => simp [blendOf] at hm
  · rfl

theorem setV_lo (s : State) (d : XReg) (x y : BitVec 128) : s.setV .l256 d x y = s.setVy (.lo d) (y ++ x) := by
  simp only [State.setVy, lane_app0, lane_app1]

theorem qv_lane (s : State) (r : XReg) {k : Nat} (hk : k < 4) : qword (s.lane r (k / 2)) (k % 2) = qv s (.lo r) k := by
  show _ = qword256 (s.ymmHi r ++ s.xmm r) k
  rw [qword256_eq]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv, Nat.reduceMul, lane_app0, lane_app1] <;> rfl

/-- A quadword of two lanes. -/
theorem qword256_two (f : Nat → BitVec 128) {k : Nat} (hk : k < 4) : qword256 (f 1 ++ f 0) k = qword (f (k / 2)) (k % 2) := by
  rw [qword256_eq]
  rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv, Nat.reduceMul, lane_app0, lane_app1]

theorem mask_eval {s₀ : State} {b : T} {j : Nat × Nat × Nat × Nat} (hj : maskOf b = some j) {k : Nat} (hk : k < 4) :
    b.eval s₀ k = BitVec.ofNat 64 (2 ^ pick4 j.1 j.2.1 j.2.2.1 j.2.2.2 k - 1) := by
  cases b with
  | lit w0 w1 w2 w3 =>
    simp only [maskOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj
    obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := hj
    simp only [T.eval]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [pick4]
    · rw [maskBits_ok hx]
    · rw [maskBits_ok hy]
    · rw [maskBits_ok hz]
    · rw [maskBits_ok hu]
  | _ => simp [maskOf] at hj

theorem pshufb_w_bytes (a : BitVec 128) :
    XBinOp.eval .pshufb a (0x8080090880808080#64 ++ 0x8080010080808080#64) =
      ofBytes fun j => if j % 8 = 4 then byte a (j - 4) else if j % 8 = 5 then byte a (j - 4) else 0 := by
  simp only [XBinOp.eval, ofBytes]
  rfl
theorem lsb48 : ∀ k < 8, ∀ r < 8, (0xFFFFFFFFFFFF#64).getLsbD (8 * k + r) = decide (k < 6) := by decide
/-- `pshufb` with this order shifts each quadword left by 32 bits and keeps the low 48. -/
theorem qword_pshufb_w (a : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (XBinOp.eval .pshufb a (0x8080090880808080#64 ++ 0x8080010080808080#64)) i = qword a i <<< 32 &&& 0xFFFFFFFFFFFF#64 := by
  rw [pshufb_w_bytes]
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  obtain ⟨k, r, hk, hr, rfl⟩ : ∃ k r, k < 8 ∧ r < 8 ∧ m = 8 * k + r := ⟨m / 8, m % 8, by omega, by omega, by omega⟩
  simp only [qword, BitVec.getLsbD_extractLsb', show 64 * i + (8 * k + r) = 8 * (8 * i + k) + r by omega, hm, decide_true, Bool.true_and]
  rw [getLsbD_ofBytes _ (by omega) hr, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, lsb48 k hk r hr,
    show (8 * i + k) % 8 = k by omega]
  by_cases h4 : k < 4
  · simp [show k ≠ 4 by omega, show k ≠ 5 by omega, show 8 * k + r < 32 by omega]
  · by_cases h6 : k < 6
    · have : (if k = 4 then byte a (8 * i + k - 4) else if k = 5 then byte a (8 * i + k - 4) else 0) = byte a (8 * i + (k - 4)) := by
        rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl <;> rfl
      rw [this]
      simp only [byte, BitVec.getLsbD_extractLsb', hr, h6, hm, decide_true, Bool.true_and, Bool.and_true,
        show ¬ 8 * k + r < 32 by omega, decide_false, Bool.not_false, show 8 * k + r - 32 < 64 by omega]
      exact congrArg _ (by omega)
    · simp [show k ≠ 4 by omega, show k ≠ 5 by omega, h6]

theorem qwords (v : BitVec 128) : v = qword v 1 ++ qword v 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp only [h, ↓reduceIte, decide_true, Nat.mul_zero, Nat.zero_add, Bool.true_and]
  · simp only [h, ite_false, decide_eq_true (show i - 64 < 64 by omega), Bool.true_and]
    exact congrArg _ (by omega)

theorem qword_lane (v : BitVec 256) (q : Nat) {j : Nat} (hj : j < 2) : qword (v.extractLsb' (128 * q) 128) j = qword256 v (2 * q + j) := by
  have h := qword_lane256 v (2 * q + j)
  rwa [show (2 * q + j) / 2 = q by omega, show (2 * q + j) % 2 = j by omega] at h

theorem shufOf_ok {s₀ : State} {a b t : T} (e : shufOf a b = some t) {x y : BitVec 128} {k i : Nat} (hi : i < 2) (hk : k < 4)
    (hx : qword x i = a.eval s₀ k) (h0 : qword y 0 = b.eval s₀ (2 * (k / 2))) (h1 : qword y 1 = b.eval s₀ (2 * (k / 2) + 1)) :
    qword (XBinOp.eval .pshufb x y) i = t.eval s₀ k := by
  cases b with
  | lit w0 w1 w2 w3 =>
    simp only [shufOf, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := e
    have hy : y = 0x8080090880808080#64 ++ 0x8080010080808080#64 := by
      rw [qwords y, h0, h1]
      rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> rfl
    rw [hy, qword_pshufb_w x hi, hx]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> rfl
  | _ => simp [shufOf] at e

/-- The quadwords of `binT`'s terms. -/
theorem binT_ok {s₀ : State} {op : VBinOp} {a b t : T} (e : binT op a b = some t) {x y : BitVec 128} {k i : Nat} (hi : i < 2) (hk : k < 4)
    (hx : qword x i = a.eval s₀ k) (hy : qword y i = b.eval s₀ k) : qword (op.sse.eval x y) i = t.eval s₀ k := by
  unfold binT at e
  split at e
  · cases e; simp only [VBinOp.sse, T.eval]; rw [qword_paddq _ _ hi, hx, hy]
  · cases e; simp only [VBinOp.sse, T.eval]; rw [qword_psubq _ _ hi, hx, hy]
  · cases e; simp only [VBinOp.sse, T.eval]; rw [qword_pmuludq _ _ hi, hx, hy]
  · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [VBinOp.sse, XBinOp.eval, T.eval]
    rw [qword_and, hx, hy, mask_eval hj hk]
  · cases e

theorem blendQ_ok {n m : Nat} (h : blendQ n = some m) (a b : BitVec 64) {k : Nat} (hk : k < 4) :
    pick2 a b (n.testBit (2 * k)) (n.testBit (2 * k + 1)) = if m.testBit k then b else a := by
  have h1 := List.find?_some h
  have h2 := List.mem_range.1 (List.mem_of_find?_eq_some h)
  simp only [beq_iff_eq] at h1
  subst h1
  have key : ∀ m < 16, ∀ k < 4, ∀ c < 2, ((if m.testBit 0 then 3 else 0) + (if m.testBit 1 then 12 else 0) + (if m.testBit 2 then 48 else 0) +
    (if m.testBit 3 then 192 else 0)).testBit (2 * k + c) = m.testBit k := by decide
  rw [key m h2 k hk 1 (by decide), show 2 * k = 2 * k + 0 from rfl, key m h2 k hk 0 (by decide)]
  have cat (x : BitVec 64) : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_append]
    by_cases h : j < 32
    · simp [h]
    · simp [h, show 32 + (j - 32) = j by omega, show j - 32 < 32 by omega]
  cases m.testBit k with
  | false => exact cat a
  | true => exact cat b

theorem qword_psrldq (x : BitVec 128) : qword (XShiftOp.eval .psrldq x 8) 0 = qword x 1 ∧ qword (XShiftOp.eval .psrldq x 8) 1 = 0 := by
  rw [show XShiftOp.eval .psrldq x 8 = x >>> 64 from rfl]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, Nat.zero_add, Nat.mul_zero, Nat.mul_one, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_of_ge _ _ (by omega)]; exact BitVec.getLsbD_zero.symm

theorem qword_shuf78 (x : BitVec 128) {i : Nat} (hi : i < 2) : qword (shufDwords x 78) i = qword x (1 - i) := by
  have e : shufDwords x 78 = ofDwords (dword x 2) (dword x 3) (dword x 0) (dword x 1) := by simp only [shufDwords]; rfl
  rw [e, VG.Proof.Poly1305.X86_64.Avx2.qword_ofDwords _ _ _ _ hi, VG.Proof.Poly1305.X86_64.Avx2.qword_eq]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

theorem cntBit_ok {w : Nat} {x : Nat × Nat} (h : cntBit w = some x) :
    (x = (0, 64) ∧ w = 0) ∨ (x = (1, 64) ∧ w = 1) ∨ (x = (0, 0) ∧ 64 ≤ w ∧ w < 2 ^ 64) := by
  unfold cntBit at h
  repeat' split at h
  all_goals cases h
  · exact .inl ⟨rfl, by assumption⟩
  · exact .inr (.inl ⟨rfl, by assumption⟩)
  · exact .inr (.inr ⟨rfl, by assumption⟩)

theorem shl_cnt {w : Nat} {x : Nat × Nat} (h : cntBit w = some x) (a : BitVec 64) :
    (if x.1 = 1 then a <<< 1 else a) &&& BitVec.ofNat 64 (2 ^ x.2 - 1) =
      let n := (BitVec.ofNat 64 w).toNat; if n < 64 then a <<< n else 0 := by
  rcases cntBit_ok h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
  · exact (m64 _).trans (BitVec.shiftLeft_zero a).symm
  · exact m64 _
  · refine (m0 _).trans (Eq.symm ?_)
    dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, ite_eq_right (Nat.not_lt.2 h1)]

theorem shlvOf_ok {s₀ : State} {a b t : T} (e : shlvOf a b = some t) {k : Nat} (hk : k < 4) :
    t.eval s₀ k = let n := (b.eval s₀ k).toNat; if n < 64 then a.eval s₀ k <<< n else 0 := by
  cases b with
  | lit c0 c1 c2 c3 =>
    simp only [shlvOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := e
    have b1 {w : Nat} {x : Nat × Nat} (h : cntBit w = some x) : x.1 ≤ 1 := by
      rcases cntBit_ok h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    simp only [T.eval]
    rw [bits4 (b1 hx) (b1 hy) (b1 hz) (b1 hu) hk]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [pick4, decide_eq_true_eq]
    · exact shl_cnt hx _
    · exact shl_cnt hy _
    · exact shl_cnt hz _
    · exact shl_cnt hu _
  | _ => cases e

theorem qword_sllvq (a b : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (VVarOp.eval .vpsllvq a b) i = let n := (qword b i).toNat; if n < 64 then qword a i <<< n else 0 := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

theorem vop_ok {P : Par} {s₀ : State} {σ σ' : VSym} {s : State} (h : SRel P σ s₀ s) {o : VOp} (e : σ.vop o = some σ') :
    SRel P σ' s₀ (o.exec s) := by
  have hR : ∀ a k, k < 4 → qword (s.lane a (k / 2)) (k % 2) = (σ.get (.lo a)).eval s₀ k := fun a k hk => (qv_lane s a hk).trans (h.reg _ k hk)
  unfold VSym.vop at e
  split at e
  · rename_i d a b
    split at e
    case isFalse => cases e
    rename_i hab
    cases e
    subst hab
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => VBinOp.sse .vpxor |>.eval (s.lane a i) (s.lane a i)) hk]
    simp only [VBinOp.sse, XBinOp.eval, BitVec.xor_self]
    rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp [qword, T.eval, pick4]
  · rename_i op d a b _
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => op.sse.eval (s.lane a i) (s.lane b i)) hk]
    exact binT_ok ht (mod2_lt k) hk (hR a k hk) (hR b k hk)
  · rename_i op d a b
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [VOp.exec]
    rw [setV_lo128]
    exact h.set (lo_ok (.inr ⟨rfl, binT_ok ht (by decide) (by decide) (hR a 1 (by decide)) (hR b 1 (by decide))⟩)
      (binT_ok ht (by decide) (by decide) (hR a 0 (by decide)) (hR b 0 (by decide))))
  · rename_i d a n
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    subst hn
    simp only [VOp.exec]
    rw [setV_lo128]
    exact h.set (lo_ok (.inl ⟨rfl, (qword_psrldq _).2⟩) ((qword_psrldq _).1.trans (hR a 1 (by decide))))
  · rename_i d a o
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    subst hn
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => shufDwords (s.lane a i) 78) hk, qword_shuf78 _ (mod2_lt k)]
    have q := hR a (sel4 177 k) (sel4_lt _ _)
    rw [((by decide : ∀ k < 4, sel4 177 k / 2 = k / 2 ∧ sel4 177 k % 2 = 1 - k % 2) k hk).1,
      ((by decide : ∀ k < 4, sel4 177 k / 2 = k / 2 ∧ sel4 177 k % 2 = 1 - k % 2) k hk).2] at q
    exact q
  · rename_i d a b
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => VVarOp.eval .vpsllvq (s.lane a i) (s.lane b i)) hk, qword_sllvq _ _ (mod2_lt k), hR a k hk, hR b k hk,
      shlvOf_ok ht hk]
  · rename_i d a n
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => XShiftOp.eval .psrlq (s.lane a i) n) hk, qword_psrlq _ hn (mod2_lt k), shrOf_eval, hR a k hk]
  · rename_i d a n
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => XShiftOp.eval .psllq (s.lane a i) n) hk, qword_psllq _ hn (mod2_lt k), hR a k hk]; rfl
  · rename_i d a o
    cases e
    refine h.set (d := .lo d) (v := permQwords (s.ymm a) o) fun k hk => ?_
    rw [qword256_perm _ _ hk]
    exact h.reg (.lo a) _ (sel4_lt _ _)
  · rename_i d a b n
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have q := fun k hk => qw_vpblendd s d a b d n (k := k) hk
    simp only [VOp.exec] at q ⊢
    rw [setV_lo] at q ⊢
    refine h.set fun k hk => ?_
    have q := q k hk
    simp only [ite_true] at q
    rw [blendQ_ok hm _ _ hk] at q
    have e1 (r : XReg) (t : State) : qw t r k = qv t (.lo r) k := by
      rw [← qw_lane]; exact qv_lane t r hk
    rw [e1, e1, e1, qv_setVy, ite_eq_left rfl, h.reg _ k hk, h.reg _ k hk] at q
    exact q.trans (blendT_eval s₀ _ _ m hk).symm
  · rename_i d a
    cases e
    simp only [VOp.exec]
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [qword256_two (fun i => s.lane a i) hk, hR a k hk]
  · cases e

theorem store128_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) {σ σ' : VSym} {s : State} (h : SRel P σ s₀ s) {m : MemOp} {r : XReg}
    (e : ((baseOff m).bind fun bo => if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then
      some { σ with st := (bo.2, .blend (look σ.st bo.2) (σ.get (.lo r)) 3) :: σ.st } else none) = some σ') :
    ∃ s', s.store128 (s.ea m) (s.xmm r) = some s' ∧ SRel P σ' s₀ s' := by
  obtain ⟨⟨b, o⟩, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  case isFalse => cases e
  rename_i ho
  obtain ⟨rfl, ho1, ho2, ho3⟩ := ho
  cases e
  have ea : s.ea m = s₀.gpr .rdi + BitVec.ofNat 64 o := by rw [baseOff_ok hbo, h.gpr]
  have hin : InRegions s.wr (s₀.gpr .rdi + BitVec.ofNat 64 o) 16 := by
    rw [h.wr]; have := CallLay.inRegions_sub (off := 0) (l := 16) (hc.win o ho2) (by decide) (by decide); rwa [BitVec.add_zero] at this
  refine ⟨{ s with mem := s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 o) (s.xmm r) },
    by simp only [ea, State.store128, hin, ite_true], fun r' k hk => h.reg r' k hk, by rw [← h.eq]; rfl, ?_, ?_, ?_⟩
  · simp only [stores]
    rw [← h.mem]
    refine writeW_lo _ _ _ _ (fun k hk => ?_) fun k h2 hk => ?_
    · rw [qword256_val _ _ (by omega)]
      have q := h.reg (.lo r) k (by omega)
      rw [← qv_lane s r (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk] at q
      exact (ite_eq_left ((by decide : ∀ k < 2, Nat.testBit 3 k = true) k hk)).trans q.symm
    · rw [qword256_val _ _ hk, BitVec.add_assoc, ← BitVec.ofNat_add, h.mem, stores_look hc.small ho1 ho2 hk σ.st h.al]
      exact ite_eq_right ((by decide : ∀ k < 4, 2 ≤ k → ¬ Nat.testBit 3 k = true) k hk h2)
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨ho1, ho2⟩
    · exact h.al x hx
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ho3
    · exact h.lo x hx

theorem store_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) {σ σ' : VSym} {s : State} (h : SRel P σ s₀ s) {m : MemOp} {r : VReg}
    (e : ((baseOff m).bind fun bo => if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then
      some { σ with st := (bo.2, σ.get r) :: σ.st } else none) = some σ') : ∃ s', s.store256 (s.ea m) (s.vy r) = some s' ∧ SRel P σ' s₀ s' := by
  obtain ⟨⟨b, o⟩, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  case isFalse => cases e
  rename_i ho
  obtain ⟨hb, ho1, ho2, ho3⟩ := ho
  subst hb
  cases e
  have ea : s.ea m = s₀.gpr .rdi + BitVec.ofNat 64 o := by rw [baseOff_ok hbo, h.gpr]
  have hin : InRegions s.wr (s₀.gpr .rdi + BitVec.ofNat 64 o) 32 := by rw [h.wr]; exact hc.win o ho2
  refine ⟨{ s with mem := s.mem.writeW (s₀.gpr .rdi + BitVec.ofNat 64 o) (s.vy r) },
    by simp only [ea, State.store256, hin, ite_true], ?_⟩
  refine ⟨fun r' k hk => h.reg r' k hk, ?_, ?_, ?_, ?_⟩
  · rw [← h.eq]; rfl
  · simp only [stores]
    rw [← h.mem]
    congr 1
    refine VG.Proof.X25519.X86_64.Ifma.eq_of_qword256 fun k hk => ?_
    rw [qword256_val _ _ hk]; exact h.reg r k hk
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨ho1, ho2⟩
    · exact h.al x hx
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ho3
    · exact h.lo x hx

theorem sstep_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) {σ σ' : VSym} {s : State}
    (h : SRel P σ s₀ s) {i : Instr} (e : σ.step P i = some σ') :
    ∃ s', exec i s = some s' ∧ SRel P σ' s₀ s' := by
  have hR : ∀ a k, k < 4 → (σ.get a).eval s₀ k = qv s a k := fun a k hk => (h.reg a k hk).symm
  unfold VSym.step at e
  split at e
  · rename_i o
    refine ⟨o.exec s, rfl, ?_⟩
    unfold VSym.eop at e
    split at e
    · rename_i d a b
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_lanes _ _ _ hk]
      simp only [EBinOp.sse, T.eval]
      rw [qword_paddq _ _ (mod2_lt k), qword_lane256, qword_lane256, hR a k hk, hR b k hk]; rfl
    · rename_i d a b
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_lanes _ _ _ hk]
      simp only [EBinOp.sse, T.eval]
      rw [qword_psubq _ _ (mod2_lt k), qword_lane256, qword_lane256, hR a k hk, hR b k hk]; rfl
    · rename_i d a b
      split at e
      · rename_i hab
        cases e
        subst hab
        refine h.set fun k hk => ?_
        rw [qword256_lanes _ _ _ hk]
        rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;>
          simp [EBinOp.sse, XBinOp.eval, qword, T.eval, pick4]
      · cases e
    · rename_i d a b
      obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_lanes _ _ _ hk]
      simp only [EBinOp.sse, XBinOp.eval, T.eval]
      rw [qword_and, qword_lane256, qword_lane256, hR a k hk]
      show qv s a k &&& qv s b k = _
      rw [← hR b k hk]
      congr 1
      generalize σ.get b = tb at hj ⊢
      cases tb with
      | lit w0 w1 w2 w3 =>
        simp only [maskOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj
        obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := hj
        simp only [T.eval]
        rcases VG.X86_64.cases4 hk with rfl | rfl | rfl | rfl <;> simp only [pick4]
        · rw [maskBits_ok hx]
        · rw [maskBits_ok hy]
        · rw [maskBits_ok hz]
        · rw [maskBits_ok hu]
      | _ => simp [maskOf] at hj
    · rename_i d a b
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_lanes _ _ _ hk]
      refine shufOf_ok ht (mod2_lt k) hk ?_ ?_ ?_
      · rw [qword_lane256, hR a k hk]; rfl
      · exact (qword_lane (s.vy b) (k / 2) (j := 0) (by decide)).trans (hR b _ (by omega)).symm
      · exact (qword_lane (s.vy b) (k / 2) (j := 1) (by decide)).trans (hR b _ (by omega)).symm
    · rename_i d a n
      split at e
      · rename_i hn
        cases e
        refine h.set fun k hk => ?_
        rw [qword256_lanes _ _ _ hk]
        simp only [ZShiftOp.sse]
        rw [qword_psrlq _ hn (mod2_lt k), qword_lane256, shrOf_eval, hR a k hk]; rfl
      · cases e
    · rename_i d a n
      split at e
      · rename_i hn
        cases e
        refine h.set fun k hk => ?_
        rw [qword256_lanes _ _ _ hk]
        simp only [ZShiftOp.sse, T.eval]
        rw [qword_psllq _ hn (mod2_lt k), qword_lane256, hR a k hk]; rfl
      · cases e
    · rename_i d a n
      split at e
      · rename_i hn
        cases e
        refine h.set fun k hk => ?_
        rw [qword256_lanes _ _ _ hk]
        simp only [T.eval]
        rw [qword_sraq _ hn (mod2_lt k), qword_lane256, hR a k hk]; rfl
      · cases e
    · rename_i d a o
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_perm _ _ hk]
      simp only [T.eval]
      rw [hR a _ (sel4_lt _ _)]; rfl
    · rename_i d a b n
      split at e
      · rename_i hn
        cases e
        subst hn
        refine h.set fun k hk => ?_
        rw [qword256_ternD8 _ _ _ hk, selOf_eval s₀ _ _ _ hk]
        rw [← qv, ← qv, ← qv, ← hR d k hk, ← hR a k hk, ← hR b k hk]
      · cases e
    · rename_i d a
      cases e
      refine h.set fun k hk => ?_
      rw [← qv, hR a k hk]
    · rename_i hh d a b
      cases e
      refine h.set fun k hk => ?_
      rw [qword256_madd _ _ _ _ hk]
      simp only [T.eval]
      rw [← qv, ← qv, ← qv, hR d k hk, hR a k hk, hR b k hk]
    · cases e
  · rename_i d m
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hin, hq⟩ := src_ok hc h ht
    refine ⟨s.setVy d (s.mem.readW (s.ea m) 256),
      by simp only [exec, State.load256, hin, ite_true, Option.map_some], ?_⟩
    exact h.set hq
  · rename_i hh d a m
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hin, hq⟩ := src_ok hc h ht
    let v := s.mem.readW (s.ea m) 256
    refine ⟨s.setVy d (madd52 hh (lane256 (s.vy d) 1) (lane256 (s.vy a) 1) (lane256 v 1) ++
      madd52 hh (lane256 (s.vy d) 0) (lane256 (s.vy a) 0) (lane256 v 0)),
      by simp only [exec, State.load256, hin, ite_true, Option.map_some, v], ?_⟩
    refine h.set fun k hk => ?_
    rw [qword256_madd _ _ _ _ hk]
    simp only [T.eval]
    rw [← qv, ← qv, hR d k hk, hR a k hk, hq k hk]
  · obtain ⟨s', e1, e2⟩ := store_ok hc h e
    exact ⟨s', e1, e2⟩
  · exact ⟨_, rfl, vop_ok h e⟩
  · rename_i op d a m
    obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hin, hq⟩ := src_ok hc h ht
    refine ⟨s.setV .l256 d (op.sse.eval (s.lane a 0) ((s.mem.readW (s.ea m) 256).extractLsb' 0 128))
      (op.sse.eval (s.lane a 1) ((s.mem.readW (s.ea m) 256).extractLsb' 128 128)),
      by simp only [exec, State.load256, hin, ite_true, Option.map_some], ?_⟩
    generalize s.mem.readW (s.ea m) 256 = v at hq ⊢
    rw [setV_lo]
    refine h.set fun k hk => ?_
    rw [show ((0 : Nat)) = 128 * 0 from rfl, qword256_two (fun i => op.sse.eval (s.lane a i) (v.extractLsb' (128 * i) 128)) hk]
    exact binT_ok hu (mod2_lt k) hk ((qv_lane s a hk).trans (h.reg _ k hk)) ((qword_lane256 v k).trans (hq k hk))
  · rename_i d m
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hin, hq⟩ := src_ok hc h ht
    refine ⟨s.setVy (.lo d) (s.mem.readW (s.ea m) 256),
      by simp only [exec, State.load256, hin, ite_true, Option.map_some]; rfl, ?_⟩
    exact h.set hq
  · obtain ⟨s', e1, e2⟩ := store_ok hc h e
    exact ⟨s', e1, e2⟩
  · rename_i d m
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hk, hin, hq⟩ := part_ok hc h hx
    refine ⟨_, by simp only [exec, State.load64, show InRegions (s.rd ++ s.wr) (s.ea m) 8 from hin, ite_true, Option.map_some]; rfl, ?_⟩
    exact h.set fun k hk' => (cat_bc _ hk').trans (bc_ok hk hq hk')
  · rename_i d m
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hk, hin, hq⟩ := part_ok hc h hx
    refine ⟨_, by simp only [exec, State.load64, show InRegions (s.rd ++ s.wr) (s.ea m) 8 from hin, ite_true, Option.map_some]; rfl, ?_⟩
    rw [setV_lo]
    exact h.set fun k hk' => (lanes_bc (qword_app0 _ _) (qword_app1 _ _) hk').trans (bc_ok hk hq hk')
  · rename_i d m
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hk, hin, hq⟩ := part_ok hc h hx
    refine ⟨_, by simp only [exec, State.load64, show InRegions (s.rd ++ s.wr) (s.ea m) 8 from hin, ite_true, Option.map_some]; rfl, ?_⟩
    rw [setV_lo128]
    have q := hq 0 (by decide)
    rw [BitVec.add_zero] at q
    refine h.set (lo_ok (.inl ⟨rfl, qword_app1 _ _⟩) ((qword_app0 _ _).trans (q.trans ?_)))
    exact congrArg (x.1.eval s₀) ((by decide : ∀ k < 4, k + 0 = sel4 k 0) x.2 hk)
  · rename_i d m
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨hk, hin, hq⟩ := part_ok hc h hx
    refine ⟨_, by simp only [exec, State.load128, show InRegions (s.rd ++ s.wr) (s.ea m) 16 from hin, ite_true, Option.map_some]; rfl, ?_⟩
    rw [setV_lo128]
    have q (i : Nat) (hi : i < 2) : qword (s.mem.readW (s.ea m) 128) i = (x.1.perm (x.2 + 4 * (x.2 + 1))).eval s₀ i := by
      have r1 := readW_extract s.mem (s.ea m) (w := 128) (k := 8 * i) (n := 8) (by omega_using [hi])
      rw [qword, show 64 * i = 8 * (8 * i) by omega_using [], r1]
      exact (hq i hi).trans (congrArg (x.1.eval s₀) (sel_lo2 x.2 (by omega_using [hk]) i hi).symm)
    exact h.set (lo_ok (.inr ⟨rfl, q 1 (by decide)⟩) (q 0 (by decide)))
  · obtain ⟨s', e1, e2⟩ := store128_ok hc h e
    exact ⟨s', e1, e2⟩
  · cases e

/-- A block of instructions. -/
theorem srun_ok {P : Par} {s₀ : State} (hc : Ctx P s₀) :
    ∀ (is : List Instr) {σ σ' : VSym} {s : State}, SRel P σ s₀ s → σ.run P is = some σ' →
      WP isa (.block is) s (SRel P σ' s₀)
  | [], _, _, _, h, e => by cases e; exact WP.block_nil h
  | i :: is, _, _, _, h, e => by
    simp only [VSym.run, Option.bind_eq_some_iff] at e
    obtain ⟨σ₁, e₁, e₂⟩ := e
    obtain ⟨s₁, hx, h₁⟩ := sstep_ok hc h e₁
    exact WP.block_cons_iff.2 ⟨s₁, hx, srun_ok hc is h₁ e₂⟩

end VG.Proof.P256.X86_64.Ifma
