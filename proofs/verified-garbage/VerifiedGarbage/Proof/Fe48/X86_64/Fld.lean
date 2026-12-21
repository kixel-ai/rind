module

public import VerifiedGarbage.Proof.P256.X86_64.Ifma.TermInt
public import VerifiedGarbage.Proof.Framework.SymRun
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.Block

-- separate module: the field arithmetic in these limbs, for any prime

/-!
# Field elements in 48-bit limbs on x86-64 with AVX512_IFMA or AVX2: what a block computes modulo a prime

The carries, products and reductions of the vectors' field arithmetic are
straight-line code that does the same in each lane. `run` follows such a
block over the registers' terms (`VSym`), keeping with each an interval and
a linear form modulo `M` (`LF`) in the limbs the block starts from, the
products of two of them, the high halves of these and the parts that shifts
and masks split off a term. What a mask keeps and a shift gives are the same
term's, which its number (`AV.id`) says. `run_ok`: the forms are right, so
that what the outputs stand for is checked by comparing linear forms
(`chk`), which the kernel evaluates.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.AmmSym (baseOff)
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)

/-! ## Linear forms -/

/-- The sum of coefficients times the values of their keys, in the order of the keys. -/
abbrev LF := List (Nat × Nat)

def ev (v : Nat → Int) : LF → Int
  | [] => 0
  | (k, c) :: l => c * v k + ev v l

/-- `a + b`. -/
noncomputable def LF.add (a : LF) : LF → LF :=
  List.rec (motive := fun _ => LF → LF) (fun b => b) (fun x a ih b =>
    List.rec (motive := fun _ => LF) (x :: a) (fun y b' ihb =>
      bif Nat.blt x.1 y.1 then x :: ih (y :: b')
      else bif Nat.beq x.1 y.1 then (x.1, Nat.add x.2 y.2) :: ih b'
      else y :: ihb) b) a

noncomputable def LF.smul (n : Nat) (a : LF) : LF := List.rec (motive := fun _ => LF) [] (fun x _ ih => (x.1, Nat.mul n x.2) :: ih) a

theorem ev_add (v : Nat → Int) : ∀ a b : LF, ev v (LF.add a b) = ev v a + ev v b
  | [], b => by show ev v b = 0 + ev v b; omega
  | x :: a, b => by
    induction b with
    | nil => show ev v (x :: a) = ev v (x :: a) + 0; omega
    | cons y b ih =>
      have e : LF.add (x :: a) (y :: b) =
          bif Nat.blt x.1 y.1 then x :: LF.add a (y :: b)
          else bif Nat.beq x.1 y.1 then (x.1, Nat.add x.2 y.2) :: LF.add a b
          else y :: LF.add (x :: a) b := rfl
      rw [e]
      cases h1 : Nat.blt x.1 y.1 with
      | true =>
        show x.2 * v x.1 + ev v (LF.add a (y :: b)) = (x.2 * v x.1 + ev v a) + ev v (y :: b)
        rw [ev_add v a (y :: b)]; omega
      | false =>
        cases h2 : Nat.beq x.1 y.1 with
        | true =>
          have h2 : x.1 = y.1 := Nat.beq_eq.mp h2
          show ((x.2 + y.2 : Nat) : Int) * v x.1 + ev v (LF.add a b) = (x.2 * v x.1 + ev v a) + (y.2 * v y.1 + ev v b)
          rw [ev_add v a b, h2, Int.natCast_add, Int.add_mul]; omega
        | false =>
          show y.2 * v y.1 + ev v (LF.add (x :: a) b) = ev v (x :: a) + (y.2 * v y.1 + ev v b)
          rw [ih]; omega

theorem ev_smul (v : Nat → Int) (n : Nat) : ∀ a : LF, ev v (LF.smul n a) = n * ev v a
  | [] => by show (0 : Int) = n * 0; omega
  | x :: a => by
    show ((n * x.2 : Nat) : Int) * v x.1 + ev v (LF.smul n a) = n * (x.2 * v x.1 + ev v a)
    rw [ev_smul v n a, Int.natCast_mul, Int.mul_add, Int.mul_assoc]

/-! ## Keys -/

def kIn (i : Nat) : Nat := 1 + i
def kPr (i j : Nat) : Nat := 64 + (32 * i + j)
def kHi (c i j : Nat) : Nat := 2048 * c + (32 * i + j)
def kQ (id n : Nat) : Nat := 65536 + 2 * (64 * id + n)
def kM (i j : Nat) : Nat := 65537 + 2 * (4096 * i + j)

/-- What a key stands for: one; a limb `x i`; the product of two; the high half of `c` times that; the number
`V id` divided by a power of two; and the product of two of these. -/
def val (x V : Nat → Int) (k : Nat) : Int :=
  if k = 0 then 1
  else if k < 64 then x (k - 1)
  else if k < 2048 then x ((k - 64) / 32) * x ((k - 64) % 32)
  else if k < 65536 then (k / 2048 : Nat) * (x (k % 2048 / 32) * x (k % 32)) / 2 ^ 52
  else if k % 2 = 0 then V ((k - 65536) / 2 / 64) / 2 ^ ((k - 65536) / 2 % 64)
  else V ((k - 65537) / 2 / 4096) * V ((k - 65537) / 2 % 4096)

theorem val_in {x V : Nat → Int} {i : Nat} (h : i < 32) : val x V (kIn i) = x i := by
  unfold val kIn
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_pr {x V : Nat → Int} {i j : Nat} (hi : i < 32) (hj : j < 32) : val x V (kPr i j) = x i * x j := by
  unfold val kPr
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]

theorem val_hi {x V : Nat → Int} {c i j : Nat} (hi : i < 32) (hj : j < 32) (h0 : 0 < c) (hc : c < 32) :
    val x V (kHi c i j) = c * (x i * x j) / 2 ^ 52 := by
  unfold val kHi
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (2048 * c + (32 * i + j)) / 2048 = c by omega, show (2048 * c + (32 * i + j)) % 2048 / 32 = i by omega,
    show (2048 * c + (32 * i + j)) % 32 = j by omega]

theorem val_q {x V : Nat → Int} {id n : Nat} (hn : n < 64) : val x V (kQ id n) = V id / 2 ^ n := by
  unfold val kQ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, show 2 * (64 * id + n) / 2 / 64 = id by omega, show 2 * (64 * id + n) / 2 % 64 = n by omega]

theorem val_m {x V : Nat → Int} {i j : Nat} (hj : j < 4096) : val x V (kM i j) = V i * V j := by
  unfold val kM
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left, show 2 * (4096 * i + j) / 2 / 4096 = i by omega, show 2 * (4096 * i + j) / 2 % 4096 = j by omega]

/-! ## The run -/

/-- A register's term, the same in each lane; its number, or that of the one it is `2 ^ sh` times; its linear form;
its bounds (`T.ivN`); and `c` and `i` where it is `c` times the limb `i`, else `0` and, where it is the number `id`
divided by `2 ^ n`, times `2 ^ sh`, `64 (id + 1) + n`. -/
structure AV where
  t : T
  id : Nat
  sh : Nat
  lf : LF
  iv : Option (Nat × Nat)
  mc : Nat
  mi : Nat

/-- Constants: their bounds are known where they are the same in each lane. -/
def litA (id : Nat) : T → Option AV
  | .lit a b c d => if a = b ∧ a = c ∧ a = d then
      some ⟨.lit a b c d, id, 0, [(0, a)], some (Nat.add a ivO, Nat.add a ivO), 0, 0⟩
    else some ⟨.lit a b c d, id, 0, [(kQ id 0, 1)], none, 0, 0⟩
  | _ => none

/-- The value stored at the offset `o`. -/
def lookA : List (Nat × AV) → Nat → Option AV
  | [], _ => none
  | (e, v) :: st, o => bif Nat.beq e o then some v else lookA st o

/-- The value of a memory operand, which the block stored. -/
def srcS (P : Par) (st : List (Nat × AV)) (m : MemOp) : Option AV :=
  (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win then lookA st bo.2 else none

/-- The value of a memory operand, which is of the constants or which the block stored. -/
def srcA (P : Par) (id : Nat) (st : List (Nat × AV)) (m : MemOp) : Option AV :=
  (baseOff m).bind fun bo =>
    if bo.1 = .rdi then srcS P st m
    else if bo.1 = P.cb then (litOf P.cst bo.2).bind (litA id) else none

noncomputable def addA (id : Nat) (x y : AV) : AV :=
  ⟨.add x.t y.t, id, 0, LF.add x.lf y.lf, ivAdd x.iv y.iv,
    bif Nat.blt x.mi 64 then (bif Nat.beq x.mi y.mi then (bif Nat.beq x.mc 0 then 0 else bif Nat.beq y.mc 0 then 0 else Nat.add x.mc y.mc) else 0) else 0, bif Nat.blt x.mi 64 then x.mi else 0⟩

noncomputable def subA (M id : Nat) (x y : AV) : AV :=
  ⟨.sub x.t y.t, id, 0, LF.add x.lf (LF.smul (Nat.sub M 1) y.lf), ivSub x.iv y.iv, 0, 0⟩

noncomputable def shlA (n : Nat) (x : AV) : AV :=
  ⟨.shl x.t n, x.id, Nat.add x.sh n, LF.smul (Nat.pow 2 n) x.lf, ivShl x.iv n, 0, bif Nat.blt x.mi 64 then 0 else x.mi⟩

/-- Whether bounds are in `[0, 2 ^ n)`. -/
def inU (n : Nat) : Option (Nat × Nat) → Bool
  | some (l, h) => Nat.ble ivO l && Nat.blt h (ivO + 2 ^ n)
  | none => false

/-- `64 id + m`, where the value divided by `2 ^ n` is the number `id` divided by `2 ^ m`. -/
noncomputable def quoA (n : Nat) (x : AV) : Nat :=
  bif Nat.blt x.mi 64 then Nat.add (Nat.mul 64 x.id) (Nat.sub n x.sh) else
    bif Nat.blt (Nat.add (Nat.mod x.mi 64) (Nat.sub n x.sh)) 64 then Nat.add (Nat.sub x.mi 64) (Nat.sub n x.sh) else Nat.add (Nat.mul 64 x.id) (Nat.sub n x.sh)

noncomputable def shrA (id n : Nat) (x : AV) : Option AV :=
  match shrOf x.t n with
  | .shr a b => if x.sh = 0 ∧ n < 64 then some ⟨.shr a b, id, 0, [(Nat.add 65536 (Nat.mul 2 (quoA n x)), 1)], ivShr x.iv n, 0, Nat.add 64 (quoA n x)⟩ else none
  | .slr a m b =>
    if x.sh ≤ n ∧ n < 64 ∧ inU 64 x.iv then
      some ⟨.slr a m b, id, 0, [(kQ x.id (Nat.sub n x.sh), 1)], some (ivO, Nat.add (Nat.div (2 ^ 64 - 1) (Nat.pow 2 n)) ivO), 0, 0⟩
    else none
  | _ => none

noncomputable def sraA (id n : Nat) (x : AV) : Option AV :=
  if x.sh = 0 ∧ n < 64 then some ⟨.sra x.t n, id, 0, [(Nat.add 65536 (Nat.mul 2 (quoA n x)), 1)], ivSra x.iv n, 0, Nat.add 64 (quoA n x)⟩ else none

noncomputable def maskA (M id : Nat) (x : AV) (j : Nat × Nat × Nat × Nat) : Option AV :=
  if x.sh ≤ j.1 ∧ j.1 < 64 ∧ j.2.1 = j.1 ∧ j.2.2.1 = j.1 ∧ j.2.2.2 = j.1 then
    some ⟨.mask x.t j.1 j.1 j.1 j.1, id, 0,
      LF.add x.lf [(Nat.add 65536 (Nat.mul 2 (quoA j.1 x)), Nat.mul (Nat.sub M 1) (Nat.pow 2 j.1))], ivMask x.iv j.1, 0, 0⟩
  else none

noncomputable def shufA (M id : Nat) (x y : AV) : Option AV :=
  (shufOf x.t y.t).bind fun _ => maskA M id (shlA 32 x) (48, 48, 48, 48)

noncomputable def madA (M id : Nat) (h : Bool) (w x y : AV) : Option AV :=
  if inU 52 x.iv ∧ inU 52 y.iv ∧ 0 < x.mc * y.mc ∧ x.mc * y.mc < 32 ∧ x.mi < 32 ∧ y.mi < 32 then
    some ⟨.mad h w.t x.t y.t, id, 0,
      LF.add w.lf (bif h then [(kHi (Nat.mul x.mc y.mc) (min x.mi y.mi) (max x.mi y.mi), 1)] else
        [(kPr (min x.mi y.mi) (max x.mi y.mi), Nat.mul x.mc y.mc),
          (kHi (Nat.mul x.mc y.mc) (min x.mi y.mi) (max x.mi y.mi), Nat.mul (Nat.sub M 1) (2 ^ 52))]),
      ivMad h w.iv x.iv y.iv, 0, 0⟩
  else none

noncomputable def mulA (id : Nat) (x y : AV) : Option AV :=
  if x.id < 4096 ∧ y.id < 4096 then
    some ⟨.mul x.t y.t, id, 0, [(kM (min x.id y.id) (max x.id y.id), Nat.pow 2 (Nat.add x.sh y.sh))], ivMul x.iv y.iv, 0, 0⟩
  else none

/-- A constant, the same in each lane, added. -/
noncomputable def addK (id : Nat) (x : AV) : T → Option AV
  | .lit a b c d => if a = b ∧ a = c ∧ a = d then
      some ⟨.add x.t (.lit a b c d), id, 0, LF.add x.lf [(0, a)], ivAdd x.iv (some (Nat.add a ivO, Nat.add a ivO)), 0, 0⟩ else none
  | _ => none

/-- An AVX2 instruction of two operands. -/
noncomputable def binA (M id : Nat) : VBinOp → AV → AV → Option AV
  | .vpaddq, x, y => some (addA id x y)
  | .vpsubq, x, y => some (subA M id x y)
  | .vpmuludq, x, y => mulA id x y
  | .vpand, x, y => (maskOf y.t).bind (maskA M id x)
  | _, _, _ => none

/-- One whose second operand is in memory. -/
noncomputable def binS (P : Par) (M id : Nat) (op : VBinOp) (m : MemOp) (st : List (Nat × AV)) (x : AV) : Option AV :=
  (baseOff m).bind fun bo =>
    if bo.1 = .rdi then (srcS P st m).bind (binA M id op x)
    else if bo.1 = P.cb ∧ op = .vpaddq then (litOf P.cst bo.2).bind (addK id x) else none

open VG.SymRun (Act)

noncomputable def vopA (M id : Nat) : VOp → Act AV (List (Nat × AV))
  | .vbin op .l256 d a b => if op = .vpxor then .bad else .r2 (vi (.lo d)) (vi (.lo a)) (vi (.lo b)) fun _ x y => binA M id op x y
  | .vshift .psrlq .l256 d a n => if n.toNat < 64 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => shrA id n.toNat x else .bad
  | .vshift .psllq .l256 d a n => if n.toNat < 64 then .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some (shlA n.toNat x) else .bad
  | .vmovdqa .l256 d a => .r1 (vi (.lo d)) (vi (.lo a)) fun _ x => some x
  | _ => .bad

/-- What an instruction, numbered, does. -/
noncomputable def eactA (M id : Nat) : EOp → Act AV (List (Nat × AV))
  | .bin .vpaddq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => some (addA id x y)
  | .bin .vpsubq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => some (subA M id x y)
  | .bin .vpxorq d a b => if a = b then .r0 (vi d) fun _ => litA id (.lit 0 0 0 0) else .bad
  | .bin .vpandq d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => (maskOf y.t).bind (maskA M id x)
  | .bin .vpshufb d a b => .r2 (vi d) (vi a) (vi b) fun _ x y => shufA M id x y
  | .shift .vpsrlq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => shrA id n.toNat x else .bad
  | .shift .vpsllq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => some (shlA n.toNat x) else .bad
  | .vpsraq d a n => if n.toNat < 64 then .r1 (vi d) (vi a) fun _ x => sraA id n.toNat x else .bad
  | .vmovdqa64 d a => .r1 (vi d) (vi a) fun _ x => some x
  | .vpmadd52 h d a b => .r3 (vi d) (vi d) (vi a) (vi b) fun _ w x y => madA M id h w x y
  | _ => .bad

noncomputable def actA (P : Par) (M : Nat) (p : Nat × Instr) : Act AV (List (Nat × AV)) :=
  match p.2 with
  | .eop o => eactA M p.1 o
  | .evLoad d m => .r0 (vi d) fun st => srcA P p.1 st m
  | .evMadd52Load h d a m => .r2 (vi d) (vi d) (vi a) fun st w x => (srcS P st m).bind fun t => madA M p.1 h w x t
  | .evStore m r => .s1 (vi r) fun st x => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some ((bo.2, x) :: st) else none
  | .vop o => vopA M p.1 o
  | .vbinLoad op .l256 d a m => .r1 (vi (.lo d)) (vi (.lo a)) fun st x => binS P M p.1 op m st x
  | .vmovdquLoad .l256 d m => .r0 (vi (.lo d)) fun st => srcA P p.1 st m
  | .vmovdquStore .l256 m r => .s1 (vi (.lo r)) fun st x => (baseOff m).bind fun bo =>
    if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then some ((bo.2, x) :: st) else none
  | _ => .bad

/-! ## The run is right -/

theorem iv1 {f : Option (Nat × Nat) → Option (Nat × Nat)} {a b : Option (Nat × Nat)} (h : ∀ p, a = some p → b = some p)
    (h0 : f none = none := by rfl) (p : Nat × Nat) (hp : f a = some p) : f b = some p := by
  cases a with
  | none => rw [h0] at hp; cases hp
  | some q => rw [h q rfl]; exact hp

theorem iv2 {f : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)} {a b c d : Option (Nat × Nat)}
    (h : ∀ p, a = some p → b = some p) (h' : ∀ p, c = some p → d = some p)
    (h0 : ∀ y, f none y = none := by intro y; rfl) (h1 : ∀ x, f x none = none := by intro x; cases x <;> rfl)
    (p : Nat × Nat) (hp : f a c = some p) : f b d = some p :=
  iv1 (f := f b) h' (h1 b) p (iv1 (f := fun x => f x c) h (h0 c) p hp)

/-- What is true of a value, in each lane. `tr` gives the term of a number. -/
structure Inv (s₀ : State) (B : Bnds) (M : Nat) (tr : Nat → T) (a : AV) (k : Nat) : Prop where
  iv : ∀ p, a.iv = some p → a.t.ivN B k = some p
  id : a.t.int (envOf s₀) k = (tr a.id).int (envOf s₀) k * 2 ^ a.sh
  lf : (M : Int) ∣ a.t.int (envOf s₀) k -
    ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) a.lf
  mono : 0 < a.mc → a.t.int (envOf s₀) k = a.mc * (envOf s₀).v a.mi k
  quo : 64 ≤ a.mi → a.t.int (envOf s₀) k = (tr (a.mi / 64 - 1)).int (envOf s₀) k / 2 ^ (a.mi % 64) * 2 ^ a.sh

variable {s₀ : State} {B : Bnds} {M : Nat} {tr : Nat → T} {k : Nat}

theorem add_inv {id : Nat} {x y : AV} (hx : Inv s₀ B M tr x k) (hy : Inv s₀ B M tr y k) (ht : tr id = (addA id x y).t) :
    Inv s₀ B M tr (addA id x y) k := by
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · exact iv2 (f := ivAdd) hx.iv hy.iv
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · show (M : Int) ∣ x.t.int _ k + y.t.int _ k - ev _ (LF.add x.lf y.lf)
    rw [ev_add]
    have := Int.dvd_add hx.lf hy.lf
    rwa [show ∀ a b c d : Int, a - b + (c - d) = a + c - (b + d) from fun a b c d => by omega] at this
  · have h : 0 < (bif Nat.blt x.mi 64 then (bif Nat.beq x.mi y.mi then (bif Nat.beq x.mc 0 then 0 else bif Nat.beq y.mc 0 then 0 else Nat.add x.mc y.mc) else 0) else 0) := h
    show x.t.int _ k + y.t.int _ k = ((bif Nat.blt x.mi 64 then (bif Nat.beq x.mi y.mi then (bif Nat.beq x.mc 0 then 0 else bif Nat.beq y.mc 0 then 0 else Nat.add x.mc y.mc) else 0) else 0 : Nat) : Int) *
      (envOf s₀).v (bif Nat.blt x.mi 64 then x.mi else 0) k
    cases h0 : Nat.blt x.mi 64 with
    | false => rw [h0] at h; cases h
    | true =>
    cases h1 : Nat.beq x.mi y.mi with
    | false => rw [h0, h1] at h; cases h
    | true =>
      cases h2 : Nat.beq x.mc 0 with
      | true => rw [h0, h1, h2] at h; cases h
      | false =>
        cases h3 : Nat.beq y.mc 0 with
        | true => rw [h0, h1, h2, h3] at h; cases h
        | false =>
          have e : x.mi = y.mi := Nat.beq_eq.mp h1
          have p (n : Nat) (hn : Nat.beq n 0 = false) : 0 < n := by
            cases n with
            | zero => cases hn
            | succ n => omega
          rw [hx.mono (p _ h2), hy.mono (p _ h3), ← e]
          show _ = ((x.mc + y.mc : Nat) : Int) * _
          rw [Int.natCast_add, Int.add_mul]; rfl
  · have h : 64 ≤ (bif Nat.blt x.mi 64 then x.mi else 0) := h
    cases h0 : Nat.blt x.mi 64 with
    | false => rw [h0] at h; exact absurd h (show ¬ 64 ≤ 0 by decide)
    | true => rw [h0] at h; exact absurd (Nat.blt_eq.mp h0) (Nat.not_lt.2 h)

theorem dvd_eq {M a b : Int} (h : M ∣ a) (e : b = a) : M ∣ b := e ▸ h

theorem pred_cast (hM : 1 ≤ M) : ((M - 1 : Nat) : Int) = M - 1 := by omega

theorem sub_inv {id : Nat} {x y : AV} (hM : 1 ≤ M) (hx : Inv s₀ B M tr x k) (hy : Inv s₀ B M tr y k)
    (ht : tr id = (subA M id x y).t) : Inv s₀ B M tr (subA M id x y) k := by
  refine ⟨?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · exact iv2 (f := ivSub) hx.iv hy.iv
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · show (M : Int) ∣ x.t.int _ k - y.t.int _ k - ev _ (LF.add x.lf (LF.smul (M - 1) y.lf))
    rw [ev_add, ev_smul, pred_cast hM]
    have key (a b p q : Int) (h1 : (M : Int) ∣ p - a) (h2 : (M : Int) ∣ q - b) : (M : Int) ∣ p - q - (a + (M - 1) * b) :=
      dvd_eq (Int.dvd_sub (Int.dvd_sub h1 h2) (Int.dvd_mul_right (M : Int) b)) (by rw [Int.sub_mul]; omega)
    exact key _ _ _ _ hx.lf hy.lf

theorem shl_inv {n : Nat} {x : AV} (hx : Inv s₀ B M tr x k) : Inv s₀ B M tr (shlA n x) k := by
  refine ⟨?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => ?_⟩
  · exact iv1 (f := (ivShl · n)) hx.iv
  · show x.t.int _ k * 2 ^ n = (tr x.id).int _ k * 2 ^ (x.sh + n)
    rw [hx.id, Int.pow_add, Int.mul_assoc]
  · show (M : Int) ∣ x.t.int _ k * 2 ^ n - ev _ (LF.smul (2 ^ n) x.lf)
    rw [ev_smul, Int.natCast_pow]
    exact dvd_eq (Int.dvd_mul_of_dvd_left hx.lf) (by rw [Int.sub_mul, Int.mul_comm _ (ev _ _)]; rfl)
  · have h : 64 ≤ (bif Nat.blt x.mi 64 then 0 else x.mi) := h
    show x.t.int _ k * 2 ^ n = (tr ((bif Nat.blt x.mi 64 then 0 else x.mi) / 64 - 1)).int _ k / 2 ^ ((bif Nat.blt x.mi 64 then 0 else x.mi) % 64) * 2 ^ (x.sh + n)
    cases h0 : Nat.blt x.mi 64 with
    | true => rw [h0] at h; exact absurd h (show ¬ 64 ≤ 0 by decide)
    | false => rw [h0] at h; rw [hx.quo h, Int.pow_add, Int.mul_assoc]; rfl

theorem quo_ok {x : AV} {n : Nat} (hx : Inv s₀ B M tr x k) (h : x.sh ≤ n) (hn : n < 64) :
    ∃ id m, quoA n x = 64 * id + m ∧ m < 64 ∧ x.t.int (envOf s₀) k / 2 ^ n = (tr id).int (envOf s₀) k / 2 ^ m := by
  have e2 : (2 : Int) ^ n = 2 ^ (n - x.sh) * 2 ^ x.sh := by rw [← Int.pow_add, Nat.sub_add_cancel h]
  have h0 : x.t.int (envOf s₀) k / 2 ^ n = (tr x.id).int (envOf s₀) k / 2 ^ (n - x.sh) := by
    rw [hx.id, e2, Int.mul_ediv_mul_of_pos_left _ _ (Int.pow_pos (by decide))]
  unfold quoA
  cases h1 : Nat.blt x.mi 64 with
  | true => exact ⟨_, _, rfl, Nat.lt_of_le_of_lt (Nat.sub_le n x.sh) hn, h0⟩
  | false =>
    cases h2 : Nat.blt (Nat.add (Nat.mod x.mi 64) (Nat.sub n x.sh)) 64 with
    | false => exact ⟨_, _, rfl, Nat.lt_of_le_of_lt (Nat.sub_le n x.sh) hn, h0⟩
    | true =>
      have h1 : ¬ x.mi < 64 := fun h => absurd (Nat.blt_eq.mpr h) (by rw [h1]; decide)
      have h2 : x.mi % 64 + (n - x.sh) < 64 := Nat.blt_eq.mp h2
      refine ⟨x.mi / 64 - 1, x.mi % 64 + (n - x.sh), ?_, h2, ?_⟩
      · show x.mi - 64 + (n - x.sh) = _; omega
      · rw [hx.quo (by omega), e2, Int.mul_ediv_mul_of_pos_left _ _ (Int.pow_pos (by decide)), Int.pow_add,
          Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))]

theorem quo_val {x : AV} {n : Nat} (hx : Inv s₀ B M tr x k) (h : x.sh ≤ n) (hn : n < 64) :
    val (fun i => (envOf s₀).v i k) (fun i => (tr i).int (envOf s₀) k) (Nat.add 65536 (Nat.mul 2 (quoA n x))) = x.t.int (envOf s₀) k / 2 ^ n := by
  obtain ⟨id, m, e, hm, h⟩ := quo_ok hx h hn
  rw [e, h]
  exact val_q hm

theorem quo_quo {x : AV} {n : Nat} (hx : Inv s₀ B M tr x k) (h : x.sh ≤ n) (hn : n < 64) :
    x.t.int (envOf s₀) k / 2 ^ n = (tr (Nat.add 64 (quoA n x) / 64 - 1)).int (envOf s₀) k / 2 ^ (Nat.add 64 (quoA n x) % 64) := by
  obtain ⟨id, m, e, hm, h⟩ := quo_ok hx h hn
  rw [e, h, show Nat.add 64 (64 * id + m) = 64 + (64 * id + m) from rfl, show (64 + (64 * id + m)) / 64 - 1 = id by omega,
    show (64 + (64 * id + m)) % 64 = m by omega]

theorem shr_lf {x : AV} {n : Nat} (hx : Inv s₀ B M tr x k) (h0 : x.sh = 0) (hn : n < 64) :
    (M : Int) ∣ x.t.int (envOf s₀) k / 2 ^ n -
      ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) [(Nat.add 65536 (Nat.mul 2 (quoA n x)), 1)] := by
  refine dvd_eq (Int.dvd_zero _) ?_
  simp only [ev]
  rw [quo_val hx (by omega) hn]; omega

theorem sra_inv {id n : Nat} {x v : AV} (hx : Inv s₀ B M tr x k) (e : sraA id n x = some v) (ht : tr id = v.t) :
    Inv s₀ B M tr v k := by
  unfold sraA at e
  split at e
  · rename_i h
    cases e
    refine ⟨?_, ?_, shr_lf hx h.1 h.2, fun h => absurd h (Nat.lt_irrefl 0), fun _ => (quo_quo hx (by omega) h.2).trans (Int.mul_one _).symm⟩
    · exact iv1 (f := (ivSra · n)) hx.iv
    · show _ = (tr id).int _ k * 2 ^ 0
      rw [ht, Int.pow_zero, Int.mul_one]
  · cases e

theorem inU_ok (hB : EnvOK s₀ B) (hk : k < 4) {n : Nat} {x : AV} (hx : Inv s₀ B M tr x k) (h : inU n x.iv = true) :
    0 ≤ x.t.int (envOf s₀) k ∧ x.t.int (envOf s₀) k < 2 ^ n := by
  cases e : x.iv with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨l, u⟩ := p
    rw [e] at h
    simp only [inU, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨y, hy, r1, r2⟩ := T.ivN_ok B x.t k (hx.iv _ e)
    obtain ⟨-, lo, hi⟩ := iv_ok hB x.t k y hk hy
    simp only at r1 r2
    rw [two_pow_cast]
    omega_using [h, lo, hi, r1, r2]

theorem shrOf_shr {t a : T} {n b : Nat} (h : shrOf t n = .shr a b) : a = t ∧ b = n := by
  unfold shrOf at h
  split at h
  · cases h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem shrOf_slr {t a : T} {n m b : Nat} (h : shrOf t n = .slr a m b) : t = .shl a m ∧ b = n := by
  unfold shrOf at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
  · cases h

theorem shrA_t {id n : Nat} {x v : AV} (e : shrA id n x = some v) : v.t = shrOf x.t n := by
  unfold shrA at e
  split at e
  · rename_i hs; split at e
    · cases e; exact hs.symm
    · cases e
  · rename_i hs; split at e
    · cases e; exact hs.symm
    · cases e
  · cases e

theorem shr_inv (hB : EnvOK s₀ B) (hk : k < 4) {id n : Nat} {x v : AV} (hx : Inv s₀ B M tr x k)
    (e : shrA id n x = some v) (ht : tr id = v.t) : Inv s₀ B M tr v k := by
  unfold shrA at e
  split at e
  · rename_i a b hs
    obtain ⟨rfl, rfl⟩ := shrOf_shr hs
    split at e
    case isFalse => cases e
    rename_i h
    cases e
    refine ⟨?_, ?_, shr_lf hx h.1 h.2, fun h => absurd h (Nat.lt_irrefl 0), fun _ => (quo_quo hx (by omega) h.2).trans (Int.mul_one _).symm⟩
    · exact iv1 (f := (ivShr · b)) hx.iv
    · show _ = (tr id).int _ k * 2 ^ 0
      rw [ht, Int.pow_zero, Int.mul_one]
  · rename_i a m b hs
    obtain ⟨hx1, rfl⟩ := shrOf_slr hs
    split at e
    case isFalse => cases e
    rename_i h
    obtain ⟨h1, h2, h3⟩ := h
    cases e
    obtain ⟨l, u⟩ := inU_ok hB hk hx h3
    refine ⟨?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
    · intro p hp
      show ivSlr (a.ivN B k) b = _
      cases hq : x.iv with
      | none => rw [hq] at h3; cases h3
      | some q =>
        have := hx.iv q hq
        rw [hx1] at this
        have this : ivShl (a.ivN B k) m = some q := this
        cases ha : a.ivN B k with
        | none => rw [ha] at this; cases this
        | some p => exact hp
    · show _ = (tr id).int _ k * 2 ^ 0
      rw [ht, Int.pow_zero, Int.mul_one]
    · refine dvd_eq (Int.dvd_zero _) ?_
      have hid := hx.id
      rw [hx1] at l u hid
      have l : 0 ≤ a.int (envOf s₀) k * 2 ^ m := l
      have u : a.int (envOf s₀) k * 2 ^ m < 2 ^ 64 := u
      have hid : a.int (envOf s₀) k * 2 ^ m = (tr x.id).int (envOf s₀) k * 2 ^ x.sh := hid
      show a.int (envOf s₀) k * 2 ^ m % 2 ^ 64 / 2 ^ b - ev _ [(_, _)] = 0
      rw [Int.emod_eq_of_lt l u, hid, show (2 : Int) ^ b = 2 ^ (b - x.sh) * 2 ^ x.sh by rw [← Int.pow_add, Nat.sub_add_cancel h1],
        Int.mul_ediv_mul_of_pos_left _ _ (Int.pow_pos (by decide))]
      simp only [ev]
      rw [show Nat.sub b x.sh = b - x.sh from rfl, val_q (by omega)]
      omega
  · cases e

theorem mask_inv {id : Nat} {x v : AV} {j : Nat × Nat × Nat × Nat} (hM : 1 ≤ M) (hx : Inv s₀ B M tr x k)
    (e : maskA M id x j = some v) (ht : tr id = v.t) :
    v.t = .mask x.t j.1 j.2.1 j.2.2.1 j.2.2.2 ∧ Inv s₀ B M tr v k := by
  unfold maskA at e
  split at e
  case isFalse => cases e
  rename_i h
  obtain ⟨j0, j1, j2, j⟩ := j
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  obtain rfl : j2 = j0 := h4
  obtain rfl : j1 = j2 := h3
  obtain rfl : j = j1 := h5
  simp only at e
  cases e
  have hp : pick4 j j j j k = j := by unfold pick4; split <;> rfl
  refine ⟨rfl, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · show ∀ p, ivMask x.iv j = some p → ivMask (x.t.ivN B k) (pick4 j j j j k) = some p
    rw [hp]
    exact iv1 (f := (ivMask · j)) hx.iv
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · show (M : Int) ∣ (if 64 ≤ pick4 j j j j k then _ else _ % 2 ^ pick4 j j j j k) - ev _ (LF.add x.lf _)
    rw [hp, ite_eq_right (by omega), ev_add]
    simp only [ev]
    rw [quo_val hx h1 h2]
    have hc : ((Nat.mul (Nat.sub M 1) (Nat.pow 2 j) : Nat) : Int) = (M - 1) * 2 ^ j := by
      show (((M - 1) * 2 ^ j : Nat) : Int) = _
      rw [Int.natCast_mul, pred_cast hM, Int.natCast_pow]; rfl
    rw [hc, Int.emod_def]
    generalize x.t.int (envOf s₀) k / 2 ^ j = q
    exact dvd_eq (Int.dvd_sub hx.lf (Int.dvd_mul_right (M : Int) (2 ^ j * q))) (by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_assoc]; omega)

theorem shufOf_t {a b t : T} (e : shufOf a b = some t) : t = .mask (.shl a 32) 48 48 48 48 := by
  unfold shufOf at e
  split at e
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e
    exact e.2.symm
  · cases e

theorem shuf_inv {id : Nat} {x y v : AV} (hM : 1 ≤ M) (hx : Inv s₀ B M tr x k) (e : shufA M id x y = some v) (ht : tr id = v.t) :
    Inv s₀ B M tr v k := by
  obtain ⟨t, _, e⟩ := Option.bind_eq_some_iff.1 e
  exact (mask_inv hM (shl_inv hx) e ht).2

theorem shufA_t {M id : Nat} {x y v : AV} (e : shufA M id x y = some v) : shufOf x.t y.t = some v.t := by
  obtain ⟨t, h, e⟩ := Option.bind_eq_some_iff.1 e
  rw [h, shufOf_t h]
  unfold maskA at e
  split at e
  · cases e; rfl
  · cases e

theorem madA_t {id : Nat} {h : Bool} {w x y v : AV} (e : madA M id h w x y = some v) : v.t = .mad h w.t x.t y.t := by
  unfold madA at e
  split at e
  · cases e; rfl
  · cases e

theorem min_max_mul (f : Nat → Int) (i j : Nat) : f (min i j) * f (max i j) = f i * f j := by
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), Int.mul_comm]

theorem mad_inv {id : Nat} {h : Bool} {w x y v : AV} (hB : EnvOK s₀ B) (hk : k < 4) (hM : 1 ≤ M)
    (hw : Inv s₀ B M tr w k) (hx : Inv s₀ B M tr x k) (hy : Inv s₀ B M tr y k) (e : madA M id h w x y = some v)
    (ht : tr id = v.t) : v.t = .mad h w.t x.t y.t ∧ Inv s₀ B M tr v k := by
  unfold madA at e
  split at e
  case isFalse => cases e
  rename_i hh
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hh
  cases e
  obtain ⟨x0, x1⟩ := inU_ok hB hk hx c1
  obtain ⟨y0, y1⟩ := inU_ok hB hk hy c2
  have ex := hx.mono (Nat.pos_of_mul_pos_right c3)
  have ey := hy.mono (Nat.pos_of_mul_pos_left c3)
  have hp : x.t.int (envOf s₀) k * y.t.int (envOf s₀) k =
      ((x.mc * y.mc : Nat) : Int) * ((envOf s₀).v (min x.mi y.mi) k * (envOf s₀).v (max x.mi y.mi) k) := by
    rw [ex, ey, min_max_mul fun i => (envOf s₀).v i k, Int.natCast_mul]
    grind
  have hmin : min x.mi y.mi < 32 := by omega
  have hmax : max x.mi y.mi < 32 := by omega
  refine ⟨rfl, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · intro p hp
    have hp : ivMad h w.iv x.iv y.iv = some p := hp
    show ivMad h (w.t.ivN B k) (x.t.ivN B k) (y.t.ivN B k) = some p
    cases e1 : x.iv with
    | none => rw [e1] at c1; cases c1
    | some q1 =>
      cases e2 : y.iv with
      | none => rw [e2] at c2; cases c2
      | some q2 =>
        rw [hx.iv _ e1, hy.iv _ e2]
        rw [e1, e2] at hp
        exact iv1 (f := fun u => ivMad h u (some q1) (some q2)) hw.iv (by cases h <;> rfl) p hp
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · have hi := val_hi (x := fun i => (envOf s₀).v i k) (V := fun i => (tr i).int (envOf s₀) k) hmin hmax c3 c4
    have pr := val_pr (x := fun i => (envOf s₀).v i k) (V := fun i => (tr i).int (envOf s₀) k) hmin hmax
    cases h with
    | true =>
      show (M : Int) ∣ w.t.int _ k + x.t.int _ k % 2 ^ 52 * (y.t.int _ k % 2 ^ 52) / 2 ^ 52 - ev _ (LF.add w.lf [(_, 1)])
      rw [ev_add, Int.emod_eq_of_lt x0 x1, Int.emod_eq_of_lt y0 y1]
      simp only [ev]
      rw [show Nat.mul x.mc y.mc = x.mc * y.mc from rfl, hi, hp]
      exact dvd_eq hw.lf (by omega)
    | false =>
      show (M : Int) ∣ w.t.int _ k + x.t.int _ k % 2 ^ 52 * (y.t.int _ k % 2 ^ 52) % 2 ^ 52 - ev _ (LF.add w.lf [(_, _), (_, _)])
      rw [ev_add, Int.emod_eq_of_lt x0 x1, Int.emod_eq_of_lt y0 y1]
      simp only [ev]
      rw [show Nat.mul x.mc y.mc = x.mc * y.mc from rfl, hi, pr, hp, Int.emod_def]
      have hc : ((Nat.mul (Nat.sub M 1) (2 ^ 52) : Nat) : Int) = (M - 1) * 2 ^ 52 := by
        show (((M - 1) * 2 ^ 52 : Nat) : Int) = _
        rw [Int.natCast_mul, pred_cast hM]; rfl
      rw [hc]
      generalize ((x.mc * y.mc : Nat) : Int) * ((envOf s₀).v (min x.mi y.mi) k * (envOf s₀).v (max x.mi y.mi) k) = p
      exact dvd_eq (Int.dvd_sub hw.lf (Int.dvd_mul_right (M : Int) (2 ^ 52 * (p / 2 ^ 52)))) (by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_assoc]; omega)

theorem mul_inv {id : Nat} {x y v : AV} (hx : Inv s₀ B M tr x k) (hy : Inv s₀ B M tr y k) (e : mulA id x y = some v) (ht : tr id = v.t) :
    v.t = .mul x.t y.t ∧ Inv s₀ B M tr v k := by
  unfold mulA at e
  split at e
  case isFalse => cases e
  rename_i h
  cases e
  refine ⟨rfl, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · exact iv2 (f := ivMul) hx.iv hy.iv
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · refine dvd_eq (Int.dvd_zero _) ?_
    show x.t.int _ k * y.t.int _ k - ev _ [(_, 2 ^ (x.sh + y.sh))] = 0
    simp only [ev]
    rw [val_m (by omega), min_max_mul (fun i => (tr i).int (envOf s₀) k), hx.id, hy.id, Nat.pow_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
    show _ * (2 : Int) ^ x.sh * (_ * (2 : Int) ^ y.sh) - _ = _
    grind

theorem addK_inv {id : Nat} {x v : AV} {t : T} (hk : k < 4) (hx : Inv s₀ B M tr x k) (e : addK id x t = some v) (ht : tr id = v.t) :
    v.t = .add x.t t ∧ Inv s₀ B M tr v k := by
  unfold addK at e
  split at e
  case h_2 => cases e
  rename_i a b c d
  split at e
  case isFalse => cases e
  rename_i h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases e
  have hp : pick4 a a a a k = a := by unfold pick4; split <;> rfl
  refine ⟨rfl, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · show ∀ p, ivAdd x.iv (some (a + ivO, a + ivO)) = some p → ivAdd (x.t.ivN B k) (some (pick4 a a a a k + ivO, pick4 a a a a k + ivO)) = some p
    rw [hp]
    exact iv1 (f := (ivAdd · _)) hx.iv
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · show (M : Int) ∣ x.t.int _ k + ((pick4 a a a a k : Nat) : Int) - ev _ (LF.add x.lf [(0, a)])
    rw [hp, ev_add]
    exact dvd_eq hx.lf (by simp only [ev, val, ite_true]; omega)

theorem binA_inv {id : Nat} {op : VBinOp} {x y v : AV} (hM : 1 ≤ M) (hx : Inv s₀ B M tr x k) (hy : Inv s₀ B M tr y k)
    (e : binA M id op x y = some v) (ht : tr id = v.t) : binT op x.t y.t = some v.t ∧ Inv s₀ B M tr v k := by
  unfold binA at e
  split at e
  · cases e; exact ⟨rfl, add_inv hx hy ht⟩
  · cases e; exact ⟨rfl, sub_inv hM hx hy ht⟩
  · obtain ⟨h1, h2⟩ := mul_inv hx hy e ht
    exact ⟨congrArg some h1.symm, h2⟩
  · obtain ⟨j, hj, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h1, h2⟩ := mask_inv hM hx e ht
    refine ⟨?_, h2⟩
    show (maskOf y.t).map _ = _
    rw [hj, h1]; rfl
  · cases e

theorem lit_inv {id : Nat} {t : T} {v : AV} (e : litA id t = some v) (ht : tr id = v.t) (hk : k < 4) :
    v.t = t ∧ Inv s₀ B M tr v k := by
  unfold litA at e
  split at e
  case h_2 => cases e
  rename_i a b c d
  split at e
  case isFalse =>
    cases e
    refine ⟨rfl, fun _ h => (by cases h), ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
    · show _ = (tr id).int _ k * 2 ^ 0
      rw [ht, Int.pow_zero, Int.mul_one]
    · refine dvd_eq (Int.dvd_zero _) ?_
      show (T.lit a b c d).int _ k - ev _ [(kQ id 0, 1)] = 0
      simp only [ev, val_q (show 0 < 64 by decide)]
      rw [show tr id = .lit a b c d from ht, Int.pow_zero, Int.ediv_one]; omega
  rename_i h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases e
  have hp : pick4 a a a a k = a := by unfold pick4; split <;> rfl
  refine ⟨rfl, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · show ∀ p, some (a + ivO, a + ivO) = some p → some (pick4 a a a a k + ivO, pick4 a a a a k + ivO) = some p
    rw [hp]
    exact fun _ h => h
  · show _ = (tr id).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]
  · refine dvd_eq (Int.dvd_zero _) ?_
    show ((pick4 a a a a k : Nat) : Int) - ev _ [(0, a)] = 0
    rw [hp]; simp only [ev, val, ite_true]; omega

/-! ### The steps -/

/-- The registers' terms and the stores' of a run. -/
def toV (g : Nat → AV) (st : List (Nat × AV)) : VSym := ⟨fun r => (g r).t, st.map fun e => (e.1, e.2.t)⟩

theorem toV_upd (g : Nat → AV) (st : List (Nat × AV)) (d : VReg) (v : AV) :
    toV (VG.SymRun.upd g (vi d) v) st = (toV g st).set d v.t := by
  unfold toV VSym.set VG.SymRun.upd
  congr 1
  funext r
  cases Nat.beq r (vi d) <;> rfl

/-- The register an instruction writes. -/
def Act.dst {T S : Type} : Act T S → Nat
  | .r0 d _ | .r1 d _ _ | .r2 d _ _ _ | .r3 d _ _ _ _ => d
  | _ => 0

theorem look_map {st : List (Nat × AV)} {o : Nat} {v : AV} (h : lookA st o = some v) :
    look (st.map fun e => (e.1, e.2.t)) o = v.t ∧ ∃ e ∈ st, e.2 = v := by
  induction st with
  | nil => cases h
  | cons e st ih =>
    obtain ⟨e, u⟩ := e
    simp only [lookA] at h
    simp only [List.map_cons, look]
    cases hb : Nat.beq e o with
    | true =>
      rw [hb] at h
      cases h
      exact ⟨rfl, _, List.mem_cons_self, rfl⟩
    | false =>
      rw [hb] at h
      obtain ⟨h1, e', h2, h3⟩ := ih h
      exact ⟨h1, e', List.mem_cons_of_mem _ h2, h3⟩

theorem srcS_inv {P : Par} {g : Nat → AV} {st : List (Nat × AV)} {m : MemOp} {v : AV} (e : srcS P st m = some v) :
    (toV g st).src P m = some v.t ∧ ∃ e ∈ st, e.2 = v := by
  unfold srcS at e
  obtain ⟨bo, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  unfold VSym.src
  rw [hbo]
  simp only [Option.bind_some]
  split at e
  case isFalse => cases e
  rename_i h
  rw [ite_eq_left h.1, ite_eq_left h.2]
  obtain ⟨h1, h2⟩ := look_map e
  exact ⟨congrArg some h1, h2⟩

theorem srcA_inv {P : Par} {id : Nat} {g : Nat → AV} {st : List (Nat × AV)} {m : MemOp} {v : AV}
    (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) (e : srcA P id st m = some v) :
    (toV g st).src P m = some v.t ∧ (tr id = v.t → ∀ k, k < 4 → Inv s₀ B M tr v k) := by
  unfold srcA at e
  obtain ⟨bo, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨h1, e', h2, rfl⟩ := srcS_inv (g := g) e
    exact ⟨h1, fun _ => hst e' h2⟩
  · rename_i h1
    split at e
    case isFalse => cases e
    rename_i h2
    obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 e
    unfold VSym.src
    rw [hbo]
    simp only [Option.bind_some]
    rw [ite_eq_right h1, ite_eq_left h2, ht]
    unfold litA at e
    refine ⟨?_, fun hh k hk => (lit_inv (id := id) (t := t) (by unfold litA; exact e) hh hk).2⟩
    exact congrArg some (by
      split at e
      case h_2 => cases e
      split at e <;> (cases e; rfl))

/-- The register `d` with a right value is right, as the others are. -/
theorem upd_inv {id : Nat} {g : Nat → AV} (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k) (d : VReg) (v : AV)
    (h : tr id = v.t → ∀ k, k < 4 → Inv s₀ B M tr v k) (hd : tr id = (VG.SymRun.upd g (vi d) v (vi d)).t)
    (r k : Nat) (hk : k < 4) : Inv s₀ B M tr (VG.SymRun.upd g (vi d) v r) k := by
  have hd : tr id = v.t := by
    rw [hd]; unfold VG.SymRun.upd; rw [Nat.beq_eq.mpr rfl]; rfl
  unfold VG.SymRun.upd
  cases Nat.beq r (vi d) with
  | true => exact h hd k hk
  | false => exact hg r k hk

theorem eop_inv (hB : EnvOK s₀ B) (hM : 1 ≤ M) {id : Nat} {o : EOp} {g g' : Nat → AV}
    {st st' : List (Nat × AV)} (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (e : (eactA M id o).app g st = some (g', st')) (ht : tr id = (g' (Act.dst (eactA M id o))).t) :
    (toV g st).eop o = some (toV g' st') ∧ (∀ r k, k < 4 → Inv s₀ B M tr (g' r) k) ∧ st' = st := by
  unfold eactA at e ht
  split at e
  case h_11 => cases e
  · rename_i d a b
    cases e
    exact ⟨congrArg some (toV_upd g st d (addA id (g (vi a)) (g (vi b)))).symm, upd_inv hg d _ (fun hh k hk => add_inv (hg _ k hk) (hg _ k hk) hh) ht, rfl⟩
  · rename_i d a b
    cases e
    exact ⟨congrArg some (toV_upd g st d (subA M id (g (vi a)) (g (vi b)))).symm, upd_inv hg d _ (fun hh k hk => sub_inv hM (hg _ k hk) (hg _ k hk) hh) ht, rfl⟩
  · rename_i d a b
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hab
    rw [ite_eq_left hab] at ht
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => (lit_inv hv hh hk).2) ht, rfl⟩
    show (if a = b then some ((toV g st).set d (.lit 0 0 0 0)) else none) = _
    rw [ite_eq_left hab, toV_upd]
    unfold litA at hv
    simp only [and_self, ite_true, Option.some.injEq] at hv
    rw [← hv]
  · rename_i d a b
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, ⟨j, hj, hv⟩, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => (mask_inv hM (hg _ k hk) hv hh).2) ht, rfl⟩
    show (maskOf ((toV g st).get b)).map (fun j => (toV g st).set d (.mask ((toV g st).get a) j.1 j.2.1 j.2.2.1 j.2.2.2)) = _
    rw [show maskOf ((toV g st).get b) = some j from hj, toV_upd]
    have : v.t = .mask (g (vi a)).t j.1 j.2.1 j.2.2.1 j.2.2.2 := by
      unfold maskA at hv
      split at hv
      case isFalse => cases hv
      rename_i h
      cases hv
      rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
    rw [this]; rfl
  · rename_i d a b
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => shuf_inv hM (hg _ k hk) hv hh) ht, rfl⟩
    show (shufOf ((toV g st).get a) ((toV g st).get b)).map ((toV g st).set d) = _
    rw [show shufOf ((toV g st).get a) ((toV g st).get b) = some v.t from shufA_t hv, toV_upd]; rfl
  · rename_i d a n
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hn
    rw [ite_eq_left hn] at ht
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => shr_inv hB hk (hg _ k hk) hv hh) ht, rfl⟩
    show (if n.toNat < 64 then some ((toV g st).set d (shrOf ((toV g st).get a) n.toNat)) else none) = _
    rw [ite_eq_left hn, toV_upd]
    rw [shrA_t hv]; rfl
  · rename_i d a n
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    refine ⟨?_, upd_inv hg d _ (fun _ k hk => shl_inv (hg _ k hk)) (by rw [ite_eq_left hn] at ht; exact ht), rfl⟩
    show (if n.toNat < 64 then some ((toV g st).set d (.shl ((toV g st).get a) n.toNat)) else none) = _
    rw [ite_eq_left hn, toV_upd]; rfl
  · rename_i d a n
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hn
    rw [ite_eq_left hn] at ht
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => sra_inv (hg _ k hk) hv hh) ht, rfl⟩
    show (if n.toNat < 64 then some ((toV g st).set d (.sra ((toV g st).get a) n.toNat)) else none) = _
    rw [ite_eq_left hn, toV_upd]
    unfold sraA at hv
    split at hv
    · cases hv; rfl
    · cases hv
  · rename_i d a
    cases e
    exact ⟨congrArg some (toV_upd g st d _).symm, upd_inv hg d _ (fun _ k hk => hg _ k hk) ht, rfl⟩
  · rename_i h d a b
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg d v (fun hh k hk => (mad_inv hB hk hM (hg _ k hk) (hg _ k hk) (hg _ k hk) hv hh).2) ht, rfl⟩
    show some ((toV g st).set d (.mad h ((toV g st).get d) ((toV g st).get a) ((toV g st).get b))) = _
    rw [toV_upd, madA_t hv]; rfl

theorem vop_inv (hB : EnvOK s₀ B) (hM : 1 ≤ M) {id : Nat} {o : VOp} {g g' : Nat → AV}
    {st st' : List (Nat × AV)} (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (e : (vopA M id o).app g st = some (g', st')) (ht : tr id = (g' (Act.dst (vopA M id o))).t) :
    (toV g st).vop o = some (toV g' st') ∧ (∀ r k, k < 4 → Inv s₀ B M tr (g' r) k) ∧ st' = st := by
  unfold vopA at e ht
  split at e
  case h_5 => cases e
  · rename_i op d a b
    simp only at ht
    split at e
    case isTrue => cases e
    rename_i hop
    rw [ite_eq_right hop] at ht
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    have hd : tr id = v.t := by
      rw [ht]; show (VG.SymRun.upd g (vi (.lo d)) v (vi (.lo d))).t = _
      unfold VG.SymRun.upd; rw [Nat.beq_eq.mpr rfl]; rfl
    refine ⟨?_, upd_inv hg _ v (fun hh k hk => (binA_inv hM (hg _ k hk) (hg _ k hk) hv hh).2) ht, rfl⟩
    have h1 := (binA_inv hM (hg _ 0 (by decide)) (hg _ 0 (by decide)) hv hd).1
    have e1 : (toV g st).vop (.vbin op .l256 d a b) = (binT op (g (vi (.lo a))).t (g (vi (.lo b))).t).map ((toV g st).set (.lo d)) := by
      cases op <;> first | rfl | exact absurd rfl hop
    rw [e1, h1, toV_upd]; rfl
  · rename_i d a n
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hn
    rw [ite_eq_left hn] at ht
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    refine ⟨?_, upd_inv hg _ v (fun hh k hk => shr_inv hB hk (hg _ k hk) hv hh) ht, rfl⟩
    show (if n.toNat < 64 then some ((toV g st).set (.lo d) (shrOf ((toV g st).get (.lo a)) n.toNat)) else none) = _
    rw [ite_eq_left hn, toV_upd]
    rw [shrA_t hv]; rfl
  · rename_i d a n
    simp only at ht
    split at e
    case isFalse => cases e
    rename_i hn
    cases e
    refine ⟨?_, upd_inv hg _ _ (fun _ k hk => shl_inv (hg _ k hk)) (by rw [ite_eq_left hn] at ht; exact ht), rfl⟩
    show (if n.toNat < 64 then some ((toV g st).set (.lo d) (.shl ((toV g st).get (.lo a)) n.toNat)) else none) = _
    rw [ite_eq_left hn, toV_upd]; rfl
  · rename_i d a
    cases e
    exact ⟨congrArg some (toV_upd g st _ _).symm, upd_inv hg _ _ (fun _ k hk => hg _ k hk) ht, rfl⟩

theorem binS_inv {P : Par} {id : Nat} {op : VBinOp} {m : MemOp} {g : Nat → AV} {st : List (Nat × AV)} {x v : AV} (hM : 1 ≤ M)
    (hx : ∀ k, k < 4 → Inv s₀ B M tr x k) (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k)
    (e : binS P M id op m st x = some v) (ht : tr id = v.t) :
    ((toV g st).src P m).bind (binT op x.t) = some v.t ∧ ∀ k, k < 4 → Inv s₀ B M tr v k := by
  unfold binS at e
  obtain ⟨bo, hbo, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨t, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h1, e', h2, rfl⟩ := srcS_inv (g := g) hv
    rw [h1]
    exact ⟨(binA_inv hM (hx 0 (by decide)) (hst e' h2 0 (by decide)) e ht).1, fun k hk => (binA_inv hM (hx k hk) (hst e' h2 k hk) e ht).2⟩
  · rename_i h1
    split at e
    case isFalse => cases e
    rename_i h2
    obtain ⟨t, ht', e3⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h2, rfl⟩ := h2
    unfold VSym.src
    rw [hbo]
    simp only [Option.bind_some]
    rw [ite_eq_right h1, ite_eq_left h2, ht']
    exact ⟨congrArg some (addK_inv (by decide) (hx 0 (by decide)) e3 ht).1.symm, fun k hk => (addK_inv hk (hx k hk) e3 ht).2⟩

/-- A step, of registers and stores whose values are right. -/
theorem step_inv {P : Par} (hB : EnvOK s₀ B) (hM : 1 ≤ M) {id : Nat} {i : Instr} {g g' : Nat → AV}
    {st st' : List (Nat × AV)} (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) (e : (actA P M (id, i)).app g st = some (g', st'))
    (ht : tr id = (g' (Act.dst (actA P M (id, i)))).t) :
    (toV g st).step P i = some (toV g' st') ∧ (∀ r k, k < 4 → Inv s₀ B M tr (g' r) k) ∧
      ∀ e ∈ st', ∀ k, k < 4 → Inv s₀ B M tr e.2 k := by
  unfold actA at e ht
  simp only at e ht
  split at e
  case h_9 => cases e
  · obtain ⟨h1, h2, rfl⟩ := eop_inv hB hM hg e ht
    exact ⟨h1, h2, hst⟩
  · rename_i d m
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    obtain ⟨h1, h2⟩ := srcA_inv (g := g) hst hv
    refine ⟨?_, upd_inv hg d v h2 ht, hst⟩
    show ((toV g st).src P m).map (fun t => (toV g st).set d t) = _
    rw [h1, toV_upd]; rfl
  · rename_i h d a m
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, ⟨t, hv, hv2⟩, rfl, rfl⟩ := e
    obtain ⟨h1, e', h2, rfl⟩ := srcS_inv (g := g) hv
    refine ⟨?_, upd_inv hg d v (fun hh k hk => (mad_inv hB hk hM (hg _ k hk) (hg _ k hk) (hst e' h2 k hk) hv2 hh).2) ht, hst⟩
    show ((toV g st).src P m).map (fun t => (toV g st).set d (.mad h ((toV g st).get d) ((toV g st).get a) t)) = _
    rw [h1, toV_upd, madA_t hv2]; rfl
  · rename_i m r
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, ⟨bo, hbo, hv⟩, rfl, rfl⟩ := e
    split at hv
    case isFalse => cases hv
    rename_i hh
    cases hv
    refine ⟨?_, hg, fun e he => ?_⟩
    · show (baseOff m).bind (fun bo => if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then
        some { toV g st with st := (bo.2, (toV g st).get r) :: (toV g st).st } else none) = _
      rw [hbo]
      exact ite_eq_left hh
    · rcases List.mem_cons.1 he with rfl | he
      · exact hg _
      · exact hst e he
  · obtain ⟨h1, h2, rfl⟩ := vop_inv hB hM hg e ht
    exact ⟨h1, h2, hst⟩
  · rename_i op d a m
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    have hd : tr id = v.t := by
      rw [ht]; show (VG.SymRun.upd g (vi (.lo d)) v (vi (.lo d))).t = _
      unfold VG.SymRun.upd; rw [Nat.beq_eq.mpr rfl]; rfl
    obtain ⟨h1, h2⟩ := binS_inv (g := g) hM (hg _) hst hv hd
    refine ⟨?_, upd_inv hg _ v (fun _ => h2) ht, hst⟩
    show ((toV g st).src P m).bind (fun t => (binT op (g (vi (.lo a))).t t).map ((toV g st).set (.lo d))) = _
    rw [toV_upd]
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.1 h1
    rw [e1]
    show (binT op (g (vi (.lo a))).t t).map _ = _
    rw [e2]; rfl
  · rename_i d m
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, hv, rfl, rfl⟩ := e
    obtain ⟨h1, h2⟩ := srcA_inv (g := g) hst hv
    refine ⟨?_, upd_inv hg _ v h2 ht, hst⟩
    show ((toV g st).src P m).map (fun t => (toV g st).set (.lo d) t) = _
    rw [h1, toV_upd]; rfl
  · rename_i m r
    simp only [VG.SymRun.Act.app, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨v, ⟨bo, hbo, hv⟩, rfl, rfl⟩ := e
    split at hv
    case isFalse => cases hv
    rename_i hh
    cases hv
    refine ⟨?_, hg, fun e he => ?_⟩
    · show (baseOff m).bind (fun bo => if bo.1 = .rdi ∧ bo.2 % 32 = P.al ∧ bo.2 + 32 ≤ P.win ∧ inZ P.zs bo.2 = true then
        some { toV g st with st := (bo.2, (toV g st).get (.lo r)) :: (toV g st).st } else none) = _
      rw [hbo]
      exact ite_eq_left hh
    · rcases List.mem_cons.1 he with rfl | he
      · exact hg _
      · exact hst e he

/-! ### The whole run -/

open VG.SymRun (exec Tree)

/-- The instructions of a block, numbered from `n`. -/
noncomputable def num (n : Nat) (is : List Instr) : List (Nat × Instr) :=
  List.rec (motive := fun _ => Nat → List (Nat × Instr)) (fun _ => []) (fun i _ ih n => (n, i) :: ih (Nat.succ n)) is n

/-- `tr` gives the terms of the instructions' numbers. -/
def Tr (P : Par) (M : Nat) (tr : Nat → T) : List (Nat × Instr) → (Nat → AV) → List (Nat × AV) → Prop
  | [], _, _ => True
  | p :: ps, g, st => ∀ g' st', (actA P M p).app g st = some (g', st') →
    tr p.1 = (g' (Act.dst (actA P M p))).t ∧ Tr P M tr ps g' st'

theorem tr_exists (P : Par) (M : Nat) : ∀ (is : List Instr) (n : Nat) (tr₀ : Nat → T) (g : Nat → AV) (st : List (Nat × AV)),
    ∃ tr, Tr P M tr (num n is) g st ∧ ∀ m, m < n → tr m = tr₀ m
  | [], _, tr₀, _, _ => ⟨tr₀, trivial, fun _ _ => rfl⟩
  | i :: is, n, tr₀, g, st => by
    cases e : (actA P M (n, i)).app g st with
    | none => exact ⟨tr₀, fun g' st' h => (by rw [show (actA P M (n, i)).app g st = none from e] at h; cases h), fun _ _ => rfl⟩
    | some p =>
      obtain ⟨tr, h1, h2⟩ := tr_exists P M is (n + 1)
        (fun m => if m = n then (p.1 (Act.dst (actA P M (n, i)))).t else tr₀ m) p.1 p.2
      refine ⟨tr, fun g' st' h => ?_, fun m hm => (h2 m (by omega)).trans (ite_eq_right (by omega))⟩
      rw [show (actA P M (n, i)).app g st = some p from e] at h
      cases h
      exact ⟨(h2 n (by omega)).trans (ite_eq_left rfl), h1⟩

theorem run_inv {P : Par} (hB : EnvOK s₀ B) (hM : 1 ≤ M) : ∀ (is : List Instr) (n : Nat) {g g' : Nat → AV}
    {st st' : List (Nat × AV)}, (∀ r k, k < 4 → Inv s₀ B M tr (g r) k) →
    (∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) → Tr P M tr (num n is) g st →
    exec (actA P M) (num n is) g st = some (g', st') →
    (toV g st).run P is = some (toV g' st') ∧ (∀ r k, k < 4 → Inv s₀ B M tr (g' r) k) ∧ ∀ e ∈ st', ∀ k, k < 4 → Inv s₀ B M tr e.2 k
  | [], _, _, _, _, _, hg, hst, _, e => by cases e; exact ⟨rfl, hg, hst⟩
  | i :: is, n, g, g', st, st', hg, hst, ht, e => by
    obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1
      (show ((actA P M (n, i)).app g st).bind (fun p => exec (actA P M) (num (n + 1) is) p.1 p.2) = _ from e)
    obtain ⟨ht1, ht2⟩ := ht p.1 p.2 e1
    obtain ⟨h1, h2, h3⟩ := step_inv hB hM hg hst e1 ht1
    obtain ⟨h4, h5⟩ := run_inv hB hM is (n + 1) h2 h3 ht2 e2
    refine ⟨?_, h5⟩
    show ((toV g st).step P i).bind (fun σ => σ.run P is) = _
    rw [h1]; exact h4

/-- The register `r`, whose bounds are the same in each lane. -/
noncomputable def av0 (l h : Nat → Int) (r : Nat) : AV := ⟨.reg r, r, 0, [(kIn r, 1)], ivLeaf (l r) (h r), 1, r⟩

/-- Bounds that are the same in each lane, of the registers. -/
def bnds (l h : Nat → Int) : Bnds := ⟨fun r _ => l r, fun r _ => h r, fun _ _ _ => -2 ^ 64, fun _ _ _ => 2 ^ 64⟩

theorem eactA_below (M id : Nat) (o : EOp) : (eactA M id o).Below (2 ^ 5) := by
  unfold eactA
  split <;> (try split) <;> first
    | trivial | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩
    | exact ⟨vi_lt _, vi_lt _, vi_lt _, vi_lt _⟩

theorem vopA_below (M id : Nat) (o : VOp) : (vopA M id o).Below (2 ^ 5) := by
  unfold vopA
  split <;> (try split) <;> first
    | trivial | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩

theorem actA_below (P : Par) (M : Nat) (p : Nat × Instr) : (actA P M p).Below (2 ^ 5) := by
  unfold actA
  split <;> first
    | trivial | exact eactA_below _ _ _ | exact vopA_below _ _ _ | exact vi_lt _ | exact ⟨vi_lt _, vi_lt _⟩ | exact ⟨vi_lt _, vi_lt _, vi_lt _⟩

/-- `k v`, with `v` evaluated: its term's head is. -/
noncomputable def AV.seq {β : Type} (v : AV) (k : AV → β) : β :=
  AV.rec (motive := fun _ => β) (fun t id sh lf iv mc mi => t.seq fun t => k ⟨t, id, sh, lf, iv, mc, mi⟩) v

theorem AV.seq_eq {β : Type} (v : AV) (k : AV → β) : v.seq k = k v := T.seq_eq _ _

/-- The bits of the first limb, for limbs of `W` bits, and of 48 past them. -/
noncomputable def wd (W : List Nat) : Nat := List.rec 48 (fun w _ _ => w) W
/-- Those of the limbs after the first. -/
noncomputable def wtl (W : List Nat) : List Nat := List.rec [] (fun _ W _ => W) W

/-- The sum of the registers' forms, each times two to the bits of the limbs before. -/
noncomputable def sumA (W R : List Nat) (t : Tree AV) : LF :=
  List.rec (motive := fun _ => List Nat → LF) (fun _ => [])
    (fun r _ ih W => t.get r fun v => LF.add v.lf (LF.smul (2 ^ wd W) (ih (wtl W)))) R W

/-- Whether every coefficient is a multiple of `M`. -/
noncomputable def allM (M : Nat) (a : LF) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => bif Nat.beq (Nat.mod x.2 M) 0 then ih else false) a

/-- Whether bounds, with `ivO` added, are within `[lo, hi]`. -/
noncomputable def within (lo hi : Nat) (x : Option (Nat × Nat)) : Bool :=
  Option.rec false (fun p => bif Nat.ble lo p.1 then Nat.ble p.2 hi else false) x

/-- Whether the registers `R` stand for the negation of `neg`, modulo `M`, within `[lo, hi]` (with `ivO` added). -/
noncomputable def chk (M : Nat) (neg : LF) (W R : List Nat) (lo hi : Nat) (t : Tree AV) : Option Unit :=
  bif allM M (LF.add (sumA W R t) neg) then
    (bif List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within lo hi v.iv) then ih else false) R then some () else none)
  else none

/-- The check of a block. -/
noncomputable def check (P : Par) (M : Nat) (l h : Nat → Int) (neg : LF) (W R : List Nat) (lo hi : Nat) (is : List Instr) : Option Unit :=
  SymRun.run AV.seq (actA P M) (num 32 is) (Tree.ofFn 5 fun r => av0 l h (r % 32)) [] fun t _ => chk M neg W R lo hi t

/-- The sum of `f r` for the `r` in `R`, each times two to the bits of the limbs before, of which there are `W`. -/
noncomputable def sumL (W : List Nat) (f : Nat → Int) : List Nat → Int
  | [] => 0
  | r :: R => f r + 2 ^ wd W * sumL (wtl W) f R

theorem sumL_congr {f g : Nat → Int} : ∀ {W R : List Nat}, (∀ r ∈ R, f r = g r) → sumL W f R = sumL W g R
  | _, [], _ => rfl
  | W, r :: R, h => by
    show f r + 2 ^ wd W * sumL (wtl W) f R = g r + 2 ^ wd W * sumL (wtl W) g R
    rw [h r List.mem_cons_self, sumL_congr fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem pow_cast (n : Nat) : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp

theorem allM_ok {M : Nat} {v : Nat → Int} : ∀ {a : LF}, allM M a = true → (M : Int) ∣ ev v a
  | [], _ => Int.dvd_zero _
  | x :: a, h => by
    have h : (bif Nat.beq (Nat.mod x.2 M) 0 then allM M a else false) = true := h
    cases e : Nat.beq (Nat.mod x.2 M) 0 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      have e : x.2 % M = 0 := Nat.beq_eq.mp e
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero e))) (allM_ok h)


theorem av0_inv {l h : Nat → Int} {r : Nat} (hr : r < 32) (ht : tr r = .reg r) :
    Inv s₀ (bnds l h) M tr (av0 l h r) k := by
  refine ⟨fun _ h => h, ?_, ?_, fun _ => ?_, fun h => absurd hr (Nat.not_lt.2 (Nat.le_trans (by decide) h))⟩
  · show _ = (tr r).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]; rfl
  · refine dvd_eq (Int.dvd_zero _) ?_
    show (envOf s₀).v r k - ev _ [(kIn r, 1)] = 0
    simp only [ev, val_in hr]; omega
  · show _ = (1 : Int) * _
    rw [Int.one_mul]; rfl

theorem sumA_ok {t : Tree AV} {g : Nat → AV} (ht : t.Holds 5 g) (hg : ∀ r, Inv s₀ B M tr (g r) k) :
    ∀ W R : List Nat, (∀ r ∈ R, r < 32) → (M : Int) ∣ sumL W (fun r => (g r).t.int (envOf s₀) k) R -
      ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) (sumA W R t)
  | _, [], _ => Int.dvd_zero _
  | W, r :: R, hR => by
    have ih := sumA_ok ht hg (wtl W) R fun r h => hR r (List.mem_cons_of_mem _ h)
    have e : sumA W (r :: R) t = LF.add (g r).lf (LF.smul (2 ^ wd W) (sumA (wtl W) R t)) :=
      Tree.get_eq 5 ht (hR r List.mem_cons_self) fun v => LF.add v.lf (LF.smul (2 ^ wd W) (sumA (wtl W) R t))
    rw [e, ev_add, ev_smul]
    exact dvd_eq (Int.dvd_add (hg r).lf (Int.dvd_mul_of_dvd_right (b := 2 ^ wd W) ih)) (by
      show (g r).t.int _ k + 2 ^ wd W * sumL _ _ R - (_ + ((2 ^ wd W : Nat) : Int) * _) = _
      rw [Int.mul_sub, pow_cast]; omega)

theorem within_ok {lo hi : Nat} {x : Option (Nat × Nat)} (h : within lo hi x = true) : ∃ p, x = some p ∧ lo ≤ p.1 ∧ p.2 ≤ hi := by
  cases x with
  | none => cases h
  | some p =>
    have h : (bif Nat.ble lo p.1 then Nat.ble p.2 hi else false) = true := h
    cases e : Nat.ble lo p.1 with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact ⟨p, rfl, Nat.ble_eq.mp e, Nat.ble_eq.mp h⟩

/-- The registers at first. -/
theorem srel0 (P : Par) (l h : Nat → Int) (s₀ : State) : SRel P (toV (fun r => av0 l h (r % 32)) []) s₀ s₀ :=
  ⟨fun r k hk => by
    show _ = (T.reg (vi r % 32)).eval s₀ k
    rw [Nat.mod_eq_of_lt (vi_lt r)]
    exact (SRel.init P s₀).reg r k hk, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- What `chk` says of the registers after a run. -/
theorem chk_ok {P : Par} {neg : LF} {W R : List Nat} {lo hi : Nat} {s : State} {t : Tree AV} {g : Nat → AV} {st : List (Nat × AV)}
    (hB : EnvOK s₀ B) (hR : ∀ r ∈ R, r < 32) (hlo : ivO - 2 ^ 63 ≤ lo) (hhi : hi < ivO + 2 ^ 63) (h2 : t.Holds 5 g)
    (h5 : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k) (hs : SRel P (toV g st) s₀ s) (h3 : chk M neg W R lo hi t = some ()) (hk : k < 4) :
    ((M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) neg) ∧
      ∀ r ∈ R, (lo : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi : Int) - ivO := by
  unfold chk at h3
  cases c1 : allM M (LF.add (sumA W R t) neg) with
  | false => rw [c1] at h3; cases h3
  | true =>
    rw [c1] at h3
    cases c2 : (List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within lo hi v.iv) then ih else false) R : Bool) with
    | false => rw [c2] at h3; cases h3
    | true =>
      have hb : ∀ r ∈ R, (envOf s).v r k = (g r).t.int (envOf s₀) k ∧ (lo : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi : Int) - ivO := by
        clear h3 c1
        induction R with
        | nil => exact fun _ h => absurd h List.not_mem_nil
        | cons r R ih =>
          have c2 : (bif t.get r (fun v => within lo hi v.iv) then
            List.rec (motive := fun _ => Bool) true (fun r _ ih => bif t.get r (fun v => within lo hi v.iv) then ih else false) R else false) = true := c2
          have hr := hR r List.mem_cons_self
          rw [SymRun.Tree.get_eq 5 h2 hr] at c2
          cases c3 : within lo hi (g r).iv with
          | false => rw [c3] at c2; cases c2
          | true =>
            rw [c3] at c2
            intro r' h'
            rcases List.mem_cons.1 h' with rfl | h'
            · obtain ⟨p, e1, e2, e3⟩ := within_ok c3
              obtain ⟨y, hy, r1, r2⟩ := T.ivN_ok _ _ k ((h5 r' k hk).iv _ e1)
              obtain ⟨e4, l1, l2⟩ := iv_ok hB _ k y hk hy
              have hq : (envOf s).v r' k = (g r').t.int (envOf s₀) k := by
                show (qv s (VG.Impl.Rsa.X86_64.CrtIfma.vreg r') k).toInt = _
                rw [hs.reg _ k hk]
                refine R64.int (by simp only [toV, vi_vreg r' hr]; exact e4) ?_ ?_
                · unfold ivO at *; omega_using [l1, r1, e2, hlo]
                · unfold ivO at *; omega_using [l2, r2, e3, hhi]
              refine ⟨hq, ?_, ?_⟩ <;> rw [hq]
              · omega_using [l1, r1, e2]
              · omega_using [l2, r2, e3]
            · exact ih (fun r h => hR r (List.mem_cons_of_mem _ h)) c2 r' h'
      refine ⟨?_, fun r hr => (hb r hr).2⟩
      have a1 := sumA_ok h2 (fun r => h5 r k hk) W R hR
      have a2 := allM_ok (v := val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) c1
      rw [ev_add] at a2
      rw [sumL_congr fun r hr => (hb r hr).1]
      exact dvd_eq (Int.dvd_add a1 a2) (by omega)

/-- What a checked block does: modulo `M`, the registers `R` are, as limbs, the negation of `neg`, within the bounds. -/
theorem check_wp {P : Par} {M : Nat} (hM : 1 ≤ M) {l h : Nat → Int} {neg : LF} {W R : List Nat} {lo hi : Nat}
    {is : List Instr} {s₀ : State} (hc : Ctx P s₀) (hB : EnvOK s₀ (bnds l h)) (hR : ∀ r ∈ R, r < 32)
    (hlo : ivO - 2 ^ 63 ≤ lo) (hhi : hi < ivO + 2 ^ 63) (e : check P M l h neg W R lo hi is = some ()) :
    WP isa (.block is) s₀ fun s => ∃ σ, SRel P σ s₀ s ∧ ∀ k, k < 4 →
      (∃ V, (M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ev (val (fun i => (envOf s₀).v i k) V) neg) ∧
      ∀ r ∈ R, (lo : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi : Int) - ivO := by
  obtain ⟨g, st, t, h1, h2, h3⟩ := SymRun.run_sound AV.seq_eq (actA_below P M) (num 32 is) (SymRun.Tree.holds_ofFn 5 fun r => av0 l h (r % 32)) e
  obtain ⟨tr, ht, ht0⟩ := tr_exists P M is 32 .reg (fun r => av0 l h (r % 32)) []
  obtain ⟨h4, h5, -⟩ := run_inv (tr := tr) (M := M) hB hM is 32
    (fun r k hk => av0_inv (Nat.mod_lt r (by decide)) (ht0 _ (Nat.mod_lt r (by decide)))) (fun _ h => absurd h List.not_mem_nil) ht h1
  refine WP.mono (srun_ok hc is (srel0 P l h s₀) h4) fun s hs => ⟨_, hs, fun k hk => ?_⟩
  obtain ⟨a, b⟩ := chk_ok hB hR hlo hhi h2 h5 hs h3 hk
  exact ⟨⟨_, a⟩, b⟩

/-! ### Values in memory -/

/-- The limb of number `32 + i` that is `i` slots after `o`, within `±u`. -/
noncomputable def memA (u : Nat) (o i : Nat) : AV :=
  ⟨.ld .rdi (Nat.add o (Nat.mul 32 i)), Nat.add 32 i, 0, [(kQ (Nat.add 32 i) 0, 1)], ivLeaf (-u) u, 0, 0⟩

/-- The `n` slots from `o`. -/
noncomputable def memS (u o n : Nat) : List (Nat × AV) := (List.range n).map fun i => (Nat.add o (Nat.mul 32 i), memA u o i)

/-- The terms of the first numbers. -/
def tr0 (o m : Nat) : T := bif Nat.blt m 32 then .reg m else .ld .rdi (o + 32 * (m - 32))

/-- Bounds of the registers and of these slots. -/
def bndM (l h : Nat → Int) (u o n : Nat) : Bnds :=
  ⟨fun r _ => l r, fun r _ => h r, fun b d _ => if b = .rdi ∧ ∃ i < n, d = o + 32 * i then -u else -2 ^ 64,
    fun b d _ => if b = .rdi ∧ ∃ i < n, d = o + 32 * i then u else 2 ^ 64⟩

theorem memA_inv {l h : Nat → Int} {u o n i : Nat} (hi : i < n) (ht : tr (32 + i) = tr0 o (32 + i)) :
    Inv s₀ (bndM l h u o n) M tr (memA u o i) k := by
  have e : tr0 o (32 + i) = .ld .rdi (o + 32 * i) := by
    unfold tr0
    rw [show Nat.blt (32 + i) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega, Nat.add_sub_cancel_left]; rfl
  rw [e] at ht
  have hh : Reg.rdi = Reg.rdi ∧ ∃ j < n, o + 32 * i = o + 32 * j := ⟨rfl, i, hi, rfl⟩
  refine ⟨?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (show ¬ 64 ≤ 0 by decide)⟩
  · intro p hp
    show ivLeaf (if Reg.rdi = .rdi ∧ ∃ j < n, o + 32 * i = o + 32 * j then _ else _) (if Reg.rdi = .rdi ∧ ∃ j < n, o + 32 * i = o + 32 * j then _ else _) = _
    rw [ite_eq_left hh, ite_eq_left hh]; exact hp
  · show _ = (tr (32 + i)).int _ k * 2 ^ 0
    rw [ht, Int.pow_zero, Int.mul_one]; rfl
  · refine dvd_eq (Int.dvd_zero _) ?_
    show (T.ld .rdi (o + 32 * i)).int _ k - ev _ [(kQ (32 + i) 0, 1)] = 0
    simp only [ev, val_q (show 0 < 64 by decide)]
    rw [ht, Int.pow_zero, Int.ediv_one]; omega

theorem qword256_ext {v w : BitVec 256} (h : ∀ k < 4, qword256 v k = qword256 w k) : v = w := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := congrArg (fun x => x.getLsbD (i % 64)) (h (i / 64) (by omega))
  simp only [qword256, BitVec.getLsbD_extractLsb', show i % 64 < 64 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at this
  rwa [Nat.div_add_mod] at this

theorem av0_inv' {l h : Nat → Int} {u o n r : Nat} (hr : r < 32) (ht : tr r = .reg r) : Inv s₀ (bndM l h u o n) M tr (av0 l h r) k :=
  let i := av0_inv (s₀ := s₀) (M := M) (k := k) (l := l) (h := h) hr ht
  ⟨fun _ h => h, i.id, i.lf, i.mono, i.quo⟩

/-- What memory has, written to it. -/
theorem stores_ld (s₀ : State) (o : Nat) : ∀ l : List Nat, stores s₀ (l.map fun i => (o + 32 * i, T.ld .rdi (o + 32 * i))) = s₀.mem
  | [] => rfl
  | i :: l => by
    show (stores s₀ (l.map _)).writeW _ _ = _
    rw [stores_ld s₀ o l]
    generalize ha : s₀.gpr .rdi + BitVec.ofNat 64 (o + 32 * i) = a
    have e : (T.ld .rdi (o + 32 * i)).val s₀ = s₀.mem.readW a 256 := by
      refine qword256_ext fun k hk => ?_
      have r1 := readW_extract s₀.mem a (w := 256) (k := 8 * k) (n := 8) (by omega)
      rw [qword256_val s₀ _ hk, qword256, show 64 * k = 8 * (8 * k) by omega, r1, ← ha, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    rw [e]
    have h := Mem.eq_write_read (m := s₀.mem) (m' := s₀.mem) (a := a) (n := 32) fun _ _ => rfl
    exact h.symm

/-- The sum of `c V (32 + i)`, as `linR`. -/
noncomputable def linM (c : Nat) (W : List Nat) (n : Nat) : LF :=
  List.rec (motive := fun _ => List Nat → LF) (fun _ => []) (fun i _ ih W => LF.add [(kQ (Nat.add 32 i) 0, c)] (LF.smul (2 ^ wd W) (ih (wtl W)))) (List.range n) W

theorem linM_ok {x V : Nat → Int} (c : Nat) : ∀ {W R : List Nat}, ev (val x V)
    (List.rec (motive := fun _ => List Nat → LF) (fun _ => []) (fun i _ ih W => LF.add [(kQ (Nat.add 32 i) 0, c)] (LF.smul (2 ^ wd W) (ih (wtl W)))) R W) =
      c * sumL W (fun i => V (32 + i)) R
  | _, [] => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | W, i :: R => by
    show ev (val x V) (LF.add [(kQ (Nat.add 32 i) 0, c)] (LF.smul (2 ^ wd W) _)) = c * (V (32 + i) + 2 ^ wd W * sumL (wtl W) _ R)
    rw [ev_add, ev_smul, linM_ok c, pow_cast]
    simp only [ev]
    rw [val_q (by decide), Int.pow_zero, Int.ediv_one, show Nat.add 32 i = 32 + i from rfl]
    grind

/-! ### Products of halves

Where numbers are multiplied as halves, of `log₂ D` bits, a block first splits them and then works with the halves. `checkM`
checks both: the halves stand for the operands, and the result for the sum of the products of these halves. -/

/-- `c` of the value at a place: a register, or (from `32`) what was stored in the working space. -/
noncomputable def placeA {β : Type} (t : Tree AV) (st : List (Nat × AV)) (p : Nat) (c : AV → Option β) : Option β :=
  bif Nat.blt p 32 then t.get p c else Option.rec none c (lookA st (Nat.sub p 32))

/-- `c` of the form of the number whose halves are at the places, and of their numbers. -/
noncomputable def halvesA {β : Type} (D : Nat) (t : Tree AV) (st : List (Nat × AV)) (ps : List Nat) : (LF → List Nat → Option β) → Option β :=
  List.rec (motive := fun _ => (LF → List Nat → Option β) → Option β) (fun c => c [] [])
    (fun p _ ih c => placeA t st p fun v =>
      bif Nat.beq v.sh 0 then (bif Nat.blt v.id 4096 then ih fun f I => c (LF.add v.lf (LF.smul D f)) (v.id :: I) else none) else none) ps

/-- `c` of the numbers of the halves at the places, if they stand for the negation of `neg`. -/
noncomputable def splitA {β : Type} (D M : Nat) (neg : LF) (t : Tree AV) (st : List (Nat × AV)) (ps : List Nat) (c : List Nat → Option β) : Option β :=
  halvesA D t st ps fun f I => bif allM M (LF.add f neg) then c I else none

/-- `c` times the number of the halves numbered `I`, times that numbered `i`. -/
noncomputable def rowH (D c i : Nat) (J : List Nat) : LF :=
  List.rec (motive := fun _ => LF) [] (fun j _ ih => LF.add [(kM (min i j) (max i j), c)] (LF.smul D ih)) J

/-- `c` times the numbers of the halves numbered `I` and `J`. -/
noncomputable def mulH (D c : Nat) (I J : List Nat) : LF :=
  List.rec (motive := fun _ => LF) [] (fun i _ ih => LF.add (rowH D c i J) (LF.smul D ih)) I

/-- The check of `is ++ js`, where `is` splits the negations of `n1` and `n2` into halves at `p1` and `p2`, and `js` multiplies these.
The first stores are the `n` slots from `o`, within `±u`. -/
noncomputable def checkM (D : Nat) (P : Par) (M : Nat) (l h : Nat → Int) (u o n : Nat) (n1 : LF) (p1 : List Nat) (n2 : LF) (p2 : List Nat) (W R : List Nat) (lo hi : Nat)
    (is js : List Instr) : Option Unit :=
  SymRun.run AV.seq (actA P M) (num (Nat.add 32 n) is) (Tree.ofFn 5 fun r => av0 l h (r % 32)) (memS u o n) fun t st =>
    splitA D M n1 t st p1 fun I => splitA D M n2 t st p2 fun J =>
      SymRun.run AV.seq (actA P M) (num (Nat.add (Nat.add 32 n) is.length) js) t st fun t _ => chk M (mulH D (Nat.sub M 1) I J) W R lo hi t

/-- The number of the halves numbered `I`. -/
def numH (D : Nat) (V : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: I => V i + D * numH D V I

theorem rowH_ok {x V : Nat → Int} {D : Nat} (c : Nat) {i : Nat} (hi : i < 4096) : ∀ {J : List Nat}, (∀ j ∈ J, j < 4096) →
    ev (val x V) (rowH D c i J) = c * (V i * numH D V J)
  | [], _ => by show (0 : Int) = c * (V i * 0); rw [Int.mul_zero, Int.mul_zero]
  | j :: J, h => by
    have hj := h j List.mem_cons_self
    show ev (val x V) (LF.add [(kM (min i j) (max i j), c)] (LF.smul D (rowH D c i J))) = c * (V i * (V j + D * numH D V J))
    rw [ev_add, ev_smul, rowH_ok c hi fun j h' => h j (List.mem_cons_of_mem _ h')]
    simp only [ev]
    rw [val_m (by omega), min_max_mul]
    grind

theorem mulH_ok {x V : Nat → Int} {D : Nat} (c : Nat) {J : List Nat} (h' : ∀ j ∈ J, j < 4096) : ∀ {I : List Nat}, (∀ i ∈ I, i < 4096) →
    ev (val x V) (mulH D c I J) = c * (numH D V I * numH D V J)
  | [], _ => by show (0 : Int) = c * (0 * _); rw [Int.zero_mul, Int.mul_zero]
  | i :: I, h => by
    show ev (val x V) (LF.add (rowH D c i J) (LF.smul D (mulH D c I J))) = c * ((V i + D * numH D V I) * numH D V J)
    rw [ev_add, ev_smul, rowH_ok c (h i List.mem_cons_self) h', mulH_ok c h' fun i h' => h i (List.mem_cons_of_mem _ h')]
    grind

theorem placeA_ok {β : Type} {t : Tree AV} {g : Nat → AV} {st : List (Nat × AV)} (ht : t.Holds 5 g) (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) {p : Nat} {c : AV → Option β} {b : β} (h : placeA t st p c = some b) :
    ∃ v, c v = some b ∧ ∀ k, k < 4 → Inv s₀ B M tr v k := by
  unfold placeA at h
  cases hp : Nat.blt p 32 with
  | true =>
    rw [hp] at h
    have h : t.get p c = some b := h
    rw [Tree.get_eq 5 ht (Nat.blt_eq.mp hp)] at h
    exact ⟨_, h, hg p⟩
  | false =>
    rw [hp] at h
    cases hv : lookA st (Nat.sub p 32) with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      obtain ⟨-, e, he, rfl⟩ := look_map hv
      exact ⟨_, h, hst e he⟩

theorem halvesA_ok {β : Type} {D : Nat} {t : Tree AV} {g : Nat → AV} {st : List (Nat × AV)} (ht : t.Holds 5 g) (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) : ∀ {ps : List Nat} {c : LF → List Nat → Option β} {b : β}, halvesA D t st ps c = some b →
    ∃ f I, c f I = some b ∧ (∀ i ∈ I, i < 4096) ∧ ∀ k, k < 4 → (M : Int) ∣ numH D (fun i => (tr i).int (envOf s₀) k) I -
      ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) f
  | [], _, _, h => ⟨[], [], h, fun _ h => absurd h List.not_mem_nil, fun _ _ => Int.dvd_zero _⟩
  | p :: ps, c, b, h => by
    obtain ⟨v, h, hv⟩ := placeA_ok ht hg hst h
    cases h1 : Nat.beq v.sh 0 with
    | false => rw [h1] at h; cases h
    | true =>
      cases h2 : Nat.blt v.id 4096 with
      | false => rw [h1, h2] at h; cases h
      | true =>
        rw [h1, h2] at h
        obtain ⟨f, I, h, hI, hf⟩ := halvesA_ok ht hg hst h
        refine ⟨_, _, h, fun i hi => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact Nat.blt_eq.mp h2
          · exact hI i hi
        · have hid := (hv k hk).id
          have h1 : v.sh = 0 := Nat.beq_eq.mp h1
          rw [h1, Int.pow_zero, Int.mul_one] at hid
          rw [ev_add, ev_smul]
          exact dvd_eq (Int.dvd_add (hv k hk).lf (Int.dvd_mul_of_dvd_right (b := D) (hf k hk))) (by
            show (tr v.id).int _ k + D * numH D _ I - (_ + (D : Int) * _) = _
            rw [Int.mul_sub, hid]; omega)

theorem splitA_ok {β : Type} {D : Nat} {t : Tree AV} {g : Nat → AV} {st : List (Nat × AV)} (ht : t.Holds 5 g) (hg : ∀ r k, k < 4 → Inv s₀ B M tr (g r) k)
    (hst : ∀ e ∈ st, ∀ k, k < 4 → Inv s₀ B M tr e.2 k) {neg : LF} {ps : List Nat} {c : List Nat → Option β} {b : β} (h : splitA D M neg t st ps c = some b) :
    ∃ I, c I = some b ∧ (∀ i ∈ I, i < 4096) ∧ ∀ k, k < 4 → (M : Int) ∣ numH D (fun i => (tr i).int (envOf s₀) k) I +
      ev (val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) neg := by
  obtain ⟨f, I, h, hI, hf⟩ := halvesA_ok ht hg hst h
  cases h1 : allM M (LF.add f neg) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    refine ⟨I, h, hI, fun k hk => ?_⟩
    have a2 := allM_ok (v := val (fun i => (envOf s₀).v i k) fun i => (tr i).int (envOf s₀) k) h1
    rw [ev_add] at a2
    exact dvd_eq (Int.dvd_add (hf k hk) a2) (by omega)

theorem num_append : ∀ (is js : List Instr) (n : Nat), num n (is ++ js) = num n is ++ num (n + is.length) js
  | [], _, _ => rfl
  | i :: is, js, n => by
    show (n, i) :: num (n + 1) (is ++ js) = (n, i) :: (num (n + 1) is ++ num (n + (is.length + 1)) js)
    rw [num_append is js (n + 1), show n + 1 + is.length = n + (is.length + 1) by omega]

theorem Tr.append {P : Par} : ∀ {a b : List (Nat × Instr)} {g g' : Nat → AV} {st st' : List (Nat × AV)}, Tr P M tr (a ++ b) g st →
    exec (actA P M) a g st = some (g', st') → Tr P M tr a g st ∧ Tr P M tr b g' st'
  | [], _, _, _, _, _, h, e => by cases e; exact ⟨trivial, h⟩
  | p :: a, b, g, g', st, st', h, e => by
    obtain ⟨q, e1, e2⟩ := Option.bind_eq_some_iff.1 (show ((actA P M p).app g st).bind (fun p => exec (actA P M) a p.1 p.2) = _ from e)
    obtain ⟨h1, h2⟩ := h q.1 q.2 e1
    obtain ⟨h3, h4⟩ := Tr.append h2 e2
    refine ⟨fun g₁ st₁ e' => ?_, h4⟩
    rw [e1] at e'
    cases e'
    exact ⟨h1, h3⟩

theorem srelM {P : Par} {u o n : Nat} (hm : ∀ i < n, (o + 32 * i) % 32 = P.al ∧ o + 32 * i + 32 ≤ P.win ∧ inZ P.zs (o + 32 * i) = true)
    (l h : Nat → Int) (s₀ : State) : SRel P (toV (fun r => av0 l h (r % 32)) (memS u o n)) s₀ s₀ := by
  have e : (toV (fun r => av0 l h (r % 32)) (memS u o n)).st = (List.range n).map fun i => (o + 32 * i, T.ld .rdi (o + 32 * i)) := by
    show (memS u o n).map _ = _
    unfold memS; rw [List.map_map]; rfl
  have key (e' : Nat × T) (h' : e' ∈ (toV (fun r => av0 l h (r % 32)) (memS u o n)).st) : ∃ i < n, e'.1 = o + 32 * i := by
    rw [e] at h'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h'
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  refine ⟨(srel0 P l h s₀).reg, rfl, ?_, fun e' h' => ?_, fun e' h' => ?_⟩
  · rw [e, stores_ld]
  · obtain ⟨i, hi, h⟩ := key e' h'
    rw [h]; exact ⟨(hm i hi).1, (hm i hi).2.1⟩
  · obtain ⟨i, hi, h⟩ := key e' h'
    rw [h]; exact (hm i hi).2.2

/-- What a checked product does. -/
theorem checkM_wp {D : Nat} {P : Par} {M : Nat} (hM : 1 ≤ M) {l h : Nat → Int} {u o n : Nat} {n1 n2 : LF} {p1 p2 W R : List Nat} {lo hi : Nat}
    {is js : List Instr} {s₀ : State} (hc : Ctx P s₀) (hB : EnvOK s₀ (bndM l h u o n)) (hR : ∀ r ∈ R, r < 32)
    (hm : ∀ i < n, (o + 32 * i) % 32 = P.al ∧ o + 32 * i + 32 ≤ P.win ∧ inZ P.zs (o + 32 * i) = true)
    (hlo : ivO - 2 ^ 63 ≤ lo) (hhi : hi < ivO + 2 ^ 63) (e : checkM D P M l h u o n n1 p1 n2 p2 W R lo hi is js = some ()) :
    WP isa (.block (is ++ js)) s₀ fun s => ∃ σ, SRel P σ s₀ s ∧ ∀ k, k < 4 →
      (∃ V X Y, (∀ i < n, V (32 + i) = (envOf s₀).m .rdi (o + 32 * i) k) ∧ (M : Int) ∣ X + ev (val (fun i => (envOf s₀).v i k) V) n1 ∧
        (M : Int) ∣ Y + ev (val (fun i => (envOf s₀).v i k) V) n2 ∧
        (M : Int) ∣ sumL W (fun r => (envOf s).v r k) R + ((M - 1 : Nat) : Int) * (X * Y)) ∧
      ∀ r ∈ R, (lo : Int) - ivO ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ (hi : Int) - ivO := by
  obtain ⟨g, st, t, h1, h2, h3⟩ := SymRun.run_sound AV.seq_eq (actA_below P M) (num (32 + n) is) (SymRun.Tree.holds_ofFn 5 fun r => av0 l h (r % 32)) e
  obtain ⟨tr, ht, ht0⟩ := tr_exists P M (is ++ js) (32 + n) (tr0 o) (fun r => av0 l h (r % 32)) (memS u o n)
  rw [num_append] at ht
  obtain ⟨ht1, ht2⟩ := ht.append h1
  have hr (r : Nat) : tr (r % 32) = .reg (r % 32) := by
    have := Nat.mod_lt r (show 0 < 32 by decide)
    rw [ht0 _ (by omega)]
    unfold tr0
    rw [Nat.blt_eq.mpr this]; rfl
  obtain ⟨h4, h5, h6⟩ := run_inv (tr := tr) (M := M) hB hM is (32 + n)
    (fun r k hk => av0_inv' (Nat.mod_lt r (by decide)) (hr r)) (fun e h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      have hi := List.mem_range.1 hi
      exact fun k _ => memA_inv hi (ht0 _ (by omega))) ht1 h1
  obtain ⟨I, h3, hI, hX⟩ := splitA_ok h2 h5 h6 h3
  obtain ⟨J, h3, hJ, hY⟩ := splitA_ok h2 h5 h6 h3
  obtain ⟨g', st', t', i1, i2, i3⟩ := SymRun.run_sound AV.seq_eq (actA_below P M) (num (32 + n + is.length) js) h2 h3
  obtain ⟨i4, i5, -⟩ := run_inv (tr := tr) (M := M) hB hM js (32 + n + is.length) h5 h6 ht2 i1
  rw [WP.block_append_iff]
  refine WP.mono (srun_ok hc is (srelM hm l h s₀) h4) fun u hu => WP.mono (srun_ok hc js hu i4) fun s hs => ⟨_, hs, fun k hk => ?_⟩
  obtain ⟨a, b⟩ := chk_ok hB hR hlo hhi i2 i5 hs i3 hk
  rw [mulH_ok _ hJ hI] at a
  refine ⟨⟨_, _, _, fun i hi => ?_, hX k hk, hY k hk, a⟩, b⟩
  have e : tr0 o (32 + i) = .ld .rdi (o + 32 * i) := by
    unfold tr0
    rw [show Nat.blt (32 + i) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega, Nat.add_sub_cancel_left]; rfl
  show (tr (32 + i)).int _ k = _
  rw [ht0 _ (by omega), e]; rfl

end VG.Proof.Fe48.X86_64

/-!
# Field elements in 48-bit limbs on x86-64 with AVX512_IFMA or AVX2: the state as field elements

A vector of four field elements is in consecutive places, a limb each: vector
registers (numbered `p < 32`) or slots of 32 bytes in the working space (`p ≥
32`). `Holds` says which field elements the lanes of such vectors are and how
large their limbs may be. `lin_ok`: what a block makes of them that adds,
subtracts, shifts left, selects and permutes lanes, the same for each limb,
which the kernel checks.
-/

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4 sel4_lt)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Proof.Weierstrass (Unch)

/-! ## Places -/

/-- What place `p` holds at the start. -/
def leafP (al p : Nat) : T := bif Nat.blt p 32 then .reg p else .ld .rdi (Nat.add al (Nat.mul 32 (Nat.sub p 32)))

/-- Lane `k` of place `p`, as a signed integer. -/
def pl (al : Nat) (s : State) (p k : Nat) : Int := ((leafP al p).eval s k).toInt

theorem pl_reg (al : Nat) (s : State) {p : Nat} (hp : p < 32) (k : Nat) : pl al s p k = (envOf s).v p k := by
  unfold pl leafP
  rw [Nat.blt_eq.mpr hp]; rfl

/-- The place's term after a run. -/
theorem place_ok {P : Par} {σ : VSym} {s₀ s : State} (h : SRel P σ s₀ s) (hw : P.win < 2 ^ 62) (hal : P.al < 32) {p k : Nat} (hk : k < 4)
    (hp : p < 32 ∨ P.al + 32 * (p - 32) + 32 ≤ P.win) :
    (leafP P.al p).eval s k = (bif Nat.blt p 32 then σ.reg p else look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub p 32)))).eval s₀ k := by
  unfold leafP
  cases hb : Nat.blt p 32 with
  | true =>
    show qv s (vreg p) k = _
    rw [h.reg _ k hk, vi_vreg p (Nat.blt_eq.mp hb)]; rfl
  | false =>
    have hp' : ¬ p < 32 := fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb
    show s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (p - 32) + 8 * k)) 64 = (look σ.st (P.al + 32 * (p - 32))).eval s₀ k
    rw [h.mem, h.gpr]
    exact stores_look hw (by omega) (by omega) hk σ.st h.al

/-! ## Linear forms of terms -/

/-- `f` of two forms. -/
noncomputable def lf2 (a b : Option LF) (f : LF → LF → LF) : Option LF :=
  Option.rec none (fun x => Option.rec none (fun y => some (f x y)) b) a

noncomputable def lf1 (a : Option LF) (f : LF → LF) : Option LF := Option.rec none (fun x => some (f x)) a

theorem lf2_some {a b : Option LF} {f : LF → LF → LF} {z : LF} (h : lf2 a b f = some z) :
    ∃ x y, a = some x ∧ b = some y ∧ f x y = z := by
  cases a with
  | none => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact ⟨x, y, rfl, rfl, Option.some.inj h⟩

theorem lf1_some {a : Option LF} {f : LF → LF} {z : LF} (h : lf1 a f = some z) : ∃ x, a = some x ∧ f x = z := by
  cases a with
  | none => cases h
  | some x => exact ⟨x, rfl, Option.some.inj h⟩

/-- The key of lane `k` of place `p`. -/
def kP (p k : Nat) : Nat := Nat.succ (Nat.add (Nat.mul 4 p) k)

/-- What a key stands for. -/
def valP (al : Nat) (s : State) (k : Nat) : Int := if k = 0 then 1 else pl al s ((k - 1) / 4) ((k - 1) % 4)

theorem valP_kP (al : Nat) (s : State) (p : Nat) {k : Nat} (hk : k < 4) : valP al s (kP p k) = pl al s p k := by
  unfold valP kP
  rw [ite_eq_right (Nat.succ_ne_zero _), show Nat.succ (Nat.add (Nat.mul 4 p) k) - 1 = 4 * p + k from rfl,
    show (4 * p + k) / 4 = p by omega, show (4 * p + k) % 4 = k by omega]

/-- The linear form of a lane of a term, modulo `2 ^ 64`. -/
noncomputable def linT (al : Nat) (t : T) : Nat → Option LF :=
  T.rec (motive := fun _ => Nat → Option LF) (fun r k => bif Nat.blt r 32 then some [(kP r k, 1)] else none) (fun a b c d k => some [(0, pick4 a b c d k)])
    (fun b d k => if b = .rdi ∧ d % 32 = al then some [(kP (Nat.add 32 (Nat.div d 32)) k, 1)] else none)
    (fun _ _ a b k => lf2 (a k) (b k) LF.add)
    (fun _ _ a b k => lf2 (a k) (b k) fun x y => LF.add x (LF.smul (2 ^ 64 - 1) y))
    (fun _ n a k => lf1 (a k) (LF.smul (Nat.pow 2 n))) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ j0 j1 j2 j3 a k => if pick4 j0 j1 j2 j3 k = 0 then some [] else if pick4 j0 j1 j2 j3 k = 64 then a k else none)
    (fun _ _ m a b k => Bool.rec (a k) (b k) (m.testBit k)) (fun _ o a k => a (sel4 o k))
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none) t

/-- Equal modulo `2 ^ 64`. -/
theorem r64_dvd {x : BitVec 64} {X Y : Int} (hx : R64 x X) (h : (2 ^ 64 : Int) ∣ X - Y) : R64 x Y := by
  unfold R64 at *
  rw [hx, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)]

theorem linT_ok {al : Nat} (hal : al < 32) (s : State) (t : T) : ∀ {k : Nat} {f : LF}, k < 4 → linT al t k = some f →
    R64 (t.eval s k) (ev (valP al s) f) := by
  have one (p k : Nat) (hk : k < 4) : ev (valP al s) [(kP p k, 1)] = pl al s p k := by
    simp only [ev, valP_kP al s p hk]; omega
  induction t with
  | reg r =>
    intro k f hk h
    have h : (bif Nat.blt r 32 then some [(kP r k, 1)] else none) = some f := h
    cases hb : Nat.blt r 32 with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; cases h
      rw [one r k hk]
      unfold pl leafP
      rw [hb]; exact R64.toInt _
  | lit a b c d =>
    intro k f hk h
    cases h
    have : ev (valP al s) [(0, pick4 a b c d k)] = (pick4 a b c d k : Nat) := by simp only [ev, valP, ite_true]; omega
    rw [this]; exact R64.ofNat _
  | ld b d =>
    intro k f hk h
    replace h : (if b = .rdi ∧ d % 32 = al then some [(kP (32 + d / 32) k, 1)] else none) = some f := h
    split at h
    case isFalse => cases h
    rename_i hd
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, hd⟩ := hd
    rw [one _ k hk]
    unfold pl leafP
    rw [show Nat.blt (32 + d / 32) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show R64 _ (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (al + 32 * (32 + d / 32 - 32) + 8 * k)) 64).toInt
    rw [show al + 32 * (32 + d / 32 - 32) = d by omega]
    exact R64.toInt _
  | add a b iha ihb =>
    intro k f hk h
    obtain ⟨x, y, hx, hy, rfl⟩ := lf2_some (show lf2 (linT al a k) (linT al b k) _ = _ from h)
    rw [ev_add]
    exact (iha hk hx).add (ihb hk hy)
  | sub a b iha ihb =>
    intro k f hk h
    obtain ⟨x, y, hx, hy, rfl⟩ := lf2_some (show lf2 (linT al a k) (linT al b k) _ = _ from h)
    rw [ev_add, ev_smul]
    refine r64_dvd ((iha hk hx).sub (ihb hk hy)) ?_
    generalize ev (valP al s) x = u, ev (valP al s) y = v
    exact dvd_eq (Int.dvd_mul_right (2 ^ 64) (-v)) (by omega)
  | shl a n ih =>
    intro k f hk h
    obtain ⟨x, hx, rfl⟩ := lf1_some (show lf1 (linT al a k) _ = _ from h)
    rw [ev_smul, Int.mul_comm]
    have := (ih hk hx).shl n
    rwa [two_pow_cast] at this
  | mask a j0 j1 j2 j3 ih =>
    intro k f hk h
    have h : (if pick4 j0 j1 j2 j3 k = 0 then some [] else if pick4 j0 j1 j2 j3 k = 64 then linT al a k else none) = some f := h
    show R64 (a.eval s k &&& BitVec.ofNat 64 (2 ^ pick4 j0 j1 j2 j3 k - 1)) _
    split at h
    · rename_i hj
      cases h
      rw [hj]
      rw [show BitVec.ofNat 64 (2 ^ 0 - 1) = 0#64 from rfl, BitVec.and_zero]; rfl
    · split at h
      case isFalse => cases h
      rename_i hj
      rw [hj]
      have := (ih hk h).mask (j := 64) (by decide)
      rwa [ite_eq_left (Nat.le_refl 64)] at this
  | blend a b m iha ihb =>
    intro k f hk h
    have h : (Bool.rec (linT al a k) (linT al b k) (m.testBit k) : Option LF) = some f := h
    show R64 (if m.testBit k then b.eval s k else a.eval s k) _
    cases hb : m.testBit k with
    | false => rw [hb] at h; exact iha hk h
    | true => rw [hb] at h; exact ihb hk h
  | perm a o ih =>
    intro k f hk h
    exact ih (sel4_lt o k) h
  | _ => intro k f _ h; cases h

/-! ## The state as field elements -/

/-- What bounds the limbs of a product of fields of `n` limbs, which are of 48 bits or, for nine, of 58. -/
def un (n : Nat) : Nat := bif Nat.beq n 9 then 2 ^ 58 + 2 ^ 36 else 3 * 2 ^ 55

/-- How many times more the limbs of a product's factors may be, -/
def ux (n : Nat) : Nat := bif Nat.beq n 9 then 31 else 41

/-- and what that is at most. -/
def ul (n : Nat) : Nat := bif Nat.beq n 9 then 31 * (2 ^ 58 + 2 ^ 36) else 31 * 2 ^ 57

theorem ul_ok (n : Nat) : ux n * un n ≤ ul n ∧ ul n < 2 ^ 63 := by
  unfold ux un ul
  cases Nat.beq n 9 <;> decide

theorem le_un (n : Nat) : 2 ^ 56 ≤ un n := by unfold un; cases Nat.beq n 9 <;> decide
theorem un_le (n : Nat) : un n ≤ 9 * 2 ^ 55 := by
  unfold un
  cases Nat.beq n 9 <;> decide

/-- `1` where the limbs of products are not below zero. The limbs of `u` units are then not below `u - 1` below zero. -/
def nn (n : Nat) : Nat := bif Nat.beq n 9 then 1 else 0

/-- A field element: the place of its first limb, its lane, and the bound on its limbs in units of `un n`. -/
structure Ent where
  b : Nat
  k : Nat
  u : Nat

/-- A linear combination of field elements: of element `i` of those known, `c` times, subtracted if `s`. -/
structure Tm where
  i : Nat
  c : Nat := 1
  s : Bool := false

/-- The bits of the limbs of a field of `n` limbs: P-521's eleven are of its `⌈521 i / 11⌉`th bit and on and its nine of 58, and the others' of 48. -/
def wds (n : Nat) : List Nat := bif Nat.beq n 11 then [48, 47, 48, 47, 47, 48, 47, 47, 48, 47, 47] else bif Nat.beq n 9 then [58, 58, 58, 58, 58, 58, 58, 58, 58] else []

/-- The number of the limbs `f i`. -/
noncomputable def numL (f : Nat → Int) (n : Nat) : Int := sumL (wds n) f (List.range n)

/-- The place and lane of an element hold the limbs of `x`. -/
structure Hd {m : Nat} [NeZero m] (al n : Nat) (s : State) (a : Ent) (x : Fin m) : Prop where
  bd : ∀ j < n, -((a.u - nn n) * un n : Nat) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ (a.u * un n : Nat)
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

def Ent.zero : Ent := ⟨0, 0, 0⟩

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def Holds {m : Nat} [NeZero m] (al n : Nat) (s : State) (K : List Ent) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, Hd al n s (K.getD i .zero) (x i)

/-! ### Linear combinations -/

def evI (g : Nat → Int) : List Tm → Int
  | [] => 0
  | t :: l => bif t.s then evI g l - t.c * g t.i else evI g l + t.c * g t.i

def evF {m : Nat} [NeZero m] (x : Nat → Fin m) : List Tm → Fin m
  | [] => 0
  | t :: l => bif t.s then evF x l - Fin.ofNat m t.c * x t.i else evF x l + Fin.ofNat m t.c * x t.i

/-- The bounds of a linear combination, above and below, for `d = nn n`. -/
def evH (d : Nat) (K : List Ent) : List Tm → Nat
  | [] => 0
  | t :: l => evH d K l + t.c * ((K.getD t.i .zero).u - bif t.s then d else 0)
def evL (d : Nat) (K : List Ent) : List Tm → Nat
  | [] => 0
  | t :: l => evL d K l + t.c * ((K.getD t.i .zero).u - bif t.s then 0 else d)

/-- The units of a linear combination. -/
def evU (d : Nat) (K : List Ent) (l : List Tm) : Nat := bif Nat.ble (evL d K l + d) (evH d K l) then evH d K l else evL d K l + d

theorem evU_le (d : Nat) (K : List Ent) (l : List Tm) : evH d K l ≤ evU d K l ∧ evL d K l ≤ evU d K l - d := by
  unfold evU
  cases h : Nat.ble (evL d K l + d) (evH d K l) with
  | true => have := Nat.ble_eq.mp h; simp only [Bool.cond_true]; omega
  | false =>
    have : ¬ evL d K l + d ≤ evH d K l := fun h' => by rw [Nat.ble_eq.mpr h'] at h; cases h
    simp only [Bool.cond_false]; omega

theorem evF_ofI {m : Nat} [NeZero m] (g : Nat → Int) : ∀ l : List Tm, ofI m (evI g l) = evF (fun i => ofI m (g i)) l
  | [] => by show ofI m ((0 : Nat) : Int) = 0; rw [ofI_natCast]; rfl
  | t :: l => by
    unfold evI evF
    cases t.s with
    | false => show ofI m (evI g l + _) = _ + _; rw [ofI_add, ofI_mul, ofI_natCast, evF_ofI g l]
    | true => show ofI m (evI g l - _) = _ - _; rw [ofI_sub, ofI_mul, ofI_natCast, evF_ofI g l]

theorem evF_congr {m : Nat} [NeZero m] {x y : Nat → Fin m} : ∀ {l : List Tm}, (∀ t ∈ l, x t.i = y t.i) → evF x l = evF y l
  | [], _ => rfl
  | t :: l, h => by
    unfold evF
    rw [h t List.mem_cons_self, evF_congr fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem sumL_lin (f g : Nat → Int) (c : Int) : ∀ W R : List Nat, sumL W (fun r => f r + c * g r) R = sumL W f R + c * sumL W g R
  | _, [] => by simp only [sumL]; omega
  | W, r :: R => by
    show f r + c * g r + 2 ^ wd W * sumL (wtl W) (fun r => f r + c * g r) R = f r + 2 ^ wd W * sumL (wtl W) f R + c * (g r + 2 ^ wd W * sumL (wtl W) g R)
    rw [sumL_lin f g c _ R]
    grind

theorem sumL_evI (g : Nat → Nat → Int) (l : List Tm) (W R : List Nat) :
    sumL W (fun j => evI (g j) l) R = evI (fun i => sumL W (fun j => g j i) R) l := by
  induction l with
  | nil =>
    simp only [evI]
    induction R generalizing W with
    | nil => rfl
    | cons r R ih => show 0 + 2 ^ wd W * sumL (wtl W) (fun _ => 0) R = 0; rw [ih, Int.mul_zero]; rfl
  | cons t l ih =>
    simp only [evI]
    cases t.s with
    | false => rw [← ih]; exact sumL_lin _ _ _ _ R
    | true =>
      rw [← ih]
      have := sumL_lin (fun j => evI (g j) l) (fun j => g j t.i) (-(t.c : Int)) W R
      simp only [Int.neg_mul, ← Int.sub_eq_add_neg] at this
      exact this

theorem evI_hl {d : Nat} {K : List Ent} {g : Nat → Int} (D : Nat) : ∀ {l : List Tm},
    (∀ t ∈ l, -(((K.getD t.i .zero).u - d) * D : Nat) ≤ g t.i ∧ g t.i ≤ ((K.getD t.i .zero).u * D : Nat)) →
    -(evL d K l * D : Nat) ≤ evI g l ∧ evI g l ≤ (evH d K l * D : Nat)
  | [], _ => by simp only [evI, evL, evH, Nat.zero_mul]; omega
  | t :: l, h => by
    obtain ⟨h1, h2⟩ := evI_hl (d := d) (K := K) (g := g) D fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h3, h4⟩ := h t List.mem_cons_self
    simp only [evI, evL, evH]
    generalize (K.getD t.i .zero).u = u at *
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    generalize evL d K l * D = w at *
    generalize evH d K l * D = w' at *
    have p1 := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg t.c)
    have p2 := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg t.c)
    rw [Int.mul_neg] at p2
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul t.c, Int.natCast_mul t.c]
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false, Nat.sub_zero] <;> omega

theorem evI_bound {d : Nat} {K : List Ent} {g : Nat → Int} (D : Nat) {l : List Tm}
    (h : ∀ t ∈ l, -(((K.getD t.i .zero).u - d) * D : Nat) ≤ g t.i ∧ g t.i ≤ ((K.getD t.i .zero).u * D : Nat)) :
    -((evU d K l - d) * D : Nat) ≤ evI g l ∧ evI g l ≤ (evU d K l * D : Nat) := by
  have := evI_hl D h
  have e := evU_le d K l
  have e1 := Nat.mul_le_mul_right D e.1
  have e2 := Nat.mul_le_mul_right D e.2
  omega

/-! ### The check of a linear block -/

/-- The elements a block makes, each a linear combination of those before. -/
structure Out where
  b : Nat
  k : Nat
  l : List Tm

/-- The negated form of limb `j` of a linear combination. -/
noncomputable def negL (K : List Ent) (j : Nat) (l : List Tm) : LF :=
  List.rec (motive := fun _ => LF) [] (fun t _ ih => Ent.rec (fun b k _ => LF.add [(kP (Nat.add b j) k, bif t.s then t.c else Nat.mul (2 ^ 64 - 1) t.c)] ih)
    (K.getD t.i .zero)) l

/-- Whether limb `j` of the element `o` is right. -/
noncomputable def limbOk (P : Par) (K : List Ent) (t : SymRun.Tree T) (st : List (Nat × T)) (o : Out) (j : Nat) : Bool :=
  Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL K j o.l)))
    (bif Nat.blt (Nat.add o.b j) 32 then t.get (Nat.add o.b j) (fun v => linT P.al v o.k)
      else bif Nat.ble (Nat.add (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32))) 32) P.win then
        linT P.al (look st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k else none)

/-- `n` and all below. -/
noncomputable def allLt (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun j ih => bif f j then ih else false) n

/-- Whether a linear combination is of known elements. -/
noncomputable def inK (K : List Ent) (l : List Tm) : Bool :=
  List.rec true (fun t _ ih => bif Nat.blt t.i K.length then (bif Nat.blt (K.getD t.i .zero).k 4 then ih else false) else false) l

noncomputable def linChk (P : Par) (n : Nat) (K : List Ent) (outs : List Out) (is : List Instr) : Option Unit :=
  VSym.runK P is fun t st =>
    bif List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evU (nn n) K o.l) (ux n) then (bif inK K o.l then (bif allLt (limbOk P K t st o) n then ih else false) else false) else false) else false) outs
    then some () else none

/-- The elements after a block. -/
def outK (K : List Ent) (outs : List Out) (d : Nat := 0) : List Ent := outs.map fun o => ⟨o.b, o.k, evU d K o.l⟩

/-- The field elements after a block. -/
def outX {m : Nat} [NeZero m] (x : Nat → Fin m) (outs : List Out) (i : Nat) : Fin m := evF x (outs.getD i ⟨0, 0, []⟩).l

theorem bif_true {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem allLt_ok {f : Nat → Bool} : ∀ {n : Nat}, allLt f n = true → ∀ j < n, f j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif f n then allLt f n else false) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact allLt_ok h2 j h
    · exact h1

theorem inK_ok {K : List Ent} : ∀ {l : List Tm}, inK K l = true → ∀ t ∈ l, t.i < K.length ∧ (K.getD t.i .zero).k < 4
  | [], _, _, h => absurd h List.not_mem_nil
  | u :: l, h, t, ht => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif Nat.blt u.i K.length then (bif Nat.blt (K.getD u.i .zero).k 4 then inK K l else false) else false) = true from h)
    obtain ⟨h2, h3⟩ := bif_true h2
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2⟩
    · exact inK_ok h3 t ht

theorem negL_ok (al : Nat) (s : State) {K : List Ent} (j : Nat) : ∀ {l : List Tm}, (∀ t ∈ l, (K.getD t.i .zero).k < 4) →
    (2 ^ 64 : Int) ∣ ev (valP al s) (negL K j l) + evI (fun i => pl al s ((K.getD i .zero).b + j) (K.getD i .zero).k) l
  | [], _ => Int.dvd_zero _
  | t :: l, h => by
    have ih := negL_ok al s j fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hk := h t List.mem_cons_self
    have e : negL K j (t :: l) = LF.add [(kP ((K.getD t.i .zero).b + j) (K.getD t.i .zero).k, bif t.s then t.c else (2 ^ 64 - 1) * t.c)] (negL K j l) := rfl
    rw [e, ev_add]
    simp only [ev, valP_kP al s _ hk, evI]
    generalize pl al s ((K.getD t.i .zero).b + j) (K.getD t.i .zero).k = v at *
    cases t.s with
    | true => exact dvd_eq ih (by simp only [Bool.cond_true]; omega)
    | false =>
      refine dvd_eq (Int.dvd_add ih (Int.dvd_mul_right (2 ^ 64) (t.c * v))) ?_
      simp only [Bool.cond_false]
      rw [Int.natCast_mul, Int.mul_assoc]
      generalize (t.c : Int) * v = q
      omega

/-- What a linear block does to the field elements known. -/
theorem lin_ok {m : Nat} [NeZero m] {P : Par} {n : Nat} {K : List Ent} {x : Nat → Fin m} {outs : List Out} {is : List Instr}
    {s₀ : State} (hal : P.al < 32) (hc : Ctx P s₀) (hH : Holds P.al n s₀ K x) (e : linChk P n K outs is = some ()) :
    WP isa (.block is) s₀ fun s => (∃ σ, SRel P σ s₀ s) ∧ Holds P.al n s (outK K outs (nn n)) (outX x outs) := by
  obtain ⟨σ, t, h1, h2, h3⟩ := VSym.runK_ok e
  refine WP.mono (srun_ok hc is (SRel.init P s₀) h1) fun s hs => ⟨⟨σ, hs⟩, ?_⟩
  have h4 : ∀ o ∈ outs, o.k < 4 ∧ evU (nn n) K o.l ≤ ux n ∧ inK K o.l = true ∧ ∀ j < n, limbOk P K t σ.st o j = true := by
    cases h : (List.rec (motive := fun _ => Bool) true (fun o _ ih =>
      bif Nat.blt o.k 4 then (bif Nat.ble (evU (nn n) K o.l) (ux n) then (bif inK K o.l then (bif allLt (limbOk P K t σ.st o) n then ih else false) else false) else false) else false) outs : Bool) with
    | false => rw [h] at h3; cases h3
    | true =>
      clear h3 e
      induction outs with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons o outs ih =>
        obtain ⟨a1, h⟩ := bif_true h
        obtain ⟨a2, h⟩ := bif_true h
        obtain ⟨a3, h⟩ := bif_true h
        obtain ⟨a4, h⟩ := bif_true h
        intro o' ho
        rcases List.mem_cons.1 ho with rfl | ho
        · exact ⟨Nat.blt_eq.mp a1, Nat.ble_eq.mp a2, a3, allLt_ok a4⟩
        · exact ih h o' ho
  have h5 : ∀ o ∈ outs, Hd P.al n s ⟨o.b, o.k, evU (nn n) K o.l⟩ (evF x o.l) := by
    intro o ho
    obtain ⟨a1, a2, a3, a4⟩ := h4 o ho
    have a3 := inK_ok a3
    have hv : ∀ j < n, pl P.al s (o.b + j) o.k = evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l ∧
        -((evU (nn n) K o.l - nn n) * un n : Nat) ≤ pl P.al s (o.b + j) o.k ∧ pl P.al s (o.b + j) o.k ≤ (evU (nn n) K o.l * un n : Nat) := by
      intro j hj
      have b := evI_bound (K := K) (g := fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) (l := o.l) (un n)
        fun t ht => (hH t.i (a3 t ht).1).bd j hj
      have c := a4 j hj
      have r : R64 ((leafP P.al (o.b + j)).eval s o.k) (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
        have ng := negL_ok P.al s₀ (K := K) j (l := o.l) fun t ht => (a3 t ht).2
        have fin {f : LF} {u : BitVec 64} (hu : R64 u (ev (valP P.al s₀) f)) (hf : allM (2 ^ 64) (LF.add f (negL K j o.l)) = true) :
            R64 u (evI (fun i => pl P.al s₀ ((K.getD i .zero).b + j) (K.getD i .zero).k) o.l) := by
          have := allM_ok (v := valP P.al s₀) hf
          rw [ev_add] at this
          refine r64_dvd hu (dvd_eq (Int.dvd_sub (show (2 ^ 64 : Int) ∣ _ from this) ng) (by omega))
        unfold limbOk at c
        cases hb : Nat.blt (Nat.add o.b j) 32 with
        | true =>
          have hb' := Nat.blt_eq.mp hb
          rw [place_ok (p := o.b + j) hs hc.small hal a1 (Or.inl hb'), show Nat.blt (o.b + j) 32 = true from hb]
          rw [hb] at c
          have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL K j o.l))) (t.get (o.b + j) fun v => linT P.al v o.k) : Bool) = true := c
          rw [SymRun.Tree.get_eq 5 h2 (k := o.b + j) hb'] at c
          cases hf : linT P.al (σ.reg (o.b + j)) o.k with
          | none => rw [hf] at c; cases c
          | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
        | false =>
          rw [hb] at c
          cases hw : Nat.ble (Nat.add (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32))) 32) P.win with
          | false => rw [hw] at c; cases c
          | true =>
            rw [place_ok (p := o.b + j) hs hc.small hal a1 (Or.inr (Nat.ble_eq.mp hw)), show Nat.blt (o.b + j) 32 = false from hb]
            rw [hw] at c
            have c : (Option.rec false (fun f => allM (2 ^ 64) (LF.add f (negL K j o.l))) (linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k) : Bool) = true := c
            cases hf : linT P.al (look σ.st (Nat.add P.al (Nat.mul 32 (Nat.sub (Nat.add o.b j) 32)))) o.k with
            | none => rw [hf] at c; cases c
            | some f => rw [hf] at c; exact fin (linT_ok hal s₀ _ a1 hf) c
      have l := Nat.mul_le_mul_right (un n) a2
      have l' := Nat.mul_le_mul_right (un n) (Nat.sub_le (evU (nn n) K o.l) (nn n))
      have := ul_ok n
      have q : pl P.al s (o.b + j) o.k = _ := r.int (by omega) (by omega)
      rw [q]; exact ⟨rfl, b⟩
    refine ⟨fun j hj => (hv j hj).2, ?_⟩
    show ofI m (sumL (wds n) (fun j => pl P.al s (o.b + j) o.k) (List.range n)) = _
    rw [sumL_congr fun j hj => (hv j (List.mem_range.1 hj)).1, sumL_evI, evF_ofI]
    exact evF_congr fun t ht => (hH t.i (a3 t ht).1).val
  intro i hi
  simp only [outK, List.length_map] at hi
  have e1 : (outK K outs (nn n)).getD i .zero = ⟨outs[i].b, outs[i].k, evU (nn n) K outs[i].l⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [outK, List.length_map]; exact hi)]
    simp only [outK, List.getElem_map, Option.getD_some]
  have e2 : outX x outs i = evF x outs[i].l := by
    unfold outX; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact h5 _ (List.getElem_mem hi)

end VG.Proof.Fe48.X86_64

/-!
# Field elements in 48-bit limbs on x86-64 with AVX512_IFMA or AVX2: products

`Hold.lean`'s vectors of four field elements, through the blocks that carry
and multiply them: from checks of these blocks that the kernel evaluates
(`check`), a square and a product of the elements in the registers, which
keep what is in the working space but for the blocks' own slots.
-/

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (vi vi_lt vi_vreg qv)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Proof.Weierstrass (Unch)

/-! ## What a block may change -/

theorem stores_unch {P : Par} {s₀ : State} (hw : P.win < 2 ^ 62) :
    ∀ (st : List (Nat × T)), (∀ e ∈ st, e.1 % 32 = P.al ∧ e.1 + 32 ≤ P.win) → (∀ e ∈ st, inZ P.zs e.1 = true) →
      Unch (s₀.gpr .rdi) P.zs s₀.mem (stores s₀ st)
  | [], _, _ => Unch.refl _ _ _
  | (e, t) :: st, he, hl => by
    have he0 := he (e, t) List.mem_cons_self
    obtain ⟨z, hz, hl0⟩ := inZ_ok (hl (e, t) List.mem_cons_self)
    intro x hx
    have h1 := hx z hz
    simp only [stores]
    rw [writeW_byte_off _ _ _ _ ?_]
    · exact stores_unch hw st (fun y hy => he y (List.mem_cons_of_mem _ hy)) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
    · simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
      have := (x - s₀.gpr .rdi).isLt
      simp only [VG.Proof.Mont.ofs] at h1
      omega_using [he0, hl0, h1, hw]

/-- From `s₀` to `s`, only vector registers and the stores' part of the working space have changed. -/
structure Vs (P : Par) (s₀ s : State) : Prop where
  eq : vm s₀ s = s
  mem : Unch (s₀.gpr .rdi) P.zs s₀.mem s.mem

theorem _root_.VG.Proof.P256.X86_64.Ifma.SRel.vs {P : Par} {σ : VSym} {s₀ s : State} (hw : P.win < 2 ^ 62) (h : SRel P σ s₀ s) : Vs P s₀ s :=
  ⟨h.eq, h.mem ▸ stores_unch hw σ.st h.al h.lo⟩

theorem Vs.gpr {P : Par} {s₀ s : State} (h : Vs P s₀ s) : s.gpr = s₀.gpr := by rw [← h.eq]; rfl
theorem Vs.rd {P : Par} {s₀ s : State} (h : Vs P s₀ s) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem Vs.wr {P : Par} {s₀ s : State} (h : Vs P s₀ s) : s.wr = s₀.wr := by rw [← h.eq]; rfl

theorem Vs.refl (P : Par) (s : State) : Vs P s s := ⟨rfl, Unch.refl _ _ _⟩

theorem Vs.trans {P : Par} {s₀ s₁ s₂ : State} (h : Vs P s₀ s₁) (h' : Vs P s₁ s₂) : Vs P s₀ s₂ := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← h'.eq, ← h.eq]; rfl
  · rw [h'.mem x (by rw [h.gpr]; exact hx), h.mem x hx]

theorem Vs.mono {P : Par} {zs : List (Nat × Nat)} (hl : SubZ P.zs zs) {s₀ s : State} (h : Vs { P with zs } s₀ s) : Vs P s₀ s := by
  refine ⟨h.eq, fun x hx => h.mem x fun w hw => ?_⟩
  obtain ⟨z, hz, h1⟩ := hl w hw
  have := hx z hz
  omega

theorem _root_.VG.Proof.P256.X86_64.Ifma.Ctx.zs {P : Par} {zs : List (Nat × Nat)} (hl : SubZ P.zs zs) (hw : ∀ z ∈ zs, z.1 + z.2 < 2 ^ 62) {s : State}
    (h : Ctx P s) : Ctx { P with zs } s := by
  have sub {a : Addr} (hs : ∀ z ∈ P.zs, Mem.Sep a 32 (s.gpr .rdi + BitVec.ofNat 64 z.1) z.2) :
      ∀ z ∈ zs, Mem.Sep a 32 (s.gpr .rdi + BitVec.ofNat 64 z.1) z.2 := by
    intro y hy x hx hyx
    obtain ⟨z, hz, h1⟩ := hl y hy
    refine hs z hz x hx ?_
    have h2 := hw y hy
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat] at hyx ⊢
    have := (x - s.gpr .rdi).isLt
    omega_using [h1, hyx, h2]
  exact ⟨h.win, h.small, h.rd, fun b d h1 h2 h3 => sub (h.sep b d h1 h2 h3), h.crd, fun d hd => sub (h.csep d hd), h.cst, h.cb⟩

theorem _root_.VG.Proof.P256.X86_64.Ifma.Ctx.vs {P : Par} {s₀ s : State} (hc : Ctx P s₀) (hn : 4 ≤ P.cst.length) (h : Vs P s₀ s) :
    Ctx P s := by
  have hg := h.gpr
  refine ⟨?_, hc.small, ?_, ?_, ?_, ?_, ?_, hc.cb⟩
  · intro d hd; rw [h.wr, hg]; exact hc.win d hd
  · intro b d hb hcb hd; rw [h.rd, h.wr, hg]; exact hc.rd b d hb hcb hd
  · intro b d hb hcb hd; rw [hg]; exact hc.sep b d hb hcb hd
  · intro d hd; rw [h.rd, h.wr, hg]; exact hc.crd d hd
  · intro d hd; rw [hg]; exact hc.csep d hd
  · intro i hi
    rw [← hc.cst i hi, hg]
    -- the 32 bytes of the constants that hold quadword `i`
    have hs := fun w hw => hc.csep (8 * (min i (P.cst.length - 4))) (by omega) w hw
    refine Mem.readW_congr fun j hj => h.mem _ fun w hw => ?_
    have hs := hs w hw
    have e : s₀.gpr P.cb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        s₀.gpr P.cb + BitVec.ofNat 64 (8 * min i (P.cst.length - 4)) + BitVec.ofNat 64 (8 * (i - min i (P.cst.length - 4)) + j) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 8 * i + j = 8 * min i (P.cst.length - 4) + (8 * (i - min i (P.cst.length - 4)) + j) by omega]
    rw [e]
    have hu : 8 * (i - min i (P.cst.length - 4)) + j < 32 := by omega
    have := hs _ (by rw [Mem.sub_ofNat_toNat _ (Nat.lt_trans hu (by decide))]; exact hu)
    generalize s₀.gpr P.cb + BitVec.ofNat 64 (8 * min i (P.cst.length - 4)) + BitVec.ofNat 64 (8 * (i - min i (P.cst.length - 4)) + j) = x at *
    have hw := hc.small
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat] at this
    simp only [VG.Proof.Mont.ofs]
    have := (x - s₀.gpr .rdi).isLt
    omega

/-! ## Products as linear forms -/

/-- `c` times the number in the registers `R`. -/
noncomputable def linR (c : Nat) (W R : List Nat) : LF :=
  List.rec (motive := fun _ => List Nat → LF) (fun _ => []) (fun r _ ih W => (kIn r, c) :: LF.smul (2 ^ wd W) (ih (wtl W))) R W

/-- `c` times the register `r` times the number in the registers `R`. -/
noncomputable def mulRow (c r : Nat) (W R : List Nat) : LF :=
  List.rec (motive := fun _ => List Nat → LF) (fun _ => [])
    (fun r' _ ih W => LF.add [(kPr (min r r') (max r r'), c)] (LF.smul (2 ^ wd W) (ih (wtl W)))) R W

/-- `c` times the numbers in the registers `R` and `R'`. -/
noncomputable def mulR (c : Nat) (V W R R' : List Nat) : LF :=
  List.rec (motive := fun _ => List Nat → LF) (fun _ => []) (fun r _ ih W => LF.add (mulRow c r V R') (LF.smul (2 ^ wd W) (ih (wtl W)))) R W

theorem linR_ok {x V : Nat → Int} (c : Nat) : ∀ {W R : List Nat}, (∀ r ∈ R, r < 32) → ev (val x V) (linR c W R) = c * sumL W x R
  | _, [], _ => by show (0 : Int) = c * 0; omega
  | W, r :: R, h => by
    show c * val x V (kIn r) + ev (val x V) (LF.smul (2 ^ wd W) (linR c (wtl W) R)) = c * (x r + 2 ^ wd W * sumL (wtl W) x R)
    rw [ev_smul, val_in (h r List.mem_cons_self), linR_ok c fun r h' => h r (List.mem_cons_of_mem _ h'), pow_cast]
    grind

theorem mulRow_ok {x V : Nat → Int} (c : Nat) {r : Nat} (hr : r < 32) : ∀ {W R : List Nat}, (∀ r ∈ R, r < 32) →
    ev (val x V) (mulRow c r W R) = c * (x r * sumL W x R)
  | _, [], _ => by show (0 : Int) = c * (x r * 0); rw [Int.mul_zero, Int.mul_zero]
  | W, r' :: R, h => by
    have h0 := h r' List.mem_cons_self
    show ev (val x V) (LF.add [(kPr (min r r') (max r r'), c)] (LF.smul (2 ^ wd W) (mulRow c r (wtl W) R))) =
      c * (x r * (x r' + 2 ^ wd W * sumL (wtl W) x R))
    rw [ev_add, ev_smul, mulRow_ok c hr fun r h' => h r (List.mem_cons_of_mem _ h')]
    simp only [ev]
    rw [val_pr (by omega) (by omega), min_max_mul, pow_cast]
    grind

theorem mulR_ok {x V : Nat → Int} (c : Nat) {W' R' : List Nat} (h' : ∀ r ∈ R', r < 32) : ∀ {W R : List Nat}, (∀ r ∈ R, r < 32) →
    ev (val x V) (mulR c W' W R R') = c * (sumL W x R * sumL W' x R')
  | _, [], _ => by show (0 : Int) = c * (0 * _); rw [Int.zero_mul, Int.mul_zero]
  | W, r :: R, h => by
    show ev (val x V) (LF.add (mulRow c r W' R') (LF.smul (2 ^ wd W) (mulR c W' (wtl W) R R'))) =
      c * ((x r + 2 ^ wd W * sumL (wtl W) x R) * sumL W' x R')
    rw [ev_add, ev_smul, mulRow_ok c (h r List.mem_cons_self) h', mulR_ok c h' fun r h' => h r (List.mem_cons_of_mem _ h'), pow_cast]
    grind

/-! ## Blocks of limbs in registers -/

/-- The `n` registers from `o`. -/
def rg (o n : Nat) : List Nat := (List.range n).map (Nat.add o)

theorem sumL_rg (f : Nat → Int) (o n : Nat) : sumL (wds n) f (rg o n) = numL (fun j => f (o + j)) n := by
  unfold numL rg
  generalize wds n = W
  induction List.range n generalizing W with
  | nil => rfl
  | cons r R ih => show f (o + r) + 2 ^ wd _ * _ = f (o + r) + 2 ^ wd _ * _; rw [ih]

/-- Bounds of the first `N` registers. -/
def bd (N : Nat) (lo d : Int) (r : Nat) : Int := bif Nat.blt r N then lo else d

/-- The limbs of the first `N` registers are within `[lo, hi]`. -/
def Within (N : Nat) (lo hi : Int) (s : State) : Prop := ∀ r < N, ∀ k < 4, lo ≤ (envOf s).v r k ∧ (envOf s).v r k ≤ hi

theorem Within.env {N : Nat} {lo hi : Int} {s : State} (h : Within N lo hi s) : EnvOK s (bnds (bd N lo (-2 ^ 63)) (bd N hi (2 ^ 63 - 1))) := by
  refine ⟨fun r k hk => ?_, fun b d k hk => ?_⟩
  · show bd N lo _ r ≤ _ ∧ _ ≤ bd N hi _ r
    unfold bd
    cases hb : Nat.blt r N with
    | true => exact h r (Nat.blt_eq.mp hb) k hk
    | false =>
      show (-2 ^ 63 : Int) ≤ (qv s (vreg r) k).toInt ∧ (qv s (vreg r) k).toInt ≤ 2 ^ 63 - 1
      generalize qv s (vreg r) k = v
      have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
      omega
  · show (-2 ^ 64 : Int) ≤ (envOf s).m b d k ∧ (envOf s).m b d k ≤ 2 ^ 64
    simp only [envOf]
    split
    · have := (s.mem.readW (s.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64).isLt; omega
    · generalize s.mem.readW (s.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64 = v
      have := BitVec.toInt_lt (x := v); have := BitVec.le_toInt (x := v)
      omega

/-- Both of two results of the same run. -/
theorem wp_and {c : Prog isa} {s : State} {Q Q' : State → Prop} (h : WP isa c s Q) (h' : WP isa c s Q') : WP isa c s fun s => Q s ∧ Q' s := by
  obtain ⟨t, s₁, e, q⟩ := h
  obtain ⟨t', s₂, e', q'⟩ := h'
  obtain ⟨-, rfl⟩ := e.det e'
  exact ⟨t, s₁, e, q, q'⟩

theorem ofI_dvd {m : Nat} [NeZero m] {a b : Int} (h : (m : Int) ∣ a + ((m - 1 : Nat) : Int) * b) : ofI m a = ofI m b := by
  obtain ⟨q, hq⟩ := h
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [pred_cast hm, Int.sub_mul, Int.one_mul] at hq
  rw [show a = b + (q - b) * m by grind, ofI_add_mul]

/-- The registers' number `o`, lane `k`. -/
noncomputable def nR (n : Nat) (s : State) (o k : Nat) : Int := numL (fun j => (envOf s).v (o + j) k) n

/-- A checked block's result is the number in the registers from `o'` of before. -/
theorem carry_ok {m : Nat} [NeZero m] {P : Par} {n N o : Nat} {lo hi : Int} {L H : Nat} {is : List Instr} {s₀ : State} (hc : Ctx P s₀)
    (hw : Within N lo hi s₀) (ho : o + n ≤ 32) (hL : ivO - 2 ^ 63 ≤ L) (hH : H < ivO + 2 ^ 63)
    (e : check P m (bd N lo (-2 ^ 63)) (bd N hi (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg o n)) (wds n) (rg o n) L H is = some ()) :
    WP isa (.block is) s₀ fun s => Vs P s₀ s ∧ ∀ k < 4, ofI m (nR n s o k) = ofI m (nR n s₀ o k) ∧
      ∀ j < n, (L : Int) - ivO ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (H : Int) - ivO := by
  have hr : ∀ r ∈ rg o n, r < 32 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have := List.mem_range.1 hj
    show o + j < 32; omega
  refine WP.mono (check_wp (Nat.pos_of_ne_zero (NeZero.ne m)) hc hw.env hr hL hH e) fun s ⟨σ, hs, h⟩ => ⟨hs.vs hc.small, fun k hk => ?_⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := h k hk
  rw [linR_ok _ hr, sumL_rg, sumL_rg] at h1
  exact ⟨ofI_dvd h1, fun j hj => h2 (o + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)⟩

/-- A checked block's result is the product of the numbers in the registers from `0` and `o`. -/
theorem prod_ok {m : Nat} [NeZero m] {P : Par} {n N o : Nat} {lo hi : Int} {L H : Nat} {is : List Instr} {s₀ : State} (hc : Ctx P s₀)
    (hw : Within N lo hi s₀) (ho : o + n ≤ 32) (hL : ivO - 2 ^ 63 ≤ L) (hH : H < ivO + 2 ^ 63)
    (e : check P m (bd N lo (-2 ^ 63)) (bd N hi (2 ^ 63 - 1)) (mulR (m - 1) (wds n) (wds n) (rg 0 n) (rg o n)) (wds n) (rg 0 n) L H is = some ()) :
    WP isa (.block is) s₀ fun s => Vs P s₀ s ∧ ∀ k < 4, ofI m (nR n s 0 k) = ofI m (nR n s₀ 0 k) * ofI m (nR n s₀ o k) ∧
      ∀ j < n, (L : Int) - ivO ≤ (envOf s).v (0 + j) k ∧ (envOf s).v (0 + j) k ≤ (H : Int) - ivO := by
  have hr {o : Nat} (ho : o + n ≤ 32) : ∀ r ∈ rg o n, r < 32 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have := List.mem_range.1 hj
    show o + j < 32; omega
  have h0 := hr (o := 0) (by omega)
  refine WP.mono (check_wp (Nat.pos_of_ne_zero (NeZero.ne m)) hc hw.env h0 hL hH e) fun s ⟨σ, hs, h⟩ => ⟨hs.vs hc.small, fun k hk => ?_⟩
  obtain ⟨⟨V, h1⟩, h2⟩ := h k hk
  rw [mulR_ok _ (hr ho) h0, sumL_rg, sumL_rg, sumL_rg] at h1
  exact ⟨(ofI_dvd h1).trans (ofI_mul _ _), fun j hj => h2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)⟩

/-! ## Field elements -/

theorem hd_reg {m : Nat} [NeZero m] {al n o k u : Nat} {s : State} {x : Fin m} (ho : o + n ≤ 32) :
    Hd al n s ⟨o, k, u⟩ x ↔ (∀ j < n, -((u - nn n) * un n : Nat) ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (u * un n : Nat)) ∧
      ofI m (nR n s o k) = x := by
  have e : ∀ j < n, pl al s (o + j) k = (envOf s).v (o + j) k := fun j hj => pl_reg al s (by omega) k
  have e' : numL (fun j => pl al s (o + j) k) n = nR n s o k := sumL_congr fun j hj => e j (List.mem_range.1 hj)
  constructor
  · intro h
    refine ⟨fun j hj => ?_, e' ▸ h.val⟩
    rw [← e j hj]; exact h.bd j hj
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · show _ ≤ pl al s (o + j) k ∧ pl al s (o + j) k ≤ _
      rw [e j hj]; exact h.1 j hj
    · show ofI m (numL (fun j => pl al s (o + j) k) n) = x
      rw [e']; exact h.2

/-- An element in a slot, in none of the parts `zs` of the working space. -/
structure Slot (al n : Nat) (zs : List (Nat × Nat)) (a : Ent) : Prop where
  b : 32 ≤ a.b
  e : al + 32 * (a.b + n - 32) ≤ 2 ^ 20
  z : ∀ z ∈ zs, al + 32 * (a.b + n - 32) ≤ z.1 ∨ z.1 + z.2 ≤ al + 32 * (a.b - 32)
  k : a.k < 4

instance (al n : Nat) (zs : List (Nat × Nat)) (a : Ent) : Decidable (Slot al n zs a) :=
  decidable_of_iff (32 ≤ a.b ∧ al + 32 * (a.b + n - 32) ≤ 2 ^ 20 ∧ (∀ z ∈ zs, al + 32 * (a.b + n - 32) ≤ z.1 ∨ z.1 + z.2 ≤ al + 32 * (a.b - 32)) ∧ a.k < 4)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem Hd.keep {m : Nat} [NeZero m] {P : Par} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : Ent} {x : Fin m} (h : Vs { P with zs } s₀ s)
    (ha : Slot P.al n zs a) (H : Hd P.al n s₀ a x) : Hd P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
    obtain ⟨h1, h2, hz, h3⟩ := ha
    unfold pl leafP
    rw [show Nat.blt (a.b + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt
    rw [h.gpr]
    congr 1
    refine Mem.readW_congr fun i hi => h.mem _ fun w hw => ?_
    have hz := hz w hw
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- The first `c` elements are a product's factors, four from place 0 and then four from place `yb`, and the others are in slots, none in the
parts `zs`. -/
structure Args (al n yb : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List Ent) : Prop where
  len : c ≤ K.length
  reg : ∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).u ≤ ux n
  slot : ∀ a ∈ K.drop c, Slot al n zs a

instance (al n yb : Nat) (zs : List (Nat × Nat)) (c : Nat) (K : List Ent) : Decidable (Args al n yb zs c K) :=
  decidable_of_iff (c ≤ K.length ∧ (∀ i < c, (K.getD i .zero).b = (if i < 4 then 0 else yb) ∧ (K.getD i .zero).k = i % 4 ∧ (K.getD i .zero).u ≤ ux n) ∧
    ∀ a ∈ K.drop c, Slot al n zs a) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- Four elements in the registers from 0. -/
def one4 : List Ent := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩]

/-- The checks of a field's blocks, whose own slots are in the parts `zs` of the working space. -/
structure FldOk (P : Par) (m n : Nat) (zs : List (Nat × Nat)) (car car2 sqr mul : List Instr) : Prop where
  n2 : 2 * n ≤ 32
  sub : SubZ P.zs zs
  win : ∀ z ∈ zs, z.1 + z.2 < 2 ^ 62
  cst : 4 ≤ P.cst.length
  car : check { P with zs } m (bd n (-ul n) (-2 ^ 63)) (bd n (ul n) (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg 0 n)) (wds n) (rg 0 n)
    ivO (ivO + 2 ^ 49) car = some ()
  car2a : check { P with zs } m (bd (2 * n) (-ul n) (-2 ^ 63)) (bd (2 * n) (ul n) (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg 0 n)) (wds n) (rg 0 n)
    ivO (ivO + 2 ^ 49) car2 = some ()
  car2b : check { P with zs } m (bd (2 * n) (-ul n) (-2 ^ 63)) (bd (2 * n) (ul n) (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg n n)) (wds n) (rg n n)
    ivO (ivO + 2 ^ 49) car2 = some ()
  sqr : check { P with zs } m (bd n 0 (-2 ^ 63)) (bd n (2 ^ 49) (2 ^ 63 - 1)) (mulR (m - 1) (wds n) (wds n) (rg 0 n) (rg 0 n)) (wds n) (rg 0 n)
    (ivO - (1 - nn n) * un n) (ivO + un n) sqr = some ()
  mul : check { P with zs } m (bd (2 * n) 0 (-2 ^ 63)) (bd (2 * n) (2 ^ 49) (2 ^ 63 - 1)) (mulR (m - 1) (wds n) (wds n) (rg 0 n) (rg n n)) (wds n) (rg 0 n)
    (ivO - (1 - nn n) * un n) (ivO + un n) mul = some ()

theorem holds_prod {m : Nat} [NeZero m] {P : Par} {n yb c : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List Ent} {x : Nat → Fin m} {y : Nat → Fin m}
    (hv : Vs { P with zs } s₀ s) (hA : Args P.al n yb zs c K) (hH : Holds P.al n s₀ K x)
    (h4 : ∀ k < 4, Hd P.al n s ⟨0, k, 1⟩ (y k)) :
    Holds P.al n s (one4 ++ K.drop c) fun i => if i < 4 then y i else x (i - 4 + c) := by
  intro i hi
  by_cases h : i < 4
  · simp only [h, ite_true]
    have := h4 i h
    rcases VG.X86_64.cases4 h with rfl | rfl | rfl | rfl <;> exact this
  · simp only [h, ite_false]
    have hi' : i - 4 + c < K.length := by
      simp only [List.length_append, List.length_drop, one4, List.length_cons, List.length_nil] at hi; have := hA.len; omega
    have e : (one4 ++ K.drop c).getD i .zero = K.getD (i - 4 + c) .zero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 4 ≤ i; omega), List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm c]
      rfl
    rw [e]
    refine Hd.keep hv (hA.slot _ ?_) (hH _ hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.mem_drop_iff_getElem]
    exact ⟨i - 4, by omega, by congr 1; omega⟩

theorem within_le {d u v w b : Nat} {z : Int} (hu : u ≤ v) (hb : v * w ≤ b) (h : -(((u - d) * w : Nat) : Int) ≤ z ∧ z ≤ (u * w : Nat)) :
    -(b : Int) ≤ z ∧ z ≤ b := by
  have := Nat.mul_le_mul_right w hu
  have := Nat.mul_le_mul_right w (Nat.sub_le u d)
  omega

/-- The arguments, as integers in registers. -/
theorem args_reg {m : Nat} [NeZero m] {al n yb N c : Nat} {zs : List (Nat × Nat)} {K : List Ent} {s : State} {x : Nat → Fin m} (hN : N * n ≤ 32) (hc : c = 4 * N) (h2 : N = 1 ∨ N = 2 ∧ yb = n)
    (hA : Args al n yb zs c K) (hH : Holds al n s K x) :
    Within (N * n) (-ul n) (ul n) s ∧ ∀ i < c, ofI m (nR n s (n * (i / 4)) (i % 4)) = x i := by
  have key : ∀ i < c, (∀ j < n, -ul n ≤ (envOf s).v (n * (i / 4) + j) (i % 4) ∧ (envOf s).v (n * (i / 4) + j) (i % 4) ≤ ul n) ∧
      ofI m (nR n s (n * (i / 4)) (i % 4)) = x i := by
    intro i hi
    have h := hH i (by have := hA.len; omega)
    obtain ⟨e1, e2, e3⟩ := hA.reg i hi
    have e0 : (if i < 4 then 0 else yb) = n * (i / 4) := by
      split
      · rw [Nat.div_eq_of_lt ‹_›]; rfl
      · rw [show i / 4 = 1 by omega]; omega
    rw [e0] at e1
    have hb : n * (i / 4) + n ≤ 32 := by
      have : n * (i / 4 + 1) ≤ n * N := Nat.mul_le_mul_left n (by omega)
      rw [Nat.mul_comm N] at hN
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    generalize K.getD i .zero = a at *
    obtain ⟨b, k, u⟩ := a
    obtain rfl : b = _ := e1
    obtain rfl : k = _ := e2
    obtain ⟨h1, h2⟩ := (hd_reg hb).1 h
    refine ⟨fun j hj => ?_, h2⟩
    have := h1 j hj
    have e3 : u ≤ ux n := e3
    exact within_le e3 (ul_ok n).1 this
  refine ⟨fun r hr k hk => ?_, fun i hi => (key i hi).2⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · omega
    · exact h
  have hq : r / n < N := (Nat.div_lt_iff_lt_mul hn).2 hr
  have := (key (4 * (r / n) + k) (by omega)).1 (r % n) (Nat.mod_lt _ hn)
  rw [show (4 * (r / n) + k) / 4 = r / n by omega, show (4 * (r / n) + k) % 4 = k by omega, Nat.div_add_mod] at this
  exact this

/-- The squares and the products of four elements, whose second factors are at place `yb`, with code `sq` and `ml` whose own slots are in the
parts `zs` of the working space. -/
structure Prods (P : Par) (m n yb : Nat) [NeZero m] (zs : List (Nat × Nat)) (sq ml : List Instr) : Prop where
  cst : 4 ≤ P.cst.length
  sqr_ok {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m} (hA : Args P.al n yb zs 4 K) (hH : Holds P.al n s₀ K x) :
    WP isa (.block sq) s₀ fun s => Vs P s₀ s ∧ Holds P.al n s (one4 ++ K.drop 4) fun i => if i < 4 then x i * x i else x (i - 4 + 4)
  mul_ok {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m} (hA : Args P.al n yb zs 8 K) (hH : Holds P.al n s₀ K x) :
    WP isa (.block ml) s₀ fun s => Vs P s₀ s ∧ Holds P.al n s (one4 ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

theorem ivO_un (n : Nat) : ivO - 2 ^ 63 ≤ ivO - (1 - nn n) * un n ∧ ivO + un n < ivO + 2 ^ 63 := by
  have := un_le n
  have := Nat.mul_le_mul_right (un n) (Nat.sub_le 1 (nn n))
  omega

theorem cast_ivO (D : Nat) : ((ivO + D : Nat) : Int) - ivO = D := by omega

/-- The squares of four elements. -/
theorem FldOk.sqr_ok {m : Nat} [NeZero m] {P : Par} {n : Nat} {zs : List (Nat × Nat)} {car car2 sqr mul : List Instr} (h : FldOk P m n zs car car2 sqr mul)
    {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m} (hA : Args P.al n n zs 4 K) (hH : Holds P.al n s₀ K x) :
    WP isa (.block (car ++ sqr)) s₀ fun s => Vs P s₀ s ∧ Holds P.al n s (one4 ++ K.drop 4) fun i => if i < 4 then x i * x i else x (i - 4 + 4) := by
  have hn := h.n2
  obtain ⟨hw, hx⟩ := args_reg (N := 1) (by omega) rfl (.inl rfl) hA hH
  rw [Nat.one_mul] at hw
  have hc' := hc.zs h.sub h.win
  rw [WP.block_append_iff]
  refine WP.mono (carry_ok hc' hw (by omega) (by decide) (by decide) h.car) fun s₁ ⟨v1, h1⟩ => ?_
  have w1 : Within n 0 (2 ^ 49) s₁ := fun r hr k hk => by
    have := (h1 k hk).2 r hr
    rw [Nat.zero_add] at this
    omega
  refine WP.mono (prod_ok (hc'.vs h.cst v1) w1 (by omega) (ivO_un n).1 (ivO_un n).2 h.sqr) fun s₂ ⟨v2, h2⟩ => ?_
  have v := v1.trans v2
  refine ⟨v.mono h.sub, holds_prod v hA hH fun k hk => (hd_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
  · have := (h2 k hk).2 j hj; unfold ivO at this; omega
  · have e := hx k hk
    rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.mul_zero] at e
    rw [(h2 k hk).1, (h1 k hk).1, e]

/-- The products of four elements and four others. -/
theorem FldOk.mul_ok {m : Nat} [NeZero m] {P : Par} {n : Nat} {zs : List (Nat × Nat)} {car car2 sqr mul : List Instr} (h : FldOk P m n zs car car2 sqr mul)
    {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m} (hA : Args P.al n n zs 8 K) (hH : Holds P.al n s₀ K x) :
    WP isa (.block (car2 ++ mul)) s₀ fun s => Vs P s₀ s ∧
      Holds P.al n s (one4 ++ K.drop 8) fun i => if i < 4 then x i * x (4 + i) else x (i - 4 + 8) := by
  have hn := h.n2
  obtain ⟨hw, hx⟩ := args_reg (N := 2) (by omega) rfl (.inr ⟨rfl, rfl⟩) hA hH
  have hc' := hc.zs h.sub h.win
  rw [WP.block_append_iff]
  refine WP.mono (wp_and (carry_ok hc' hw (by omega) (by decide) (by decide) h.car2a)
    (carry_ok hc' hw (by omega) (by decide) (by decide) h.car2b)) fun s₁ ⟨⟨v1, h1⟩, _, h1'⟩ => ?_
  have w1 : Within (2 * n) 0 (2 ^ 49) s₁ := fun r hr k hk => by
    by_cases hr' : r < n
    · have := (h1 k hk).2 r hr'
      rw [Nat.zero_add] at this
      omega
    · have := (h1' k hk).2 (r - n) (by omega)
      rw [show n + (r - n) = r by omega] at this
      omega
  refine WP.mono (prod_ok (hc'.vs h.cst v1) w1 (by omega) (ivO_un n).1 (ivO_un n).2 h.mul) fun s₂ ⟨v2, h2⟩ => ?_
  have v := v1.trans v2
  refine ⟨v.mono h.sub, holds_prod v hA hH fun k hk => (hd_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
  · have := (h2 k hk).2 j hj; unfold ivO at this; omega
  · have e := hx k (by omega)
    rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.mul_zero] at e
    have e' := hx (4 + k) (by omega)
    rw [show (4 + k) / 4 = 1 by omega, show (4 + k) % 4 = k by omega, Nat.mul_one] at e'
    rw [(h2 k hk).1, (h1 k hk).1, (h1' k hk).1, e, e']

theorem FldOk.prods {m : Nat} [NeZero m] {P : Par} {n : Nat} {zs : List (Nat × Nat)} {car car2 sqr mul : List Instr} (h : FldOk P m n zs car car2 sqr mul) :
    Prods P m n n zs (car ++ sqr) (car2 ++ mul) :=
  ⟨h.cst, h.sqr_ok, h.mul_ok⟩

/-- Two to the bits of a half of a limb. -/
def hd (n : Nat) : Nat := bif Nat.beq n 9 then 2 ^ 29 else 2 ^ 24

/-- The checks of a field's products by halves, whose own slots are in the parts `zs` of the working space, the second factors' from
`o`. The halves are at `sp` in a square, and at `xp` and `yp` in a product. -/
structure HalfOk (P : Par) (m n o : Nat) (zs : List (Nat × Nat)) (sp xp yp : List Nat) (sq sq' ml ml' : List Instr) : Prop where
  n1 : n ≤ 32
  o32 : o % 32 = 0 ∧ P.al = 0
  sub : SubZ P.zs zs
  win : ∀ z ∈ zs, z.1 + z.2 < 2 ^ 62
  cst : 4 ≤ P.cst.length
  ys : ∀ i < n, o + 32 * i + 32 ≤ P.win ∧ inZ zs (o + 32 * i) = true
  sqr : checkM (hd n) { P with zs } m (bd n (-ul n) (-2 ^ 63)) (bd n (ul n) (2 ^ 63 - 1)) (ul n) o 0 (linR (m - 1) (wds n) (rg 0 n)) sp
    (linR (m - 1) (wds n) (rg 0 n)) sp (wds n) (rg 0 n) (ivO - (1 - nn n) * un n) (ivO + un n) sq sq' = some ()
  mul : checkM (hd n) { P with zs } m (bd n (-ul n) (-2 ^ 63)) (bd n (ul n) (2 ^ 63 - 1)) (ul n) o n (linR (m - 1) (wds n) (rg 0 n)) xp
    (linM (m - 1) (wds n) n) yp (wds n) (rg 0 n) (ivO - (1 - nn n) * un n) (ivO + un n) ml ml' = some ()

theorem rg_lt {n : Nat} (h : n ≤ 32) : ∀ r ∈ rg 0 n, r < 32 := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  have := List.mem_range.1 hj
  show 0 + j < 32; omega

/-- A slot's lane, as an integer. -/
theorem pl_mem {s : State} {o i k : Nat} (ho : o % 32 = 0) : pl 0 s (32 + o / 32 + i) k = (envOf s).m .rdi (o + 32 * i) k := by
  unfold pl leafP
  rw [show Nat.blt (32 + o / 32 + i) 32 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega]
  show ((s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (0 + 32 * (32 + o / 32 + i - 32) + 8 * k)) 64).toInt : Int) = _
  rw [show 0 + 32 * (32 + o / 32 + i - 32) = o + 32 * i by omega]; rfl

theorem Within.envM {N u o n : Nat} {lo hi : Int} {s : State} (h : Within N lo hi s)
    (hu : ∀ i < n, ∀ k < 4, -(u : Int) ≤ (envOf s).m .rdi (o + 32 * i) k ∧ (envOf s).m .rdi (o + 32 * i) k ≤ u) :
    EnvOK s (bndM (bd N lo (-2 ^ 63)) (bd N hi (2 ^ 63 - 1)) u o n) := by
  refine ⟨h.env.v, fun b d k hk => ?_⟩
  by_cases c : b = .rdi ∧ ∃ i < n, d = o + 32 * i
  · obtain ⟨rfl, i, hi, rfl⟩ := c
    have c : (Reg.rdi : Reg) = .rdi ∧ ∃ j < n, o + 32 * i = o + 32 * j := ⟨rfl, i, hi, rfl⟩
    simp only [bndM, c, ite_true, and_self]
    exact hu i hi k hk
  · simp only [bndM, c, ite_false]
    exact h.env.m b d k hk

theorem HalfOk.prods {m : Nat} [NeZero m] {P : Par} {n o : Nat} {zs : List (Nat × Nat)} {sp xp yp : List Nat} {sq sq' ml ml' : List Instr}
    (h : HalfOk P m n o zs sp xp yp sq sq' ml ml') : Prods P m n (32 + o / 32) zs (sq ++ sq') (ml ++ ml') := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn := h.n1
  have hal := h.o32.2
  refine ⟨h.cst, fun {s₀} hc {K x} hA hH => ?_, fun {s₀} hc {K x} hA hH => ?_⟩
  · obtain ⟨hw, hx⟩ := args_reg (N := 1) (by omega) rfl (.inl rfl) hA hH
    rw [Nat.one_mul] at hw
    have hc' := hc.zs h.sub h.win
    refine WP.mono (checkM_wp hm hc' (hw.envM (u := ul n) (o := o) (n := 0) fun i hi => absurd hi (Nat.not_lt_zero i)) (rg_lt hn) (fun i hi => absurd hi (Nat.not_lt_zero i)) (ivO_un n).1 (ivO_un n).2 h.sqr)
      fun s ⟨σ, hs, H⟩ => ?_
    have v := hs.vs hc'.small
    refine ⟨v.mono h.sub, holds_prod v hA hH fun k hk => (hd_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (H k hk).2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      unfold ivO at this; omega
    · have e := hx k hk
      rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.mul_zero] at e
      obtain ⟨⟨V, X, Y, -, hX, hY, hR⟩, -⟩ := H k hk
      rw [linR_ok _ (rg_lt hn), sumL_rg] at hX hY
      rw [sumL_rg] at hR
      have e1 : ofI m X = x k := (ofI_dvd hX).trans e
      have e2 : ofI m Y = x k := (ofI_dvd hY).trans e
      exact (ofI_dvd hR).trans ((ofI_mul X Y).trans (by rw [e1, e2]))
  · have hK (i : Nat) (hi : i < 8) : Hd 0 n s₀ ⟨if i < 4 then 0 else 32 + o / 32, i % 4, (K.getD i .zero).u⟩ (x i) ∧ (K.getD i .zero).u ≤ ux n := by
      have h1 := hH i (by have := hA.len; omega)
      obtain ⟨e1, e2, e3⟩ := hA.reg i hi
      rw [hal] at h1
      generalize K.getD i .zero = a at *
      obtain ⟨b, k, u⟩ := a
      obtain rfl : b = _ := e1
      obtain rfl : k = _ := e2
      exact ⟨h1, e3⟩
    have hX0 (k : Nat) (hk : k < 4) := (hd_reg (al := 0) (o := 0) (n := n) (s := s₀) (k := k) (u := (K.getD k .zero).u) (x := x k) (by omega)).1 (by
      have := (hK k (by omega)).1
      rwa [ite_eq_left hk, Nat.mod_eq_of_lt hk] at this)
    have hY0 (k : Nat) (hk : k < 4) : Hd 0 n s₀ ⟨32 + o / 32, k, (K.getD (4 + k) .zero).u⟩ (x (4 + k)) := by
      have := (hK (4 + k) (by omega)).1
      rwa [ite_eq_right (by omega), show (4 + k) % 4 = k by omega] at this
    have hw : Within n (-ul n) (ul n) s₀ := fun r hr k hk => by
      have := (hX0 k hk).1 r hr
      rw [Nat.zero_add] at this
      exact within_le (hK k (by omega)).2 (ul_ok n).1 this
    have hc' := hc.zs h.sub h.win
    have hy (i : Nat) (hi : i < n) (k : Nat) (hk : k < 4) := (hY0 k hk).bd i hi
    refine WP.mono (checkM_wp hm hc' (hw.envM (u := ul n) (o := o) (n := n) fun i hi k hk => ?_) (rg_lt hn)
      (fun i hi => ⟨by show _ = P.al; have := h.o32.1; omega, h.ys i hi⟩) (ivO_un n).1 (ivO_un n).2 h.mul) fun s ⟨σ, hs, H⟩ => ?_
    · have := hy i hi k hk
      dsimp only at this
      rw [pl_mem h.o32.1] at this
      exact within_le (hK (4 + k) (by omega)).2 (ul_ok n).1 this
    have v := hs.vs hc'.small
    refine ⟨v.mono h.sub, holds_prod v hA hH fun k hk => (hd_reg (by omega)).2 ⟨fun j hj => ?_, ?_⟩⟩
    · have := (H k hk).2 (0 + j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      unfold ivO at this; omega
    · obtain ⟨⟨V, X, Y, hV, hX, hY, hR⟩, -⟩ := H k hk
      rw [linR_ok _ (rg_lt hn), sumL_rg] at hX
      rw [linM, linM_ok] at hY
      rw [sumL_rg] at hR
      have e1 : ofI m X = x k := (ofI_dvd hX).trans (hX0 k hk).2
      have e2 : ofI m Y = x (4 + k) := by
        refine (ofI_dvd hY).trans (Eq.trans (congrArg (ofI m) ?_) (hY0 k hk).val)
        exact sumL_congr fun j hj => (hV j (List.mem_range.1 hj)).trans (pl_mem h.o32.1).symm
      exact (ofI_dvd hR).trans ((ofI_mul X Y).trans (by rw [e1, e2]))

end VG.Proof.Fe48.X86_64
