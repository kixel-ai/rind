module

public import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
public import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PowLit

@[expose] public section

namespace VG.Proof.P256.X86_64.Ifma

/-!
# AVX512_IFMA vector code: terms as integers

The limbs of the field arithmetic are signed: a difference is a `vpsubq`, a
carry a `vpsraq`. `T.int` is the value of a term as an integer, with no
reduction modulo `2⁶⁴`; a quadword the code computes is that integer modulo
`2⁶⁴` (`R64`) wherever each logical shift right is of a number in
`[0, 2⁶⁴)` and each arithmetic one of a number in `[-2⁶³, 2⁶³)`. `T.iv`
bounds each term from the bounds of the registers and memory a block starts
from, and is `none` where a shift's operand might be out of its range;
`iv_ok` proves that a term is `T.int` modulo `2⁶⁴` and within `T.iv` where
the kernel evaluates `T.iv` of concrete terms.
-/

section

open VG VG.X86_64
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4 sel4_lt lo32)
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)

/-- The values a block starts from, as integers: quadword `k` of register
`r`, and of the 32 bytes at `b + d`. -/
structure Env where
  v : Nat → Nat → Int
  m : Reg → Nat → Nat → Int

/-- The registers through which the words of field elements are read, each a number below `2⁶⁴`:
the other quadwords are signed. -/
def uBase (b : Reg) : Bool := b == .rcx || b == .rdx

def envOf (s₀ : State) : Env :=
  ⟨fun r k => (qv s₀ (vreg r) k).toInt,
    fun b d k => if uBase b then ((s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64).toNat : Int)
      else (s₀.mem.readW (s₀.gpr b + BitVec.ofNat 64 (d + 8 * k)) 64).toInt⟩

/-- The value of a term as an integer, with no reductions modulo `2⁶⁴`. -/
def T.int (E : Env) : T → Nat → Int
  | .reg r, k => E.v r k
  | .lit a b c d, k => (pick4 a b c d k : Nat)
  | .ld b d, k => E.m b d k
  | .add a b, k => a.int E k + b.int E k
  | .sub a b, k => a.int E k - b.int E k
  | .shl a n, k => a.int E k * 2 ^ n
  | .shr a n, k => a.int E k / 2 ^ n
  | .sra a n, k => a.int E k / 2 ^ n
  | .mask a j0 j1 j2 j3, k => if 64 ≤ pick4 j0 j1 j2 j3 k then a.int E k else a.int E k % 2 ^ pick4 j0 j1 j2 j3 k
  | .blend a b m, k => if m.testBit k then b.int E k else a.int E k
  | .perm a o, k => a.int E (sel4 o k)
  | .mul a b, k => a.int E k * b.int E k
  | .mad false c a b, k => c.int E k + a.int E k % 2 ^ 52 * (b.int E k % 2 ^ 52) % 2 ^ 52
  | .mad true c a b, k => c.int E k + a.int E k % 2 ^ 52 * (b.int E k % 2 ^ 52) / 2 ^ 52
  | .slr a n j, k => a.int E k * 2 ^ n % 2 ^ 64 / 2 ^ j
  | .sel c a b, k => if c.int E k = 0 then a.int E k else b.int E k

/-- Bounds on what a block starts from, from below and above. -/
structure Bnds where
  vl : Nat → Nat → Int
  vh : Nat → Nat → Int
  ml : Reg → Nat → Nat → Int
  mh : Reg → Nat → Nat → Int

/-- The bound on the low 52 bits of a number in an interval. -/
def cap (x : Int × Int) : Int := if 0 ≤ x.1 ∧ x.2 < 2 ^ 52 then x.2 else 2 ^ 52 - 1

/-- Bounds on a term, from below and above, or `none` where a shift's
operand may be out of range. -/
def T.iv (B : Bnds) : T → Nat → Option (Int × Int)
  | .reg r, k => some (B.vl r k, B.vh r k)
  | .lit a b c d, k => some ((pick4 a b c d k : Nat), (pick4 a b c d k : Nat))
  | .ld b d, k => some (B.ml b d k, B.mh b d k)
  | .add a b, k => (a.iv B k).bind fun x => (b.iv B k).map fun y => (x.1 + y.1, x.2 + y.2)
  | .sub a b, k => (a.iv B k).bind fun x => (b.iv B k).map fun y => (x.1 - y.2, x.2 - y.1)
  | .shl a n, k => (a.iv B k).map fun x => (x.1 * 2 ^ n, x.2 * 2 ^ n)
  | .shr a n, k => (a.iv B k).bind fun x =>
    if 0 ≤ x.1 ∧ x.2 < 2 ^ 64 then some (x.1 / 2 ^ n, x.2 / 2 ^ n) else none
  | .sra a n, k => (a.iv B k).bind fun x =>
    if -2 ^ 63 ≤ x.1 ∧ x.2 < 2 ^ 63 then some (x.1 / 2 ^ n, x.2 / 2 ^ n) else none
  | .mask a j0 j1 j2 j3, k => (a.iv B k).bind fun x =>
    if 64 < pick4 j0 j1 j2 j3 k then none
    else if 64 ≤ pick4 j0 j1 j2 j3 k then some x
    else if 0 ≤ x.1 ∧ x.2 < 2 ^ pick4 j0 j1 j2 j3 k then some x
    else some (0, 2 ^ pick4 j0 j1 j2 j3 k - 1)
  | .blend a b m, k => if m.testBit k then b.iv B k else a.iv B k
  | .perm a o, k => a.iv B (sel4 o k)
  | .mul a b, k => (a.iv B k).bind fun x => (b.iv B k).bind fun y =>
    if 0 ≤ x.1 ∧ x.2 < 2 ^ 32 ∧ 0 ≤ y.1 ∧ y.2 < 2 ^ 32 then some (0, x.2 * y.2) else none
  | .mad false c a b, k => (c.iv B k).bind fun x => (a.iv B k).bind fun _ => (b.iv B k).map fun _ =>
    (x.1, x.2 + (2 ^ 52 - 1))
  | .mad true c a b, k => (c.iv B k).bind fun x => (a.iv B k).bind fun y => (b.iv B k).map fun z =>
    (x.1, x.2 + cap y * cap z / 2 ^ 52)
  | .slr a _ j, k => (a.iv B k).map fun _ => (0, (2 ^ 64 - 1) / 2 ^ j)
  | .sel c a b, k => (c.iv B k).bind fun x => (a.iv B k).bind fun y => (b.iv B k).bind fun z =>
    if -1 ≤ x.1 ∧ x.2 ≤ 0 then some (min y.1 z.1, max y.2 z.2) else none

/-! ### For the kernel

`T.ivN` is `T.iv` on natural numbers, which the kernel computes with: each bound
with `ivO` added, where that is not below zero. -/

/-- What is added to the bounds. -/
def ivO : Nat := 2 ^ 80

/-- `some (l, h)`, if `c`. -/
noncomputable def ivIf (c : Bool) (l h : Nat) : Option (Nat × Nat) := Bool.rec none (some (l, h)) c

/-- `f` of the bounds `o`. -/
noncomputable def ivBind (o : Option (Nat × Nat)) (f : Nat → Nat → Option (Nat × Nat)) : Option (Nat × Nat) :=
  Option.rec none (fun x => Prod.rec (fun l h => f l h) x) o

/-- An integer's bound, with `ivO` added. -/
def ivLeaf (l h : Int) : Option (Nat × Nat) :=
  if 0 ≤ l + ivO ∧ 0 ≤ h + ivO then some ((l + ivO).toNat, (h + ivO).toNat) else none

/-- `cap`. -/
noncomputable def capN (l h : Nat) : Nat :=
  Bool.rec (2 ^ 52 - 1) (Bool.rec (2 ^ 52 - 1) (Nat.sub h ivO) (Nat.blt h (ivO + 2 ^ 52))) (Nat.ble ivO l)

noncomputable def ivAdd (a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ivBind a fun l h => ivBind b fun l' h' =>
    ivIf (Bool.rec false (Nat.ble ivO (Nat.add h h')) (Nat.ble ivO (Nat.add l l')))
      (Nat.sub (Nat.add l l') ivO) (Nat.sub (Nat.add h h') ivO)

noncomputable def ivSub (a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ivBind a fun l h => ivBind b fun l' h' =>
    ivIf (Bool.rec false (Nat.ble l' (Nat.add h ivO)) (Nat.ble h' (Nat.add l ivO)))
      (Nat.sub (Nat.add l ivO) h') (Nat.sub (Nat.add h ivO) l')

noncomputable def ivShl (a : Option (Nat × Nat)) (n : Nat) : Option (Nat × Nat) :=
  ivBind a fun l h =>
    ivIf (Bool.rec false (Nat.ble (Nat.mul ivO (Nat.pow 2 n)) (Nat.add (Nat.mul h (Nat.pow 2 n)) ivO))
        (Nat.ble (Nat.mul ivO (Nat.pow 2 n)) (Nat.add (Nat.mul l (Nat.pow 2 n)) ivO)))
      (Nat.sub (Nat.add (Nat.mul l (Nat.pow 2 n)) ivO) (Nat.mul ivO (Nat.pow 2 n)))
      (Nat.sub (Nat.add (Nat.mul h (Nat.pow 2 n)) ivO) (Nat.mul ivO (Nat.pow 2 n)))

noncomputable def ivShr (a : Option (Nat × Nat)) (n : Nat) : Option (Nat × Nat) :=
  ivBind a fun l h =>
    ivIf (Bool.rec false (Nat.blt h (ivO + 2 ^ 64)) (Bool.rec false (Nat.ble ivO h) (Nat.ble ivO l)))
      (Nat.add (Nat.div (Nat.sub l ivO) (Nat.pow 2 n)) ivO) (Nat.add (Nat.div (Nat.sub h ivO) (Nat.pow 2 n)) ivO)

noncomputable def ivSra (a : Option (Nat × Nat)) (n : Nat) : Option (Nat × Nat) :=
  ivBind a fun l h =>
    ivIf (Bool.rec false (Nat.blt h (ivO + 2 ^ 63)) (Nat.ble (ivO - 2 ^ 63) l))
      (Nat.div (Nat.add l (Nat.mul ivO (Nat.pred (Nat.pow 2 n)))) (Nat.pow 2 n))
      (Nat.div (Nat.add h (Nat.mul ivO (Nat.pred (Nat.pow 2 n)))) (Nat.pow 2 n))

noncomputable def ivMask (a : Option (Nat × Nat)) (j : Nat) : Option (Nat × Nat) :=
  ivBind a fun l h =>
    Bool.rec
      (Bool.rec
        (Bool.rec (some (ivO, Nat.add (Nat.pred (Nat.pow 2 j)) ivO)) (some (l, h))
          (Bool.rec false (Nat.blt h (Nat.add ivO (Nat.pow 2 j))) (Nat.ble ivO l)))
        (some (l, h)) (Nat.ble 64 j))
      none (Nat.blt 64 j)

noncomputable def ivMad (h : Bool) (c a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ivBind c fun l u => ivBind a fun l' u' => ivBind b fun l'' u'' =>
    Bool.rec (some (l, Nat.add u (2 ^ 52 - 1)))
      (ivIf (Bool.rec false (Nat.ble ivO u'') (Nat.ble ivO u')) l
        (Nat.add u (Nat.div (Nat.mul (capN l' u') (capN l'' u'')) (2 ^ 52)))) h

noncomputable def ivMul (a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ivBind a fun l h => ivBind b fun l' h' =>
    ivIf (Bool.rec false (Bool.rec false (Nat.blt h' (ivO + 2 ^ 32)) (Nat.blt h (ivO + 2 ^ 32)))
        (Bool.rec false (Bool.rec false (Nat.ble ivO l') (Nat.ble ivO l)) (Bool.rec false (Nat.ble ivO h') (Nat.ble ivO h))))
      ivO (Nat.add (Nat.mul (Nat.sub h ivO) (Nat.sub h' ivO)) ivO)

noncomputable def ivSlr (a : Option (Nat × Nat)) (j : Nat) : Option (Nat × Nat) :=
  ivBind a fun _ _ => some (ivO, Nat.add (Nat.div (2 ^ 64 - 1) (Nat.pow 2 j)) ivO)

noncomputable def ivSel (c a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
  ivBind c fun l u => ivBind a fun l' u' => ivBind b fun l'' u'' =>
    ivIf (Bool.rec false (Nat.ble u ivO) (Nat.ble (ivO - 1) l)) (Nat.sub l' (Nat.sub l' l''))
      (Nat.add (Nat.sub u' u'') u'')

noncomputable def T.ivN (B : Bnds) (t : T) : Nat → Option (Nat × Nat) :=
  T.rec (motive := fun _ => Nat → Option (Nat × Nat)) (fun r k => ivLeaf (B.vl r k) (B.vh r k))
    (fun a b c d k => some (Nat.add (pick4 a b c d k) ivO, Nat.add (pick4 a b c d k) ivO))
    (fun b d k => ivLeaf (B.ml b d k) (B.mh b d k)) (fun _ _ a b k => ivAdd (a k) (b k))
    (fun _ _ a b k => ivSub (a k) (b k)) (fun _ n a k => ivShl (a k) n) (fun _ n a k => ivShr (a k) n)
    (fun _ n a k => ivSra (a k) n) (fun _ j0 j1 j2 j3 a k => ivMask (a k) (pick4 j0 j1 j2 j3 k))
    (fun _ _ m a b k => Bool.rec (a k) (b k) (m.testBit k)) (fun _ o a k => a (sel4 o k))
    (fun _ _ a b k => ivMul (a k) (b k))
    (fun h _ _ _ c a b k => ivMad h (c k) (a k) (b k)) (fun _ _ j a k => ivSlr (a k) j)
    (fun _ _ _ c a b k => ivSel (c k) (a k) (b k)) t

/-- `x` is the bounds `y`, with `ivO` added. -/
def IvRep (x : Nat × Nat) (y : Int × Int) : Prop := y.1 = (x.1 : Int) - ivO ∧ y.2 = (x.2 : Int) - ivO

theorem ivIf_some {c : Bool} {l h : Nat} {x : Nat × Nat} (e : ivIf c l h = some x) : c = true ∧ x = (l, h) := by
  cases c with
  | false => cases e
  | true => exact ⟨rfl, (Option.some.inj e).symm⟩

theorem ivBind_some {o : Option (Nat × Nat)} {f : Nat → Nat → Option (Nat × Nat)} {x : Nat × Nat}
    (e : ivBind o f = some x) : ∃ l h, o = some (l, h) ∧ f l h = some x := by
  cases o with
  | none => cases e
  | some p => exact ⟨p.1, p.2, rfl, e⟩

theorem ivLeaf_some {l h : Int} {x : Nat × Nat} (e : ivLeaf l h = some x) : IvRep x (l, h) := by
  unfold ivLeaf at e
  split at e
  · rename_i hc
    cases e
    exact ⟨by simp only; omega_using [hc], by simp only; omega_using [hc]⟩
  · cases e

theorem bool_rec_and (a b : Bool) : (Bool.rec false b a : Bool) = (a && b) := by cases a <;> rfl

theorem ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun hb => h (Nat.blt_eq.mp hb)

theorem two_pow_cast (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := (Int.natCast_pow 2 n).symm

theorem capN_eq {l h : Nat} {y : Int × Int} (hy : IvRep (l, h) y) (c3 : ivO ≤ h) : cap y = (capN l h : Int) := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨h1, h2⟩ := hy
  simp only at h1 h2
  unfold cap capN
  simp only
  by_cases c1 : ivO ≤ l
  · rw [Nat.ble_eq.mpr c1]
    by_cases c2 : h < ivO + 2 ^ 52
    · rw [Nat.blt_eq.mpr c2, ite_eq_left (by omega_using [h1, h2, c1, c2])]
      show y2 = ((h - ivO : Nat) : Int)
      omega_using [h2, c3]
    · rw [blt_false c2, ite_eq_right (by omega_using [h1, h2, c1, c2])]
      rfl
  · rw [ble_false c1, ite_eq_right (by omega_using [h1, h2, c1])]
    rfl

theorem T.ivN_ok (B : Bnds) : ∀ (t : T) (k : Nat) {x : Nat × Nat}, t.ivN B k = some x →
    ∃ y, t.iv B k = some y ∧ IvRep x y := by
  intro t
  induction t with
  | reg r => exact fun k x e => ⟨_, rfl, ivLeaf_some e⟩
  | lit a b c d =>
    intro k x e
    cases Option.some.inj e
    exact ⟨_, rfl, by show _ = ((_ + ivO : Nat) : Int) - ivO; omega_using [], by show _ = ((_ + ivO : Nat) : Int) - ivO; omega_using []⟩
  | ld b d => exact fun k x e => ⟨_, rfl, ivLeaf_some e⟩
  | add a b iha ihb =>
    intro k x e
    have e : ivAdd (T.ivN B a k) (T.ivN B b k) = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨l', h', eb, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    obtain ⟨z, hz, s1, s2⟩ := ihb k eb
    have c1 : ivO ≤ l + l' := c.1
    have c2 : ivO ≤ h + h' := c.2
    refine ⟨_, by rw [T.iv, hy, hz]; rfl, ?_, ?_⟩
    · show y.1 + z.1 = ((l + l' - ivO : Nat) : Int) - ivO
      omega_using [r1, s1, c1]
    · show y.2 + z.2 = ((h + h' - ivO : Nat) : Int) - ivO
      omega_using [r2, s2, c2]
  | sub a b iha ihb =>
    intro k x e
    have e : ivSub (T.ivN B a k) (T.ivN B b k) = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨l', h', eb, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    obtain ⟨z, hz, s1, s2⟩ := ihb k eb
    have c1 : h' ≤ l + ivO := c.1
    have c2 : l' ≤ h + ivO := c.2
    refine ⟨_, by rw [T.iv, hy, hz]; rfl, ?_, ?_⟩
    · show y.1 - z.2 = ((l + ivO - h' : Nat) : Int) - ivO
      omega_using [r1, s2, c1]
    · show y.2 - z.1 = ((h + ivO - l' : Nat) : Int) - ivO
      omega_using [r2, s1, c2]
  | shl a n iha =>
    intro k x e
    have e : ivShl (T.ivN B a k) n = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    have key (u : Nat) (v : Int) (hv : v = (u : Int) - ivO) (hu : ivO * 2 ^ n ≤ u * 2 ^ n + ivO) :
        v * 2 ^ n = ((u * 2 ^ n + ivO - ivO * 2 ^ n : Nat) : Int) - ivO := by
      rw [hv, Int.sub_mul, two_pow_cast, ← Int.natCast_mul, ← Int.natCast_mul]
      generalize u * 2 ^ n = p at *
      generalize ivO * 2 ^ n = q at *
      omega_using [hu]
    exact ⟨_, by rw [T.iv, hy]; rfl, key l y.1 r1 c.1, key h y.2 r2 c.2⟩
  | shr a n iha =>
    intro k x e
    have e : ivShr (T.ivN B a k) n = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    rw [bool_rec_and, bool_rec_and, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    have key (u : Nat) (v : Int) (hv : v = (u : Int) - ivO) (hu : ivO ≤ u) :
        v / 2 ^ n = (((u - ivO) / 2 ^ n + ivO : Nat) : Int) - ivO := by
      rw [show v = ((u - ivO : Nat) : Int) by omega_using [hv, hu], two_pow_cast, ← Int.natCast_ediv]
      omega_using []
    refine ⟨(y.1 / 2 ^ n, y.2 / 2 ^ n), ?_, key l y.1 r1 c.1.1, key h y.2 r2 c.1.2⟩
    rw [T.iv, hy]
    exact ite_eq_left ⟨by simp only at r1; omega_using [r1, c], by have := c.2; omega_using [r2, this]⟩
  | sra a n iha =>
    intro k x e
    have e : ivSra (T.ivN B a k) n = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    have key (u : Nat) (v : Int) (hv : v = (u : Int) - ivO) :
        v / 2 ^ n = (((u + ivO * Nat.pred (2 ^ n)) / 2 ^ n : Nat) : Int) - ivO := by
      have hp : 0 < 2 ^ n := Nat.two_pow_pos n
      have e1 : ((u + ivO * Nat.pred (2 ^ n) : Nat) : Int) = v + (ivO : Int) * (2 ^ n : Nat) := by
        rw [Nat.pred_eq_sub_one, Nat.mul_sub, Nat.mul_one, hv, ← Int.natCast_mul]
        have : ivO ≤ ivO * 2 ^ n := Nat.le_mul_of_pos_right _ hp
        generalize ivO * 2 ^ n = p at *
        omega_using [this]
      rw [Int.natCast_ediv, e1, Int.add_mul_ediv_right _ _ (by omega_using [hp]), two_pow_cast]
      omega_using []
    refine ⟨(y.1 / 2 ^ n, y.2 / 2 ^ n), ?_, key l y.1 r1, key h y.2 r2⟩
    rw [T.iv, hy]
    have c1 : ivO - 2 ^ 63 ≤ l := c.1
    have c2 : h < ivO + 2 ^ 63 := c.2
    have hO : (2 : Nat) ^ 63 ≤ ivO := by decide
    exact ite_eq_left ⟨by simp only at r1; omega_using [r1, c1, hO], by simp only at r2; omega_using [r2, c2]⟩
  | mask a j0 j1 j2 j3 iha =>
    intro k x e
    have e : ivMask (T.ivN B a k) (pick4 j0 j1 j2 j3 k) = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    simp only at r1 r2
    revert e
    generalize hj : pick4 j0 j1 j2 j3 k = j
    intro e
    rw [T.iv, hy]
    simp only [Option.bind_some, hj]
    by_cases c1 : 64 < j
    · rw [Nat.blt_eq.mpr c1] at e; cases e
    rw [blt_false c1] at e
    rw [ite_eq_right c1]
    by_cases c2 : 64 ≤ j
    · rw [Nat.ble_eq.mpr c2] at e
      cases Option.some.inj e
      exact ⟨y, ite_eq_left c2, r1, r2⟩
    rw [ble_false c2, bool_rec_and] at e
    rw [ite_eq_right c2]
    by_cases c3 : ivO ≤ l ∧ h < ivO + 2 ^ j
    · rw [Nat.ble_eq.mpr c3.1, show Nat.blt h (Nat.add ivO (Nat.pow 2 j)) = true from Nat.blt_eq.mpr c3.2] at e
      cases Option.some.inj e
      refine ⟨y, ite_eq_left ⟨by omega_using [r1, c3], ?_⟩, r1, r2⟩
      rw [two_pow_cast]
      omega_using [r2, c3]
    · have hb : (Nat.ble ivO l && Nat.blt h (Nat.add ivO (Nat.pow 2 j))) = false :=
        Bool.eq_false_iff.mpr fun hb => c3 (by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb; exact hb)
      rw [hb] at e
      cases Option.some.inj e
      have hp : 0 < 2 ^ j := Nat.two_pow_pos j
      refine ⟨_, ite_eq_right fun hc => c3 ?_, ?_, ?_⟩
      · rw [two_pow_cast] at hc
        exact ⟨by omega_using [r1, hc], by omega_using [r2, hc]⟩
      · show (0 : Int) = (ivO : Int) - ivO
        omega_using []
      · show (2 : Int) ^ j - 1 = ((Nat.pred (2 ^ j) + ivO : Nat) : Int) - ivO
        rw [two_pow_cast, Nat.pred_eq_sub_one]
        omega_using [hp]
  | blend a b m iha ihb =>
    intro k x e
    rw [T.iv]
    cases hm : m.testBit k with
    | true => exact ihb k (by simpa only [T.ivN, hm] using e)
    | false => exact iha k (by simpa only [T.ivN, hm] using e)
  | perm a o iha => exact fun k x e => iha (sel4 o k) e
  | mul a b iha ihb =>
    intro k x e
    have e : ivMul (T.ivN B a k) (T.ivN B b k) = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨l', h', eb, e⟩ := ivBind_some e
    obtain ⟨c, rfl⟩ := ivIf_some e
    simp only [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at c
    obtain ⟨y, hy, r1, r2⟩ := iha k ea
    obtain ⟨z, hz, s1, s2⟩ := ihb k eb
    simp only at r1 r2 s1 s2
    refine ⟨(0, y.2 * z.2), ?_, ?_, ?_⟩
    · rw [T.iv, hy, hz]
      exact ite_eq_left ⟨by omega_using [r1, c], by omega_using [r2, c], by omega_using [s1, c], by omega_using [s2, c]⟩
    · show (0 : Int) = (ivO : Int) - ivO
      omega_using []
    · show y.2 * z.2 = (((h - ivO) * (h' - ivO) + ivO : Nat) : Int) - ivO
      rw [show y.2 = ((h - ivO : Nat) : Int) by omega_using [r2, c], show z.2 = ((h' - ivO : Nat) : Int) by omega_using [s2, c],
        ← Int.natCast_mul]
      omega_using []
  | mad hi c a b ihc iha ihb =>
    intro k x e
    have e : ivMad hi (T.ivN B c k) (T.ivN B a k) (T.ivN B b k) = some x := e
    obtain ⟨l, u, ec, e⟩ := ivBind_some e
    obtain ⟨l', u', ea, e⟩ := ivBind_some e
    obtain ⟨l'', u'', eb, e⟩ := ivBind_some e
    obtain ⟨y, hy, r1, r2⟩ := ihc k ec
    obtain ⟨y', hy', r'⟩ := iha k ea
    obtain ⟨y'', hy'', r''⟩ := ihb k eb
    simp only at r1 r2
    cases hi with
    | false =>
      cases Option.some.inj e
      refine ⟨(y.1, y.2 + (2 ^ 52 - 1)), by rw [T.iv, hy, hy', hy'']; rfl, r1, ?_⟩
      show y.2 + (2 ^ 52 - 1) = ((u + (2 ^ 52 - 1) : Nat) : Int) - ivO
      omega_using [r2]
    | true =>
      obtain ⟨c, rfl⟩ := ivIf_some e
      rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
      refine ⟨(y.1, y.2 + cap y' * cap y'' / 2 ^ 52), by rw [T.iv, hy, hy', hy'']; rfl, r1, ?_⟩
      show y.2 + cap y' * cap y'' / 2 ^ 52 = ((u + capN l' u' * capN l'' u'' / 2 ^ 52 : Nat) : Int) - ivO
      rw [capN_eq r' c.1, capN_eq r'' c.2, ← Int.natCast_mul]
      omega_using [r2]
  | slr a n j iha =>
    intro k x e
    have e : ivSlr (T.ivN B a k) j = some x := e
    obtain ⟨l, h, ea, e⟩ := ivBind_some e
    obtain ⟨y, hy, -⟩ := iha k ea
    cases Option.some.inj e
    refine ⟨_, by rw [T.iv, hy]; rfl, ?_, ?_⟩
    · show (0 : Int) = (ivO : Int) - ivO
      omega_using []
    · show (2 ^ 64 - 1) / (2 : Int) ^ j = (((2 ^ 64 - 1) / 2 ^ j + ivO : Nat) : Int) - ivO
      rw [two_pow_cast j, show ((2 : Int) ^ 64 - 1) = ((2 ^ 64 - 1 : Nat) : Int) from rfl, ← Int.natCast_ediv]
      omega_using []
  | sel c a b ihc iha ihb =>
    intro k x e
    have e : ivSel (T.ivN B c k) (T.ivN B a k) (T.ivN B b k) = some x := e
    obtain ⟨l, u, ec, e⟩ := ivBind_some e
    obtain ⟨l', u', ea, e⟩ := ivBind_some e
    obtain ⟨l'', u'', eb, e⟩ := ivBind_some e
    obtain ⟨g, rfl⟩ := ivIf_some e
    rw [bool_rec_and, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at g
    obtain ⟨y, hy, r1, r2⟩ := ihc k ec
    obtain ⟨y', hy', r1', r2'⟩ := iha k ea
    obtain ⟨y'', hy'', r1'', r2''⟩ := ihb k eb
    simp only at r1 r2 r1' r2' r1'' r2''
    have hO : 1 ≤ ivO := by decide
    refine ⟨(min y'.1 y''.1, max y'.2 y''.2), ?_, ?_, ?_⟩
    · rw [T.iv, hy, hy', hy'']
      exact ite_eq_left ⟨by omega_using [r1, g, hO], by omega_using [r2, g]⟩
    · show min y'.1 y''.1 = ((l' - (l' - l'') : Nat) : Int) - ivO
      omega_using [r1', r1'']
    · show max y'.2 y''.2 = ((u' - u'' + u'' : Nat) : Int) - ivO
      omega_using [r2', r2'']

/-- What a block starts from is within `B`. -/
structure EnvOK (s₀ : State) (B : Bnds) : Prop where
  v : ∀ r k, k < 4 → B.vl r k ≤ (envOf s₀).v r k ∧ (envOf s₀).v r k ≤ B.vh r k
  m : ∀ b d k, k < 4 → B.ml b d k ≤ (envOf s₀).m b d k ∧ (envOf s₀).m b d k ≤ B.mh b d k

/-! ## Quadwords as integers modulo `2⁶⁴` -/

/-- The quadword `x` is the integer `X` modulo `2⁶⁴`. -/
def R64 (x : BitVec 64) (X : Int) : Prop := x.toNat = (X % 2 ^ 64).toNat

theorem R64.toInt (x : BitVec 64) : R64 x x.toInt := by
  have := x.isLt
  rw [R64, BitVec.toInt_eq_toNat_cond]
  split <;> omega_using []

theorem R64.toNat (x : BitVec 64) : R64 x (x.toNat : Int) := by
  have := x.isLt
  rw [R64]; omega_using []

theorem R64.ofNat (w : Nat) : R64 (BitVec.ofNat 64 w) (w : Int) := by
  rw [R64, BitVec.toNat_ofNat]; omega_using []

theorem R64.add {x y : BitVec 64} {X Y : Int} (hx : R64 x X) (hy : R64 y Y) : R64 (x + y) (X + Y) := by
  rw [R64] at *; rw [BitVec.toNat_add]; omega_using [hx, hy]

theorem R64.sub {x y : BitVec 64} {X Y : Int} (hx : R64 x X) (hy : R64 y Y) : R64 (x - y) (X - Y) := by
  have := y.isLt
  rw [R64] at *; rw [BitVec.toNat_sub]; omega_using [hx, hy]

/-- A number in `[0, 2⁶⁴)` is its quadword's. -/
theorem R64.nat {x : BitVec 64} {X : Int} (hx : R64 x X) (h0 : 0 ≤ X) (h1 : X < 2 ^ 64) : (x.toNat : Int) = X := by
  rw [R64] at hx; omega_using [hx, h0, h1]

/-- A number in `[-2⁶³, 2⁶³)` is its quadword's, signed. -/
theorem R64.int {x : BitVec 64} {X : Int} (hx : R64 x X) (h0 : -2 ^ 63 ≤ X) (h1 : X < 2 ^ 63) : x.toInt = X := by
  have := x.isLt
  rw [R64] at hx
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega_arith

theorem emod_mul_pow (X : Int) (q : Int) : (X % 2 ^ 64 * q) % 2 ^ 64 = (X * q) % 2 ^ 64 := by
  have e : X * q = X % 2 ^ 64 * q + 2 ^ 64 * (X / 2 ^ 64 * q) := by
    have : X = X % 2 ^ 64 + 2 ^ 64 * (X / 2 ^ 64) := by omega_using []
    grind
  rw [e, Int.add_mul_emod_self_left]

theorem R64.shl {x : BitVec 64} {X : Int} (hx : R64 x X) (n : Nat) : R64 (x <<< n) (X * 2 ^ n) := by
  rw [R64] at *
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, ← emod_mul_pow]
  have h0 : 0 ≤ X % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hN, Int.toNat_natCast, show ((N : Int) * 2 ^ n) = ((N * 2 ^ n : Nat) : Int) by push_cast; rfl]
  omega_using []

theorem R64.shr {x : BitVec 64} {X : Int} (hx : R64 x X) (h0 : 0 ≤ X) (h1 : X < 2 ^ 64) (n : Nat) :
    R64 (x >>> n) (X / 2 ^ n) := by
  have e := hx.nat h0 h1
  rw [R64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← e,
    show ((x.toNat : Int) / 2 ^ n) = ((x.toNat / 2 ^ n : Nat) : Int) by push_cast; rfl]
  have := Nat.div_le_self x.toNat (2 ^ n)
  have := x.isLt
  generalize x.toNat / 2 ^ n = K at *
  omega_using [this]

theorem R64.sra {x : BitVec 64} {X : Int} (hx : R64 x X) (h0 : -2 ^ 63 ≤ X) (h1 : X < 2 ^ 63) (n : Nat) :
    R64 (x.sshiftRight n) (X / 2 ^ n) := by
  have e := hx.int h0 h1
  have r := R64.toInt (x.sshiftRight n)
  rw [BitVec.toInt_sshiftRight, e, Int.shiftRight_eq_div_pow] at r
  exact r

theorem R64.mask {x : BitVec 64} {X : Int} (hx : R64 x X) {j : Nat} (hj : j ≤ 64) :
    R64 (x &&& BitVec.ofNat 64 (2 ^ j - 1)) (if 64 ≤ j then X else X % 2 ^ j) := by
  have hp : 2 ^ j ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hj
  have hp0 : 0 < 2 ^ j := Nat.pos_of_ne_zero (by simp)
  have e : (x &&& BitVec.ofNat 64 (2 ^ j - 1)).toNat = x.toNat % 2 ^ j := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hp]), Nat.and_two_pow_sub_one_eq_mod]
  rw [R64] at *
  rw [e]
  split
  · rename_i h64
    have : j = 64 := by omega_using [hj, h64]
    subst this
    have := x.isLt
    omega_using [hx]
  · have h0 : 0 ≤ X % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
    have d : ((2 : Int) ^ j) ∣ 2 ^ 64 := ⟨2 ^ (64 - j), by rw [← Int.pow_add]; congr 1; omega_using [hj]⟩
    have e2 : X % 2 ^ j = ((N % 2 ^ j : Nat) : Int) := by
      rw [← Int.emod_emod_of_dvd X d, hN]; push_cast; rfl
    rw [hx, hN, Int.toNat_natCast, e2]
    have := Nat.mod_lt N hp0
    omega_using [hp]

theorem R64.mad {c a b : BitVec 64} {C A B : Int} (hc : R64 c C) (ha : R64 a A) (hb : R64 b B) (h : Bool) :
    R64 (mad52 h c a b) (C + (if h then A % 2 ^ 52 * (B % 2 ^ 52) / 2 ^ 52 else A % 2 ^ 52 * (B % 2 ^ 52) % 2 ^ 52)) := by
  have a0 : 0 ≤ A % 2 ^ 52 := Int.emod_nonneg _ (by decide)
  have b0 : 0 ≤ B % 2 ^ 52 := Int.emod_nonneg _ (by decide)
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le a0
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le b0
  have ea : a.toNat % 2 ^ 52 = M := by rw [R64] at ha; omega_using [ha, hM]
  have eb : b.toNat % 2 ^ 52 = N := by rw [R64] at hb; omega_using [hb, hN]
  rw [R64] at *
  rw [mad52_toNat, ea, eb, hM, hN, show ((M : Int) * (N : Int)) = ((M * N : Nat) : Int) by push_cast; rfl]
  generalize M * N = Q
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega_using [hc]

theorem R64.mul {x y : BitVec 64} {X Y : Int} (hx : R64 x X) (hy : R64 y Y) (x0 : 0 ≤ X) (x1 : X < 2 ^ 32) (y0 : 0 ≤ Y)
    (y1 : Y < 2 ^ 32) : R64 (lo32 x * lo32 y) (X * Y) := by
  have lo (x : BitVec 64) (X : Int) (hx : R64 x X) (h0 : 0 ≤ X) (h1 : X < 2 ^ 32) : ((lo32 x).toNat : Int) = X := by
    have e := hx.nat h0 (by omega_using [h1])
    have : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
      simp only [lo32, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      omega_using []
    omega_using [this, e, h1]
  have ex := lo x X hx x0 x1
  have ey := lo y Y hy y0 y1
  subst ex ey
  rw [R64, BitVec.toNat_mul, ← Int.natCast_mul]
  omega_using []

theorem R64.slr {x : BitVec 64} {X : Int} (hx : R64 x X) (n j : Nat) :
    R64 ((x <<< n) >>> j) (X * 2 ^ n % 2 ^ 64 / 2 ^ j) := by
  have h1 : R64 (x <<< n) (X * 2 ^ n % 2 ^ 64) := by
    have := hx.shl n
    rw [R64] at this ⊢
    rw [this, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  exact h1.shr (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) j

theorem R64.sel {c a b : BitVec 64} {C A B : Int} (hc : R64 c C) (ha : R64 a A) (hb : R64 b B)
    (h0 : -1 ≤ C) (h1 : C ≤ 0) :
    R64 ((c &&& b) ||| (~~~c &&& a)) (if C = 0 then A else B) := by
  by_cases hC : C = 0
  · subst hC
    have e : c = 0#64 := BitVec.eq_of_toNat_eq (by rw [R64] at hc; rw [hc]; rfl)
    subst e
    rw [BitVec.zero_and, BitVec.zero_or, BitVec.not_zero, BitVec.allOnes_and]
    simpa using ha
  · have hC1 : C = -1 := by omega_using [h0, h1, hC]
    subst hC1
    have e : c = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by rw [R64] at hc; rw [hc]; rfl)
    subst e
    rw [BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.or_zero]
    simpa using hb

/-! ## Terms -/

theorem cap_ge {X : Int} {x : Int × Int} (h1 : x.1 ≤ X) (h2 : X ≤ x.2) : X % 2 ^ 52 ≤ cap x := by
  unfold cap
  split
  · rename_i h
    rw [Int.emod_eq_of_lt (by omega_using [h1, h]) (by omega_using [h2, h])]; exact h2
  · have := Int.emod_lt_of_pos X (show (0 : Int) < 2 ^ 52 by decide)
    omega_using []

theorem cap_nonneg {X : Int} {x : Int × Int} (h1 : x.1 ≤ X) (h2 : X ≤ x.2) : 0 ≤ cap x :=
  Int.le_trans (Int.emod_nonneg _ (by decide)) (cap_ge h1 h2)

theorem pow_pos' (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

/-- A term is `T.int` modulo `2⁶⁴`, within `T.iv`. -/
theorem iv_ok {s₀ : State} {B : Bnds} (hB : EnvOK s₀ B) :
    ∀ (t : T) (k : Nat) (iv : Int × Int), k < 4 → t.iv B k = some iv →
      R64 (t.eval s₀ k) (t.int (envOf s₀) k) ∧ iv.1 ≤ t.int (envOf s₀) k ∧ t.int (envOf s₀) k ≤ iv.2 := by
  intro t
  induction t with
  | reg r =>
    intro k iv hk h
    simp only [T.iv, Option.some.injEq] at h
    subst h
    exact ⟨R64.toInt _, hB.v r k hk⟩
  | lit a b c d =>
    intro k iv hk h
    simp only [T.iv, Option.some.injEq] at h
    subst h
    exact ⟨R64.ofNat _, Int.le_refl _, Int.le_refl _⟩
  | ld b d =>
    intro k iv hk h
    simp only [T.iv, Option.some.injEq] at h
    subst h
    refine ⟨?_, hB.m b d k hk⟩
    simp only [T.int, envOf]
    split
    · exact R64.toNat _
    · exact R64.toInt _
  | add a b iha ihb =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    obtain ⟨rb, lb, ub⟩ := ihb k y hk hy
    exact ⟨ra.add rb, Int.add_le_add la lb, Int.add_le_add ua ub⟩
  | sub a b iha ihb =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    obtain ⟨rb, lb, ub⟩ := ihb k y hk hy
    exact ⟨ra.sub rb, Int.sub_le_sub la ub, Int.sub_le_sub ua lb⟩
  | shl a n iha =>
    intro k iv hk h
    simp only [T.iv, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    exact ⟨ra.shl n, Int.mul_le_mul_of_nonneg_right la (Int.le_of_lt (pow_pos' n)),
      Int.mul_le_mul_of_nonneg_right ua (Int.le_of_lt (pow_pos' n))⟩
  | shr a n iha =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i hr
    cases h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    exact ⟨ra.shr (by omega_using [hr, la]) (by omega_using [hr, ua]) n, Int.ediv_le_ediv (pow_pos' n) la, Int.ediv_le_ediv (pow_pos' n) ua⟩
  | sra a n iha =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i hr
    cases h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    exact ⟨ra.sra (by omega_using [hr, la]) (by omega_using [hr, ua]) n, Int.ediv_le_ediv (pow_pos' n) la, Int.ediv_le_ediv (pow_pos' n) ua⟩
  | mask a j0 j1 j2 j3 iha =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    simp only [T.eval, T.int]
    generalize pick4 j0 j1 j2 j3 k = j at h ⊢
    split at h
    case isTrue => cases h
    rename_i hj
    refine ⟨ra.mask (by omega_using [hj]), ?_⟩
    split at h
    · rename_i h64
      cases h
      simp only [h64, ↓reduceIte]; exact ⟨la, ua⟩
    · rename_i h64
      simp only [h64, ↓reduceIte]
      split at h
      · rename_i hr
        cases h
        rw [Int.emod_eq_of_lt (by omega_using [la, hr]) (by omega_using [ua, hr])]; exact ⟨la, ua⟩
      · cases h
        have := Int.emod_lt_of_pos (a.int (envOf s₀) k) (pow_pos' j)
        exact ⟨Int.emod_nonneg _ (Int.ne_of_gt (pow_pos' j)), by omega_using []⟩
  | blend a b m iha ihb =>
    intro k iv hk h
    simp only [T.iv] at h
    simp only [T.eval, T.int]
    split at h
    · rename_i hm; simp only [hm, ↓reduceIte]; exact ihb k iv hk h
    · rename_i hm; simp only [hm]; exact iha k iv hk h
  | perm a o iha =>
    intro k iv hk h
    exact iha (sel4 o k) iv (sel4_lt _ _) h
  | mul a b iha ihb =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i hr
    cases h
    obtain ⟨ra, la, ua⟩ := iha k x hk hx
    obtain ⟨rb, lb, ub⟩ := ihb k y hk hy
    have a0 := Int.le_trans hr.1 la
    have b0 := Int.le_trans hr.2.2.1 lb
    exact ⟨ra.mul rb a0 (Int.lt_of_le_of_lt ua hr.2.1) b0 (Int.lt_of_le_of_lt ub hr.2.2.2), Int.mul_nonneg a0 b0,
      Int.mul_le_mul ua ub b0 (Int.le_trans a0 ua)⟩
  | mad hh c a b ihc iha ihb =>
    intro k iv hk h
    cases hh with
    | false =>
      simp only [T.iv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
      obtain ⟨rc, lc, uc⟩ := ihc k x hk hx
      obtain ⟨ra, -, -⟩ := iha k y hk hy
      obtain ⟨rb, -, -⟩ := ihb k z hk hz
      refine ⟨rc.mad ra rb false, ?_, ?_⟩
      · have := Int.emod_nonneg (a.int (envOf s₀) k % 2 ^ 52 * (b.int (envOf s₀) k % 2 ^ 52))
          (show (2 : Int) ^ 52 ≠ 0 by decide)
        simp only [T.int]; omega_using [lc]
      · have := Int.emod_lt_of_pos (a.int (envOf s₀) k % 2 ^ 52 * (b.int (envOf s₀) k % 2 ^ 52))
          (show (0 : Int) < 2 ^ 52 by decide)
        simp only [T.int]; omega_using [uc]
    | true =>
      simp only [T.iv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
      obtain ⟨rc, lc, uc⟩ := ihc k x hk hx
      obtain ⟨ra, la, ua⟩ := iha k y hk hy
      obtain ⟨rb, lb, ub⟩ := ihb k z hk hz
      have a0 : 0 ≤ a.int (envOf s₀) k % 2 ^ 52 := Int.emod_nonneg _ (by decide)
      have b0 : 0 ≤ b.int (envOf s₀) k % 2 ^ 52 := Int.emod_nonneg _ (by decide)
      have hp : a.int (envOf s₀) k % 2 ^ 52 * (b.int (envOf s₀) k % 2 ^ 52) ≤ cap y * cap z :=
        Int.mul_le_mul (cap_ge la ua) (cap_ge lb ub) b0 (cap_nonneg la ua)
      refine ⟨rc.mad ra rb true, ?_, ?_⟩
      · have := Int.ediv_nonneg (Int.mul_nonneg a0 b0) (show (0 : Int) ≤ 2 ^ 52 by decide)
        simp only [T.int]; omega_using [lc, this]
      · have := Int.ediv_le_ediv (show (0 : Int) < 2 ^ 52 by decide) hp
        simp only [T.int]; omega_using [uc, hp]
  | slr a n j iha =>
    intro k iv hk h
    simp only [T.iv, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨ra, -, -⟩ := iha k x hk hx
    have h0 : 0 ≤ a.int (envOf s₀) k * 2 ^ n % 2 ^ 64 := Int.emod_nonneg _ (by decide)
    have h1 : a.int (envOf s₀) k * 2 ^ n % 2 ^ 64 ≤ 2 ^ 64 - 1 := by
      have := Int.emod_lt_of_pos (a.int (envOf s₀) k * 2 ^ n) (show (0 : Int) < 2 ^ 64 by decide)
      omega_using []
    exact ⟨ra.slr n j, Int.ediv_nonneg h0 (Int.le_of_lt (pow_pos' j)), Int.ediv_le_ediv (pow_pos' j) h1⟩
  | sel c a b ihc iha ihb =>
    intro k iv hk h
    simp only [T.iv, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i hr
    cases h
    obtain ⟨rc, lc, uc⟩ := ihc k x hk hx
    obtain ⟨ra, la, ua⟩ := iha k y hk hy
    obtain ⟨rb, lb, ub⟩ := ihb k z hk hz
    refine ⟨rc.sel ra rb (by omega_using [hr, lc]) (by omega_using [hr, uc]), ?_⟩
    simp only [T.int]
    split <;> omega_arith

end

/-! ## Integers as field elements

The numbers that signed limbs stand for may be negative or above the modulus:
`ofI` is an integer modulo `m`, a ring homomorphism. -/

section

open VG.Proof.Weierstrass

variable {m : Nat} [NeZero m]

/-- The residue of an integer modulo `m`, as a natural number. -/
def res (m : Nat) (v : Int) : Nat := (v % (m : Int)).toNat

theorem res_cast (v : Int) : (res m v : Int) = v % (m : Int) := by
  obtain hm : (0 : Int) < m := Int.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  have := Int.emod_nonneg v (Int.ne_of_gt hm)
  unfold res; omega_using [this]

theorem res_add (a b : Int) : res m (a + b) = (res m a + res m b) % m := by
  apply Int.ofNat.inj
  show ((res m (a + b) : Nat) : Int) = ((res m a + res m b) % m : Nat)
  rw [res_cast]; push_cast; rw [res_cast, res_cast, ← Int.add_emod]

theorem res_mul (a b : Int) : res m (a * b) = (res m a * res m b) % m := by
  apply Int.ofNat.inj
  show ((res m (a * b) : Nat) : Int) = ((res m a * res m b) % m : Nat)
  rw [res_cast]; push_cast; rw [res_cast, res_cast, ← Int.mul_emod]

theorem res_natCast (n : Nat) : res m (n : Int) = n % m := by
  apply Int.ofNat.inj
  show ((res m (n : Int) : Nat) : Int) = ((n % m : Nat) : Int)
  rw [res_cast]; push_cast; rfl

/-- An integer modulo `m`. -/
def ofI (m : Nat) [NeZero m] (v : Int) : Fin m := Fin.ofNat m (res m v)

theorem ofI_add (a b : Int) : ofI m (a + b) = ofI m a + ofI m b := by
  unfold ofI; rw [res_add, ofNat_mod, ofNat_add']

theorem ofI_mul (a b : Int) : ofI m (a * b) = ofI m a * ofI m b := by
  unfold ofI; rw [res_mul, ofNat_mod, ofNat_mul']

theorem ofI_natCast (n : Nat) : ofI m (n : Int) = Fin.ofNat m n := by
  unfold ofI; rw [res_natCast, ofNat_mod]

theorem ofI_self : ofI m (m : Int) = 0 := by
  rw [ofI_natCast]; apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_self]; rfl

theorem ofI_sub (a b : Int) : ofI m (a - b) = ofI m a - ofI m b := by
  have := ofI_add (m := m) (a - b) b
  rw [show a - b + b = a by omega_using []] at this
  grind

/-- A multiple of `m` more is the same. -/
theorem ofI_add_mul (a q : Int) : ofI m (a + q * (m : Int)) = ofI m a := by
  rw [ofI_add, ofI_mul, ofI_self]; grind

end

end VG.Proof.P256.X86_64.Ifma
