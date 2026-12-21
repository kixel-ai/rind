module
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase


/-! The internal scalar-multiplication interface allows arbitrary invalid
scalars to execute safely; the existing final range check rejects them. -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64
open VG.Proof.Weierstrass Spec.Weierstrass VG.Proof.Ecdsa.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)

structure MulPost (c : Cfg) (base : Addr) (g : Reg → BitVec 64)
    (P : Point c.C) (k : Nat) (s s' : State) : Prop where
  scr : Scr s' base size
  fixed : Fixed c base g s'.mem
  extra : ∀ r ∈ [Reg.x26, .x27, .x28], s'.gpr r = s.gpr r
  x20 : s'.gpr .x20 = s.gpr .x20
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  flag : word s'.mem base (c.sl FLAG) = word s.mem base (c.sl FLAG)
  d : sv c base s' D = sv c base s D
  /-- The affine `x` is `RX / RZ`. -/
  q : ∃ y, 1 ≤ k → k < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) y
    (tmv c.C c.n base s' (c.sl RZ)) (mul k P)
  acc_lt : sv c base s' ACC < c.C.p
  acc : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' ACC) =
    tmv c.C c.n base s' (c.sl RZ) ^ (c.C.p - 2)
  rz_lt : sv c base s' RZ < c.C.p

def MulWithInverseOk (c : Cfg) (mq inverse : Prog isa) : Prop :=
  ∀ {base : Addr} {s : State}, Scr s base size →
    ∀ {g : Reg → BitVec 64}, Fixed c base g s.mem →
    ∀ {P : Point c.C}, onCurve c.C P = true → sv c base s PX < c.C.p → sv c base s PY < c.C.p →
    Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P →
    ∀ {rest : Prog isa} {R : State → Prop},
    (∀ s', MulPost c base g P (sv c base s K) s s' → WP isa rest s' R) →
    WP isa (.seq mq (.seq inverse rest)) s R

/-- The default inversion paired with a scalar multiplication. -/
abbrev MulOk (c : Cfg) (mq : Prog isa) : Prop := MulWithInverseOk c mq c.pPow

/-- `MulWithInverseOk`, for a multiplication that also writes beyond `size`:
the state it starts from may also write the working space at lengths `Z`. -/
def MulWithInverseOkX (c : Cfg) (mq inverse : Prog isa) (Z : List Nat) : Prop :=
  ∀ {base : Addr} {s : State}, Scr s base size → (∀ z ∈ Z, Scr s base z) →
    ∀ {g : Reg → BitVec 64}, Fixed c base g s.mem →
    ∀ {P : Point c.C}, onCurve c.C P = true → sv c base s PX < c.C.p → sv c base s PY < c.C.p →
    Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P →
    ∀ {rest : Prog isa} {R : State → Prop},
    (∀ s', MulPost c base g P (sv c base s K) s s' → WP isa rest s' R) →
    WP isa (.seq mq (.seq inverse rest)) s R

/-- The default inversion paired with a scalar multiplication that may write the working space at lengths `Z`. -/
abbrev MulOkX (c : Cfg) (mq : Prog isa) (Z : List Nat) : Prop := MulWithInverseOkX c mq c.pPow Z

theorem MulWithInverseOk.x {c : Cfg} {mq inverse : Prog isa} (h : MulWithInverseOk c mq inverse) (Z : List Nat) :
    MulWithInverseOkX c mq inverse Z :=
  fun hs _ => h hs

end VG.Proof.Ecdh.AArch64
