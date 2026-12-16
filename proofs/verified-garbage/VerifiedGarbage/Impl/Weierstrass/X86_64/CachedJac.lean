module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Jacobian
public import VerifiedGarbage.Impl.Weierstrass.X86_64.ForwardField

/-! Jacobian addition using the selected point's cached powers of Z. -/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.CachedJac
open VG VG.X86_64 VG.Impl.Weierstrass

def head (n : Nat) (S : RcbSlots) (p q : Pt) (dst : Nat) : List FOp :=
  [.mul S.t0 p.z p.z,.mul S.t2 p.x dst,.mul S.t3 q.x S.t0,
   .mul S.t4 p.y (dst+8*n),.mul S.t5 q.y p.z,.mul S.t5 S.t5 S.t0,
   .sub S.t3 S.t3 S.t2,.sub S.t5 S.t5 S.t4]

/-- `head`, with `o.z = Z1 Z2` first, which the end of the addition (`addEnd`)
multiplies by `H`. -/
def headZ (n : Nat) (S : RcbSlots) (p q o : Pt) (dst : Nat) : List FOp :=
  .mul o.z p.z q.z :: head n S p q dst

/-- Whether the products of the doubling of the end of the additions can be
calls where the others are written out (`Mod.inl`): P-384's. -/
def dblCalls (M : Impl.Mont.Mod) : Bool := M.n == 6 && M.sparse && M.inl

/-- Straight-line code's calls replaced by the code they call. -/
def unCall : Prog isa → Prog isa
  | .call _ b => b
  | .seq a b => .seq (unCall a) (unCall b)
  | c => c

/-- Whether the doubling of the end of the additions is in general arithmetic
(`coldMod`), its products calls: P-256's, for which it runs almost never. -/
def coldDbl (M : Impl.Mont.Mod) : Bool :=
  M.n == 4 && M.red != .general && M.minv == 1 && M.mo == 64 && M.tmp == 128

/-- `o = 2p` by `dbl`, the doubling of the end of the additions: field
operation by field operation for four words without ADX, as in
`PointOps.doubleBody`, whose code it can then share; with its products calls,
inlined, where they can be (`dblCalls`), or in general arithmetic (`coldDbl`); else with register forwarding. -/
def dblEnd (K : WinCfg) (p o : Pt) (dbl : RcbSlots → Pt → Pt → List FOp) : Prog isa :=
  if coldDbl K.M then unCall (fprogB (coldMod "" K.M) (dbl K.S p o))
  else if K.M.n == 4 && !K.M.adx then fprogB K.M (dbl K.S p o)
  else if dblCalls K.M then unCall (ForwardField.programB { K.M with inl := false } (dbl K.S p o))
  else ForwardField.programB K.M (dbl K.S p o)

/-- The end of the Jacobian additions, from `U1`, `S1`, `H`, `r` in `t2`,
`t4`, `t3`, `t5` and `Z` in `o.z` (`jacEndTail`): the double of `p` by `dbl`
for `H = r = 0`, the point at infinity for `H = 0` but not `r`, else the
sum. The code of `vg_<curve>_jac_add_tail`, which both additions call. The
doubling is `dc` (`dblEnd`, or a call of it). -/
def addEnd (K : WinCfg) (p q o : Pt) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (dc : Prog isa := dblEnd K p o dbl) : Prog isa :=
  .seq (.block (Jacobian.zeroTest K.M.n K.S.t3)) <|
  .ite .e
    (.seq (.block (Jacobian.zeroTest K.M.n K.S.t5)) <|
      .ite .e dc (.block (Jacobian.infinity K o)))
    (ForwardField.programB K.M (jacEndTail K.S p q o))

/-- `o = p + q`, `q`'s `Z²` and `Z³` at `dst`, the double of `p` by `dbl` if
they are equal (`dblJMul` for `a = -3`): the header (`headZ`), then `fin`,
the end (`addEnd`, or a call of it). -/
def add (K : WinCfg) (p q o : Pt) (dst : Nat) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (fin : Prog isa := addEnd K p q o dbl) : Prog isa :=
  .seq (.block (Jacobian.zeroTest K.M.n p.z)) <|
  .ite .e (.block (copyPt K.M.n o q)) <|
  .seq (.block (Jacobian.zeroTest K.M.n q.z)) <|
  .ite .e (.block (copyPt K.M.n o p)) <|
  .seq (ForwardField.programB K.M (headZ K.M.n K.S p q o dst)) fin

end VG.Impl.Weierstrass.X86_64.CachedJac
