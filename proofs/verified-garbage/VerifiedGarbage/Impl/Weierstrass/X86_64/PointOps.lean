module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.CachedJac
public import VerifiedGarbage.Impl.Weierstrass.X86_64.JacMixedForward
public import VerifiedGarbage.Impl.Weierstrass.Layout.PointOps

/-!
# Short Weierstrass curves on x86-64: point operations as functions

`vg_<curve>_jac_double`, `vg_<curve>_jac_add_cached` and
`vg_<curve>_jac_add_affine` (`Proof/Weierstrass/PointOpsContract.lean`), and their
`_adx` forms for products with BMI2 and ADX: `ws` in `rdi`, where the
curve's code keeps it. Each keeps the callee-saved registers the field
arithmetic writes (`rbp`, `r12`–`r15`) in `xmm8`–`xmm12`, which are
caller-saved and which P-384's product functions do not use, runs the code the joint verifier inlined, into `D` and copied
back to `R` (`R = P`, `E = Q`, `D = O` of the specification), and restores
them. It never writes `rdi`, and every address is `rdi` plus a constant.

Both additions end with the same code: the test of `H`, the doubling or the
point at infinity for equal or opposite points, and the tail of the formula
from `U1`, `S1`, `H`, `r` and `Z` (`CachedJac.addEnd`), which they call as
`vg_<curve>_jac_add_tail` (`tailCall`), an internal function whose 8 bytes
of return address are the only stack the additions use; the mixed addition
copies `Z1` to `D`'s `Z` for it, and the cached one computes `Z1 Z2` there.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.PointOps

open VG.X86_64 VG.Impl.Weierstrass

/-- The callee-saved registers the field arithmetic writes, and the `xmm`
register each is kept in. -/
def kept : List (Reg × XReg) :=
  [(.rbp, .xmm8), (.r12, .xmm9), (.r13, .xmm10), (.r14, .xmm11), (.r15, .xmm12)]

def saves : List Instr := kept.map fun (r, x) => .xop (.movq x r)

def restores : List Instr := kept.map fun (r, x) => .movqR r x

/-- A function running `body`. -/
def wrap (body : Prog isa) : Prog isa := .seq (.block saves) (.seq body (.block restores))

/-- `R = 2R` by `dbl` (`dblJMul` for `a = -3`), into `D` by `dc`
(`fprogB`, or a call of it) and copied back (`Joint.jacDouble`). -/
def doubleBody (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (dc : Prog isa := fprogB K.M (dbl K.S K.R K.D)) : Prog isa :=
  .seq dc (.block (copyPt K.M.n K.R K.D))

/-- The end of both additions, `D` from `R`, `E` and the header's values
(`CachedJac.addEnd`): the code of `vg_<curve>_jac_add_tail`. -/
abbrev tailBody (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (dc : Prog isa := CachedJac.dblEnd K K.R K.D dbl) : Prog isa :=
  CachedJac.addEnd K K.R K.E K.D dbl dc

/-- `R = R + E` by the cached Jacobian addition, `E`'s `Z²` and `Z³` at `sel`,
into `D` and copied back; equal points doubled by `dbl`; the end of the
addition is `fin` (`tailBody`, or a call of it). -/
def addCachedBody (K : WinCfg) (sel : Nat) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (fin : Prog isa := tailBody K dbl) : Prog isa :=
  .seq (CachedJac.add K K.R K.E K.D sel dbl fin) (.block (copyPt K.M.n K.R K.D))

/-- `R = R + E` by the mixed Jacobian addition, into `D` and copied back;
equal points doubled by `dbl`; the end of the addition is `fin`
(`tailBody`, or a call of it). -/
def addAffineBody (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (fin : Prog isa := tailBody K dbl) : Prog isa :=
  .seq (Jacobian.jacMixedForward K K.R K.E K.D dbl fin) (.block (copyPt K.M.n K.R K.D))

/-- The suffix of the functions with the products `K.M`. -/
def suffix (K : WinCfg) : String := if K.M.adx then "_adx" else ""

/-- `D = 2R`, inline (`CachedJac.dblEnd`) or, for four words without ADX, as
a call of `vg_<curve>_jac_double_core`, which the doubling and the end of the
additions share, or with its products calls (`CachedJac.dblCalls`): the
return address is 8 more bytes of stack. -/
def dblCall (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul) : Prog isa :=
  if K.M.n == 4 && !K.M.adx then
    .call (s!"vg_{C.curve}_jac_double_core") (fprogB K.M (dbl K.S K.R K.D))
  else if CachedJac.dblCalls K.M then ForwardField.programB { K.M with inl := false } (dbl K.S K.R K.D)
  else CachedJac.dblEnd K K.R K.D dbl

/-- The end of both additions: a call of `vg_<curve>_jac_add_tail`
(`tailBody`), so that its code is there once; or, with `flat`, that code
inline, which the proofs run (the code with its calls inlined at every
depth, `Code.inlineAll`, is the code with `flat`, inlined once). -/
def tailCall (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (flat : Bool := false) : Prog isa :=
  if flat then tailBody K dbl else 
    .call (s!"vg_{C.curve}_jac_add_tail" ++ suffix K) (tailBody K dbl (dblCall C K dbl))

/-- The doubling's body, `D = 2R` a call of `vg_<curve>_jac_double_core` for
four words without ADX (`dblCall`). -/
def doubleShared (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul) : Prog isa :=
  if K.M.n == 4 && !K.M.adx then doubleBody K dbl (dblCall C K dbl) else doubleBody K dbl

/-- A call of `vg_<curve>_jac_double`; with `flat`, its code's calls inline
(`tailCall`). -/
def doubleCall (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg) (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul)
    (flat : Bool := false) : Prog isa :=
  .call (s!"vg_{C.curve}_jac_double" ++ suffix K) (wrap (if flat then doubleBody K dbl else doubleShared C K dbl))

/-- A call of `vg_<curve>_jac_add_cached`. -/
def addCachedCall (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg) (sel : Nat)
    (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul) (flat : Bool := false) : Prog isa :=
  .call (s!"vg_{C.curve}_jac_add_cached" ++ suffix K) (wrap (addCachedBody K sel dbl (tailCall C K dbl flat)))

/-- A call of `vg_<curve>_jac_add_affine`. -/
def addAffineCall (C : Impl.Weierstrass.PointOps.Curve) (K : WinCfg)
    (dbl : RcbSlots → Pt → Pt → List FOp := dblJMul) (flat : Bool := false) : Prog isa :=
  .call (s!"vg_{C.curve}_jac_add_affine" ++ suffix K) (wrap (addAffineBody K dbl (tailCall C K dbl flat)))

end VG.Impl.Weierstrass.X86_64.PointOps
