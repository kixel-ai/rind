module
public import Rind.X86_64.RsazSqrSym
@[expose] public section

/-!
# The reduction loop's two views of its value

The loop keeps a window of 36 columns: the lowest few in scalar registers
and the rest in the lanes of `ymm1` to `ymm8`. Between iterations the
scalar form holds it (columns 1 to 3 in `r10` to `r12`, column 0 already
folded into `r10` by the pending digit, which still owes the lanes its
products); each iteration also leaves the vector form (columns 0 to 3 in
`ymm13`, the last scalar carry in `xmm9`), which the tail adds the
square's high half to. Output values are indexed as the generated
`bodyE` is: the window's lanes first, then `ymm13`, `xmm9`, the next
pending digit and `r10` to `r12`.

`E.shape` forgets a term's values but keeps its bounds, so an iteration's
`fits` and `ub`, computed on terms over zero inputs, hold for any inputs.
-/

open VG VG.X86_64 rind.x86_64.rsaz Finset

namespace rind.x86_64.rsaz_sqr

/-- The window's vector registers, `ymm1` to `ymm8`, by number. -/
def vreg : Nat → XReg
  | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7 | _ => .xmm8

/-- The modulus's products the pending digit still owes the window, from column 4. -/
def owed (nw : Nat → BitVec 64) : Nat := ∑ c ∈ range 32, (nw (8 * (c + 4))).toNat * 2 ^ (29 * (c + 4))

/-- The window's lanes, `ymm1` to `ymm8`, as columns 4 to 35. -/
def window (v : Nat → Nat) : Nat := ∑ c ∈ range 32, v c * 2 ^ (29 * (c + 4))

/-- The scalar form: columns 1 to 3, the window, and what the pending digit `p` owes it. -/
def sform (x10 x11 x12 : Nat) (v : Nat → Nat) (p : Nat) (nw : Nat → BitVec 64) : Nat :=
  x10 * 2 ^ 29 + x11 * 2 ^ 58 + x12 * 2 ^ 87 + window v + p * owed nw

/-- The vector form: columns 0 to 3 in `ymm13` with the carry `c9` into column 0, and the window. -/
def vform (out : Nat → Nat) : Nat :=
  out 32 + out 33 * 2 ^ 29 + out 34 * 2 ^ 58 + out 35 * 2 ^ 87 + out 36 + window out

end rind.x86_64.rsaz_sqr

namespace rind.x86_64.rsaz.E

/-- The term with its leaves' values and digits' moduli zeroed: what `fits` and `ub` read. -/
def shape : E → E
  | leaf _ b => leaf 0 b
  | add a b => add a.shape b.shape
  | mul a b => mul a.shape b.shape
  | mul32 a b => mul32 a.shape b.shape
  | shr a => shr a.shape
  | mask a => mask a.shape
  | q a _ => q a.shape 0

theorem shape_ub : ∀ e : E, e.shape.ub = e.ub
  | leaf _ _ => rfl
  | add a b => by simp only [shape, ub, shape_ub a, shape_ub b]
  | mul a b => by simp only [shape, ub, shape_ub a, shape_ub b]
  | mul32 a b => by simp only [shape, ub, shape_ub a, shape_ub b]
  | shr a => by simp only [shape, ub, shape_ub a]
  | mask a => by simp only [shape, ub, shape_ub a]
  | q _ _ => rfl

theorem shape_fits : ∀ e : E, e.shape.fits = e.fits
  | leaf _ _ => rfl
  | add a b => by simp only [shape, fits, shape_fits a, shape_fits b, shape_ub a, shape_ub b]
  | mul a b => by simp only [shape, fits, shape_fits a, shape_fits b, shape_ub a, shape_ub b]
  | mul32 a b => by simp only [shape, fits, shape_fits a, shape_fits b, shape_ub a, shape_ub b]
  | shr a => by simp only [shape, fits, shape_fits a]
  | mask a => by simp only [shape, fits, shape_fits a]
  | q a _ => by simp only [shape, fits, shape_fits a]

end rind.x86_64.rsaz.E
