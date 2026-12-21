module
public import RindIsa.AArch64
@[expose] public section

/-!
# rind's P-521 comb row select

The body of `bignum_aff_point_select_p521_neon` in
`low/aarch64/bignum_point_select.rs`, without its RET. X0 holds the 18-word
output's address, X1 the 16-row table's, and X2 the one-based index. V16
holds the index in both lanes and V17 the row counter, from 1, stepping by
V18. Each row's comparison selects it into the nine accumulators with BIT,
and X3 counts the rows down.
-/

namespace Rind.AArch64.PointSelect

open VG VG.AArch64

def vop (o : VOp) : Instr := .vg (.vop o)

/-- The accumulators, in the order of the point's words. -/
def accs : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v19]

/-- The registers each row loads, in the order of its words. -/
def loads : List VReg := [.v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29]

def setup : List Instr :=
  [vop (.dup .d2 .v16 .x2), .vg (.movz .x .x3 1 0), vop (.dup .d2 .v17 .x3),
   vop (.dup .d2 .v18 .x3)] ++ accs.map (fun r => vop (.movi0 r)) ++ [.vg (.movz .x .x3 16 0)]

/-- One row: compare, step the counter, load its 144 bytes, advancing X1,
and select them. -/
def row : List Instr :=
  [vop (.cmeq .d2 .v20 .v17 .v16), vop (.add .d2 .v17 .v17 .v18),
   .vg (.ldrq .v29 .x1 128), .ldpQ .v27 .v28 .x1 96, .ldpQ .v25 .v26 .x1 64,
   .ldpQ .v23 .v24 .x1 32, .ldpQPost .v21 .v22 .x1 144] ++
  (accs.zip loads).map (fun (a, l) => vop (.bsel .bit a l .v20)) ++
  [.vg (.subImm .x .x3 .x3 1)]

/-- The point's nine vectors, in order from X0. -/
def store : List Instr :=
  [.vg (.strq .v0 .x0 0), .vg (.strq .v1 .x0 16), .vg (.strq .v2 .x0 32), .vg (.strq .v3 .x0 48),
   .vg (.strq .v4 .x0 64), .vg (.strq .v5 .x0 80), .vg (.strq .v6 .x0 96), .vg (.strq .v7 .x0 112),
   .vg (.strq .v19 .x0 128)]

def prog : Prog isa :=
  .seq (.block setup) (.seq (.loop (.block row) (.vg (.nonzero .x .x3))) (.block store))

end Rind.AArch64.PointSelect
