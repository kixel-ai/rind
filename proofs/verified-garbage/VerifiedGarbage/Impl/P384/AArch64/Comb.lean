module

public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Weave

/-!
# P-384 on AArch64, not in Montgomery's form: multiples of the generator

`[k]G` for a secret `k`, from the comb's table (`VG_P384_COMB`), by 55 signed digits of seven bits from the lowest. They are those of `k`, or
for an even one of the order less `k`: the sums of an odd number's digits are never zero, and no addition is of a point and itself.

The accumulator is `(X, Y, ZZ, ZZZ)`, the coordinates `X / ZZ` and `Y / ZZZ` with `ZZ^3 = ZZZ^2`, in slots 0 to 3. The next one is made in slots 4
to 7, and taken if the digit is not zero.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64.Comb

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (adds subs shl tl th)
open VG.Impl.Fe58.AArch64 (cnt next)

/-- Words of the area: the digit, whether the next one is zero, and whether the scalar is even. -/
def DG : Nat := 768
def ZR : Nat := 776
def OD : Nat := 784

/-- Twice the scalar in slot 10, or for an even one twice the order, in slot 11, less it, into slot 14 and the word after it, and whether it is even. -/
def odd : List Instr :=
  lod tl 10 ++ lod d6 11 ++ subs true th d6 tl ++ ([.movz .x .x3 1 0, .logic .and .x .x2 .x17 .x3, .sub .x .x3 .x3 .x2, .str .x .x3 .x0 OD] : List Instr) ++ pick .x3 tl th ++
  shl 1 ds tl ++ sto d6 14 ++ [.str .x .x24 .x0 720]

/-- The next digit, as a byte, into `x3` and memory. -/
def digit : List Instr :=
  lod tl 14 ++ ([.ldr .x .x6 .x0 720, .movz .x .x2 255 0, .logic .and .x .x3 .x17 .x2, .str .x .x3 .x0 DG] : List Instr) ++
  List.zipWith (fun d e => .extr .x d e d 7) tl (tl.drop 1 ++ [.x6]) ++ ([.lsr .x .x6 .x6 7, .str .x .x6 .x0 720] : List Instr) ++ sto tl 14

/-- The entry's number, the magnitude of the digit in `x3` less one, in `x1`. -/
def index : List Instr :=
  [.lsr .x .x2 .x3 7, .movz .x .x1 0 0, .sub .x .x2 .x1 .x2, .logic .eor .x .x1 .x3 .x2, .movz .x .x2 255 0, .logic .and .x .x1 .x1 .x2, .addImm .x .x1 .x1 1,
    .lsr .x .x1 .x1 1, .subImm .x .x1 .x1 1]

/-- `x16` at the table of the digit that the count in lane 0 of `v30` gives: digit `56 - c`, or for the last count any. -/
def table : List Instr :=
  [.umov .x .x16 .v30 0, .subImm .x .x2 .x16 2, .lsr .x .x2 .x2 63, .add .x .x16 .x16 .x2, .movz .x .x2 56 0, .sub .x .x16 .x2 .x16, .movz .x .x2 6144 0, .mul .x .x16 .x16 .x2,
    .adrSym .x2 "VG_P384_COMB", .add .x .x16 .x16 .x2]

/-- `n` entries of the selection, from where `p` is. -/
def sel (p : Reg) (n : Nat) : List Instr :=
  (List.range n).flatMap fun e => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 6).flatMap fun i => [.ldrq .v17 p (96 * e + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]

/-- The selection's start, with the first four entries: the next one is at `x16`, and where that is also in lane 1 of `v29`. -/
def start : List Instr :=
  [.movz .x .x2 1 0, .vop (.dup .d2 .v24 .x1), .vop (.dup .d2 .v20 .x2), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))) ++
  sel .x16 4 ++ [.addImm .x .x16 .x16 384, .vop (.ins .d2 .v29 1 .x16)]

/-- `x30` kept, and at the next entry. -/
def enter : List Instr := [.vop (.ins .d2 .v29 0 .x30), .umov .x .x30 .v29 1]
def leave : List Instr := [.addImm .x .x30 .x30 960, .vop (.ins .d2 .v29 1 .x30), .umov .x .x30 .v29 0]

/-- A step that is also a part of the selection, ten entries. -/
def stepS (s : Step) : Prog isa :=
  .seq (.block s.ptrs) (.call (s.k.name ++ "_select") (.block (enter ++ Impl.Weave.weave s.k.code (sel .x30 10) ++ leave)))

def stepsS : List (Bool × Step) → Prog isa
  | [] => .block []
  | [(b, s)] => if b then stepS s else step s
  | (b, s) :: ss => .seq (if b then stepS s else step s) (stepsS ss)

/-- The point in slots 10 and 11 added to the accumulator, into slots 4 to 7. -/
def maddS : List (Bool × Step) := [
  (true, ⟨.mul, 12, 10, 2⟩),     -- u = x ZZ
  (true, ⟨.mul, 13, 11, 3⟩),     -- s = y ZZZ
  (false, ⟨.sub, 12, 12, 0⟩),    -- h = u - X
  (false, ⟨.sub, 13, 1, 13⟩),    -- r = Y - s
  (false, ⟨.sqr, 6, 12, 0⟩),     -- k = h²
  (true, ⟨.muln, 12, 12, 6⟩),    -- c = -h k
  (true, ⟨.muln, 5, 0, 6⟩),      -- v = -X k
  (true, ⟨.mul, 6, 2, 6⟩),       -- ZZ = ZZ k
  (true, ⟨.muln, 7, 3, 12⟩),     -- ZZZ = -ZZZ c
  (false, ⟨.sqr2, 4, 13, 5⟩),    -- X = r² + 2 v
  (false, ⟨.add, 4, 4, 12⟩),     -- X = X + c
  (false, ⟨.add, 5, 4, 5⟩),      -- t = X + v
  (false, ⟨.wmul, 8, 1, 12⟩),    -- w = Y c
  (false, ⟨.mulw, 5, 13, 5⟩)]    -- Y = r t + w

/-- The entry selected in slots 10 and 11, negated for a negative digit. -/
def finish : List Instr :=
  [.addImm .x .x16 .x0 480] ++ (List.range 6).map (fun i => .strq (Q i) .x16 (16 * i)) ++ [.ldr .x .x3 .x0 DG, .lsr .x .x3 .x3 7] ++ negY

/-- The digit's point into slots 10 and 11. -/
def point : Prog isa :=
  .call "vg_p384_comb_point" <|
  .seq (.block (digit ++ index ++ table ++ start ++ ([.movz .x .x2 6 0] : List Instr))) <|
  .seq (.loop (.block (sel .x16 10 ++ ([.addImm .x .x16 .x16 960, .subImm .x .x2 .x2 1] : List Instr))) (.nonzero .x .x2)) <|
  .block finish

/-- Whether the next digit is zero, as a mask. -/
def zero : List Instr := [.lsr .x .x2 .x1 63, .movz .x .x1 0 0, .sub .x .x2 .x1 .x2, .str .x .x2 .x0 ZR]

/-- The sum taken, if the digit is not zero. -/
def take : List Instr :=
  [.ldr .x .x2 .x0 ZR, .vop (.dup .d2 .v18 .x2), .addImm .x .x1 .x0 192] ++
  (List.range 12).flatMap fun i => [.ldrq .v21 .x0 (16 * i), .ldrq .v17 .x1 (16 * i), .vop (.bsel .bif .v21 .v17 .v18), .strq .v21 .x0 (16 * i)]

/-- The digit's point added, and the next one's made. -/
def body : Prog isa :=
  .seq (.block (digit ++ index ++ table ++ start)) <| .seq (stepsS maddS) <|
  .block (take ++ ([.ldr .x .x3 .x0 DG] : List Instr) ++ index ++ zero ++ finish ++ next)

def one : List Instr := [.movz .x .x1 1 0, .movz .x .x2 0 0, at_ PO 2, .stp .x1 .x2 PO 0, .stp .x2 .x2 PO 16, .stp .x2 .x2 PO 32, .stp .x1 .x2 PO 48, .stp .x2 .x2 PO 64, .stp .x2 .x2 PO 80]

/-- `k G` for the scalar `k` in slot 10 and the order in slot 11: projective coordinates in slots 0 to 2. -/
def mult : Prog isa :=
  .seq (.block (odd ++ cnt 56)) <| .seq point <|
  .seq (.block (lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ one ++ next)) <| .seq point <|
  .seq (.block (([.ldr .x .x3 .x0 DG] : List Instr) ++ index ++ zero ++ next)) <|
  .seq (.loop body (.nonzero .x .x16)) <|
  .seq (.block (lod tl 1 ++ sto tl 11 ++ ([.ldr .x .x3 .x0 OD] : List Instr) ++ negY)) <|
  steps [⟨.mul, 0, 0, 3⟩, ⟨.mul, 1, 11, 2⟩, ⟨.mul, 2, 2, 3⟩]

end VG.Impl.P384.AArch64.Comb
