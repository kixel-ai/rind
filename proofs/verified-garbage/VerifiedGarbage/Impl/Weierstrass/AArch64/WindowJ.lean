module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.Window
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ

/-!
# Short Weierstrass curves on AArch64: what windows call

The selection of a digit's entry, and field programs whose sums and differences
are calls (`linProg`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

namespace WinCfg

variable (K : WinCfg)

/-- The selection of digit `x19`'s entry into `E`: `sl` if given, else the
digit's masks and `select`. -/
def selOf (sl : Option (List Instr)) : List Instr :=
  match sl with
  | some c => c
  | none => digit K.bits ++ select K

/-- The entry of digit `x19` into `E` (by `selOf`), its `y` negated for a
negative digit. -/
def entry (sl : Option (List Instr) := none) : List Instr :=
  selOf K sl ++ negY K.M K.neg K.zero K.E.y K.bits

/-- The pointers to a shared sum's result and operands, for fields of `n` words. -/
def linO (n : Nat) : Reg := if n = 9 then .x5 else .x15
def linA (n : Nat) : Reg := if n = 9 then .x3 else .x1
def linB (n : Nat) : Reg := if n = 9 then .x4 else .x3

/-- The field's sum or (`sb`) difference through the pointers. -/
def linFn (M : Mod) (sb : Bool) : Prog isa :=
  .block (match P521.supported M, sb with
    | true, false => Mont.AArch64.P521.addR (linO 9) (linA 9) (linB 9)
    | true, true => Mont.AArch64.P521.subR (linO 9) (linA 9) (linB 9)
    | false, false => Mont.AArch64.addR M (linO M.n) (linA M.n) (linB M.n)
    | false, true => Mont.AArch64.subR M (linO M.n) (linA M.n) (linB M.n))

/-- A call of the sum or difference, which does not keep the link. -/
def linCall (f : String) (M : Mod) (sb : Bool) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (linO M.n) .x0 o, .addImm .x (linA M.n) .x0 a, .addImm .x (linB M.n) .x0 b])
    (.call f (linFn M sb))

/-- Whether `linCall` is for the field and the slots. -/
def linFits (M : Mod) (o a b : Nat) : Bool :=
  (M.n == 6 || P521.supported M) && (o < 4096 && a < 4096 && b < 4096)

/-- The functions of a field's sums and differences. -/
structure LinFns where
  add : String
  sub : String

/-- A field operation, a call for a sum or difference. -/
def opLin (F : LinFns) (M : Mod) : FOp → Prog isa
  | .add o a b => if linFits M o a b then linCall F.add M false o a b else .block (opCode M (.add o a b))
  | .sub o a b => if linFits M o a b then linCall F.sub M true o a b else .block (opCode M (.sub o a b))
  | op => opProg M op

/-- The operations `ops`: for `F`, their sums and differences are calls, the link kept in `v30`
around them all. -/
def linProg (F : Option LinFns) (M : Mod) (ops : List FOp) : Prog isa :=
  match F with
  | some F => .seq (.block [.vop (.ins .d2 .v30 0 .x30)])
      (.seq (progs (ops.map (opLin F M))) (.block [.umov .x .x30 .v30 0]))
  | none => fprogB M ops

end WinCfg

end VG.Impl.Weierstrass.AArch64
