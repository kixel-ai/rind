import Cosim.X86_64
import Cosim.RindX86_64
import Lean.Elab.Term
import Std.Data.TreeMap

/-!
# x86_64 instruction forms of the programs the cosimulation runs

Each row names one form of the model, as `<source> <form>`, and the CPU
features it needs: `vg` for VG's own model, from the groups
`admin/vg-bytes` writes, and `rind` for rind's extension of it, from the
programs `Cosim/RindX86_64.lean` cosimulates. A form is a constructor of
the compiled model, with the nested operation, vector length and madd52
half that pick the instruction and its features, so a row covers every
operand of that form. A VEX `vpmadd52luq` or `vpmadd52huq`, which `{vex}`
marks, is its own form, ending in `.vex`, since it needs AVX-IFMA rather
than AVX-512.
-/

namespace Cosim.InventoryX86

open VG.X86_64 Cosim.X86_64

open Lean in
elab "constructors% " type:ident : term => do
  let info ← getConstInfoInduct (← realizeGlobalConstNoOverload type)
  return toExpr (info.ctors.map (·.toString)).toArray

private def short (n : String) : String := (n.splitOn ".").getLast!

private def lenName : VLen → String
  | .l128 => "l128"
  | .l256 => "l256"

private def halfName (hi : Bool) : String := if hi then "huq" else "luq"

private def vlen : VOp → Option VLen
  | .vbin _ l .. | .vpclmulqdq l .. | .vmovdqa l .. | .vshift _ l .. | .vpshufd l ..
  | .vpalignr l .. | .vpblendd l .. | .vpblendw l .. | .vvar _ l .. | .vpbroadcastd l ..
  | .vpbroadcastq l .. | .vpmadd52luq l .. | .vpmadd52huq l ..
  | .vprold l .. | .vpternlogd l .. | .vprorq l .. => some l
  | _ => none

private def vopName (op : VOp) : String :=
  let base := match op with
    | .vbin b .. => short ((constructors% VBinOp)[b.ctorIdx]!)
    | .vshift op .. => "v" ++ op.name
    | .vvar op .. => op.name
    | o => short ((constructors% VOp)[o.ctorIdx]!)
  base ++ ((vlen op).map (("." ++ ·) ∘ lenName) |>.getD "")

private def xopName : XOp → String
  | .bin b .. => short ((constructors% XBinOp)[b.ctorIdx]!)
  | .shift s .. => short ((constructors% XShiftOp)[s.ctorIdx]!)
  | o => short ((constructors% XOp)[o.ctorIdx]!)

private def zopName : ZOp → String
  | .zbin op .. => short ((constructors% ZBinOp)[op.ctorIdx]!)
  | .zbinH op .. => short ((constructors% ZKeyOp)[op.ctorIdx]!) ++ "H"
  | .vshift op .. => short ((constructors% ZShiftOp)[op.ctorIdx]!)
  | .vpmadd52 hi .. => "vpmadd52" ++ halfName hi
  | op => short ((constructors% ZOp)[op.ctorIdx]!)

private def eopName : EOp → String
  | .bin b .. => short ((constructors% EBinOp)[b.ctorIdx]!)
  | .shift s .. => short ((constructors% ZShiftOp)[s.ctorIdx]!)
  | .vpmadd52 hi .. => "vpmadd52" ++ halfName hi
  | op => short ((constructors% EOp)[op.ctorIdx]!)

private def e5opName : E5Op → String
  | .bin b .. => short ((constructors% EBinOp)[b.ctorIdx]!)
  | .shift s .. => short ((constructors% ZShiftOp)[s.ctorIdx]!)
  | .vpmadd52 hi .. => "vpmadd52" ++ halfName hi
  | op => short ((constructors% E5Op)[op.ctorIdx]!)

/-- The form of one instruction of VG's x86_64 model. -/
def vgForm : Instr → String
  | .alu op .. => "alu." ++ short ((constructors% AluOp)[op.ctorIdx]!)
  | .alu32 op .. => "alu32." ++ short ((constructors% AluOp)[op.ctorIdx]!)
  | .aluTbl op .. => "aluTbl." ++ short ((constructors% AluOp)[op.ctorIdx]!)
  | .xop op => "xop." ++ xopName op
  | .vop op => "vop." ++ vopName op
  | .zop op => "zop." ++ zopName op
  | .eop op => "eop." ++ eopName op
  | .e5op op => "e5op." ++ e5opName op
  | .shift op .. => "shift." ++ short ((constructors% ShiftOp)[op.ctorIdx]!)
  | .shift32 op .. => "shift32." ++ short ((constructors% ShiftOp)[op.ctorIdx]!)
  | .shiftCl op .. => "shiftCl." ++ short ((constructors% VarShiftOp)[op.ctorIdx]!)
  | .shiftx op .. => "shiftx." ++ short ((constructors% ShiftxOp)[op.ctorIdx]!)
  | .vmovdquLoad l .. => "vmovdquLoad." ++ lenName l
  | .vmovdquStore l .. => "vmovdquStore." ++ lenName l
  | .vpmovmskb l .. => "vpmovmskb." ++ lenName l
  | .zbcst op .. => "zbcst." ++ op.name
  | .zbcstd op .. => "zbcstd." ++ op.name
  | .cmov c .. => "cmov." ++ c.name
  | .evCmpUq gt .. => if gt then "evCmpUq.gt" else "evCmpUq.eq"
  | .vbinLoad op l .. => "vbinLoad." ++ short ((constructors% VBinOp)[op.ctorIdx]!) ++ "." ++ lenName l
  | .vpmadd52Load hi .. => "vpmadd52Load." ++ halfName hi
  | .evMadd52Load hi .. => "evMadd52Load." ++ halfName hi
  | i => short ((constructors% Instr)[i.ctorIdx]!)

private def zvName : Rind.X86_64.ZVOp → String
  | .bin b .. => short ((constructors% ZBinOp)[b.ctorIdx]!)
  | o => short ((constructors% Rind.X86_64.ZVOp)[o.ctorIdx]!)

private def rindCondName : Rind.X86_64.Cond → String
  | .vg c => "vg." ++ short ((constructors% VG.X86_64.Cond)[c.ctorIdx]!)
  | c => short ((constructors% Rind.X86_64.Cond)[c.ctorIdx]!)

private def ripName : Rind.X86_64.RipOp → String
  | .vbin b l .. => short ((constructors% VBinOp)[b.ctorIdx]!) ++ "." ++ lenName l
  | .vmovdqu l .. => "vmovdqu." ++ lenName l
  | .vpternlogd .. => "vpternlogd.l128"
  | .zbin b .. => short ((constructors% ZBinOp)[b.ctorIdx]!)
  | o => short ((constructors% Rind.X86_64.RipOp)[o.ctorIdx]!)

/-- The form of one instruction of rind's extension of VG's x86_64 model. -/
def rindForm : Rind.X86_64.Instr → String
  | .vg i => vgForm i
  | .ps i => "ps." ++ vgForm i
  | .pad _ i => "pad." ++ vgForm i
  | .rip op .. => "rip." ++ ripName op
  | .zv op .. => "zv." ++ zvName op
  | .zbinLoad op .. => "zbinLoad." ++ short ((constructors% ZBinOp)[op.ctorIdx]!)
  | .xload op .. => "xload." ++ short ((constructors% XBinOp)[op.ctorIdx]!)
  | .vbinSym op l .. => "vbinSym." ++ short ((constructors% VBinOp)[op.ctorIdx]!) ++ "." ++ lenName l
  | .vmovdqaLoad l .. => "vmovdqaLoad." ++ lenName l
  | .vmovdqaStore l .. => "vmovdqaStore." ++ lenName l
  | .aluRsp op .. => "aluRsp." ++ op.name
  | .shift0 op .. => "shift0." ++ op.name
  | .cmov c .. => "cmov." ++ rindCondName c
  | .vmovsdup high .. => if high then "vmovshdup" else "vmovsldup"
  | .vstoreQ high .. => if high then "vstoreQ.high" else "vstoreQ.low"
  | .vload op .. => "vload." ++ short ((constructors% Rind.X86_64.VLoad)[op.ctorIdx]!)
  | .mulD op .. => "mulD." ++ short ((constructors% Rind.X86_64.MulD)[op.ctorIdx]!)
  | i => short ((constructors% Rind.X86_64.Instr)[i.ctorIdx]!)

/-- A row: the form, and the features it needs, sorted. -/
abbrev Rows := Std.TreeMap String (List String)

private def add (rows : Rows) (form : String) (req : List String) : Rows :=
  let req := req.mergeSort (· ≤ ·)
  match rows.get? form with
  | some old => rows.insert form (old ++ req |>.eraseDups.mergeSort (· ≤ ·))
  | none => rows.insert form req

/-- The forms of one group of VG's code, as `Cosim.X86_64.blocks` reads it. -/
def groupForms (line : String) : Except String (List (String × List String)) := do
  let [kind, text, hex] := line.splitOn "\t" | throw s!"bad group: {line}"
  let some code := parseHex hex | throw s!"bad bytes: {line}"
  let lines := text.splitOn "; "
  match kind with
  | "branch" =>
    let [l] := lines | throw s!"bad branch: {line}"
    match conds.filter (fun c => l.startsWith ("j" ++ c.name ++ " ")) with
    | [c] => return [("branch.jcc." ++ c.name, [])]
    | _ => throw s!"{text}: not a branch the model has"
  | "call" => return [("call", [])]
  | "insn" =>
    let (vex, cs) := groupCandidates lines
    if cs.isEmpty then throw s!"{text}: no instruction of the model prints as this"
    let mut out := []
    for i in cs do
      if i matches .callr _ | .callm _ then
        out := out ++ [(vgForm i, [])]
        continue
      if let some (m, _) := tblOf i then
        if (tblOffsets m).isEmpty then continue
      let req := groupFeatures vex code i
      out := out ++ [(vgForm i ++ (if vex then ".vex" else ""), req)]
    if out.isEmpty then throw s!"{text}: the model faults in every state tried"
    return out
  | _ => throw s!"unknown kind {kind}"

def rindForms : List (String × List String) := Id.run do
  let (is, cs) := Cosim.RindX86_64.programs.foldl
    (fun (is, cs) p => let (i, c) := Cosim.RindX86_64.parts p; (is ++ i, cs ++ c)) ([], [])
  let mut out := []
  for i in is.eraseDups do
    if let .align _ := i then continue
    if let .jmpAlign _ := i then continue
    out := out ++ [(rindForm i, i.requires)]
  for c in cs.eraseDups do
    out := out ++ [("branch." ++ rindCondName c, [])]
  return out ++ [("jmp.rel8", [])]

/-- Print `<source> <form>\t<features>` for every form, sorted. -/
def printForms (path : System.FilePath) : IO Unit := do
  let mut vg : Rows := {}
  let mut rind : Rows := {}
  for line in ← IO.FS.lines path do
    if line.isEmpty then continue
    match groupForms line with
    | .error msg => throw (IO.userError msg)
    | .ok forms => for (form, req) in forms do vg := add vg form req
  for (form, req) in rindForms do rind := add rind form req
  for (form, req) in vg.toList do IO.println s!"vg {form}\t{",".intercalate req}"
  for (form, req) in rind.toList do IO.println s!"rind {form}\t{",".intercalate req}"

end Cosim.InventoryX86
