import Cosim.Rind
import ArmPilot.Scope
import Lean.Elab.Term
import Std.Data.TreeSet

/-!
# AArch64 forms and the subset covered by ArmPilot

Keep constructor identities, including different interpretations of the same
machine word (a regular load and a static-table load, for instance). A row
covers all operands of the constructor. Only rows satisfying the premise
of `ArmPilot.pilot` carry the suffix `sail`.
-/

namespace Cosim.Inventory

open VG.AArch64 Cosim.AArch64

-- Use the constructors of the compiled models, in ctorIdx order. Parsing
-- Repr or assembly would lose distinctions between the models.
open Lean in
elab "constructors% " type:ident : term => do
  let info ← getConstInfoInduct (← realizeGlobalConstNoOverload type)
  return toExpr (info.ctors.map (·.toString)).toArray

private def vgForm (i : Instr) : String :=
  let name := match i with
    | .vop op => (constructors% VOp)[op.ctorIdx]!
    | _ => (constructors% Instr)[i.ctorIdx]!
  if ArmPilot.covered i then name ++ " sail" else name

private def rindForm : Rind.AArch64.Instr → String
  | .vg i => vgForm i
  | i => (constructors% Rind.AArch64.Instr)[i.ctorIdx]!

private def branchForm : Rind.AArch64.Cond → String
  | .vg c => (constructors% Cond)[c.ctorIdx]!
  | .flags cc => (constructors% CondCode)[cc.ctorIdx]!

-- VG's compiled instructions are one word each. Comparing Nat values
-- before serialization also catches an encoder setting bit 32 or above.
private def importedForms (line : String) : Except String (List String) := do
  let [kind, text, hex] := line.splitOn "\t" | throw s!"bad group: {line}"
  let some code := parseHex hex | throw s!"bad bytes: {line}"
  let [a, b, c, d] := code.data.toList | throw s!"expected one A64 word: {line}"
  let w := a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24)
  match kind with
  | "insn" =>
    let is := (candidates [text]).filter tblEncodes
    if is.isEmpty then throw s!"no model instruction: {line}"
    for i in is do
      let encoded := match i with
        | .align _ => some [Rind.AArch64.nopWord]
        | _ => i.encode
      if encoded != some [w] then throw s!"encoder mismatch for {repr i}: {line}"
    return is.map vgForm
  | "branch" =>
    let [cc] := cond text | throw s!"unknown branch: {line}"
    -- The bytes check independently compares targets against llvm-mc.
    -- Re-encode at the original signed displacement, before redirection.
    let off := (BitVec.ofNat 19 (w >>> 5)).toInt
    if Rind.AArch64.branchWord (.vg cc) off != some w then
      throw s!"branch encoder mismatch: {line}"
    return [branchForm (.vg cc)]
  | "ret" =>
    if w != retWord then throw s!"return encoder mismatch: {line}"
    return ["layout.ret"]
  | "jump" | "call" | "sym" => return [s!"layout.{kind}"]
  | _ => throw s!"unknown group: {line}"

-- The same LDR bytes have two model interpretations. Swapping Rt and Rn
-- or flipping the opcode to STR must fail even if the printed text stays.
#guard (importedForms "insn\tldr x0, [x1, #8]\t200440f9").toOption ==
  some ["VG.AArch64.Instr.ldr sail", "VG.AArch64.Instr.ldrTbl"]
#guard !(importedForms "insn\tldr x0, [x1, #8]\t010440f9").isOk
#guard !(importedForms "insn\tldr x0, [x1, #8]\t200400f9").isOk
-- CBNZ x3 back one instruction, then the same word with the CBZ opcode.
#guard (importedForms "branch\tcbnz x3, 1b\te3ffffb5").isOk
#guard !(importedForms "branch\tcbnz x3, 1b\te3ffffb4").isOk

/-- Print the exact set of constructor families and their coverage, by source. -/
def printForms (path : System.FilePath) : IO Unit := do
  let mut rows : Std.TreeSet String := {}
  for line in ← IO.FS.lines path do
    match importedForms line with
    | .error msg => throw (IO.userError msg)
    | .ok forms => for form in forms do rows := rows.insert s!"vg {form}"
  -- Layout introduces B and BL (imm26) and function returns without an Instr.
  -- Check all words, including the actual branch displacements, before
  -- the cosimulator or the inline block printer can truncate them.
  for (name, prog) in Rind.programs do
    let some (words, _) := Rind.AArch64.layout prog 0
      | throw (IO.userError s!"{name}: cannot lay out AArch64 program")
    for w in words do
      if w ≥ 2^32 then throw (IO.userError s!"{name}: word exceeds 32 bits: {w}")
      if w >>> 26 == 0b000101 then rows := rows.insert "rind layout.jump"
      if w >>> 26 == 0b100101 then rows := rows.insert "rind layout.call"
  if !Rind.AArch64.proven.isEmpty then rows := rows.insert "rind layout.ret"
  let (is, cs) := Rind.inputs
  for i in is do rows := rows.insert s!"rind {rindForm i}"
  for c in cs do rows := rows.insert s!"rind {branchForm c}"
  for row in rows do IO.println row

end Cosim.Inventory
