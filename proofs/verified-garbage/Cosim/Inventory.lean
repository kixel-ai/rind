import Cosim.Rind
import ArmPilot.Scope
import Lean.Elab.Term
import Std.Data.TreeSet

/-!
# AArch64 forms and the subset covered by ArmPilot

Keep constructor identities, including different interpretations of the same
machine word (a regular load and a static-table load, for instance). A row
covers all operands of the constructor. Check the premises of the matching
straight-line, frame, table or layout theorem before collapsing occurrences.
-/

namespace Cosim.Inventory

open VG.AArch64 Cosim.AArch64

-- Use the constructors of the compiled models, in ctorIdx order. Parsing
-- Repr or assembly would lose distinctions between the models.
open Lean in
elab "constructors% " type:ident : term => do
  let info ← getConstInfoInduct (← realizeGlobalConstNoOverload type)
  return toExpr (info.ctors.map (·.toString)).toArray

private def vgForm (i : Instr) : Except String String := do
  let name := match i with
    | .vop op => (constructors% VOp)[op.ctorIdx]!
    | _ => (constructors% Instr)[i.ctorIdx]!
  -- These have their own simulation relations and premises.
  let special := match i with
    | .align .. | .adrSym .. | .blr .. | .ldrTbl .. | .ldrqTbl .. => true
    | _ => false
  if ArmPilot.covered i || ArmPilot.frame i || special then
    unless ArmPilot.Legal i do throw s!"outside ArmPilot.Legal: {repr i}"
    return name ++ " sail"
  return name

private def rindForm : Rind.AArch64.Instr → Except String String
  | .vg i => do
    if ArmPilot.frame i then throw s!"RindIsa cannot run VG frames: {repr i}"
    match i with
    | .blr .. | .ldrTbl .. | .ldrqTbl .. => throw s!"VG-only refinement: {repr i}"
    | _ => pure ()
    vgForm i
  | i => do
    let name := (constructors% Rind.AArch64.Instr)[i.ctorIdx]!
    -- Two relocated words, covered separately by adrOffset and its layout proof.
    let relocated := match i with
      | .adrOffset .. => true
      | _ => false
    if ArmPilot.rindCovered i || relocated then
      unless ArmPilot.RindLegal i do throw s!"outside ArmPilot.RindLegal: {repr i}"
      return name ++ " sail"
    return name

private def branchForm : Rind.AArch64.Cond → String
  | .vg c => (constructors% Cond)[c.ctorIdx]! ++ " sail"
  | .flags cc => (constructors% CondCode)[cc.ctorIdx]! ++ " sail"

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
    is.mapM vgForm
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
    return ["layout.ret sail"]
  | "jump" =>
    let off := (BitVec.ofNat 26 w).toInt
    if Rind.AArch64.jumpWord off != some w then throw s!"jump encoder mismatch: {line}"
    return ["layout.jump sail"]
  | "call" =>
    if ArmPilot.callWord (BitVec.ofNat 26 w).toInt != some w then
      throw s!"call encoder mismatch: {line}"
    return ["layout.call sail"]
  | "sym" =>
    -- The input gives one word per line, before linking. Check each
    -- relocation placeholder against the register in the printed text.
    -- lld may relax the pair to NOP and ADR (`ArmPilot.AddressWords`).
    let [operands, sym] := text.splitOn "{" | throw s!"bad symbol: {line}"
    unless sym.endsWith "}" && sym.length > 1 && regs.any (fun d =>
        (operands == s!"adrp {d.name .x}, " && w == (0x90000000 ||| d.index)) ||
        (operands == s!"add {d.name .x}, {d.name .x}, " && w == (0x91000000 ||| d.index <<< 5 ||| d.index))) do
      throw s!"symbol encoder mismatch: {line}"
    return ["layout.sym sail", "layout.adr sail"]
  | _ => throw s!"unknown group: {line}"

-- A covered form outside the theorem's domain must fail the inventory.
#guard (vgForm (.addImm .x .x0 .x1 4095)).isOk
#guard !(vgForm (.addImm .x .x0 .x1 4096)).isOk
#guard !(vgForm (.ldr .x .x0 .x1 4)).isOk
#guard !(vgForm (.vop (.xar .v0 .v1 .v2 64))).isOk
#guard !(vgForm (.vop (.xarS .v0 .v1 0))).isOk
#guard !(vgForm (.lsl .w .x0 .x1 32)).isOk
#guard !(vgForm (.lsr .x .x0 .x1 64)).isOk
#guard !(rindForm (.andImm .x0 .x1 0 0)).isOk
#guard !(rindForm (.andImm .x0 .x1 64 0)).isOk
#guard !(rindForm (.andImm .x0 .x1 1 64)).isOk
#guard !(vgForm (.vop (.ins .h8 .v0 8 .x1))).isOk
#guard !(vgForm (.vop (.dupE .d2 .v0 .v1 2))).isOk
#guard !(vgForm (.vop (.dupS .v0 .v1 4))).isOk
#guard !(vgForm (.vop (.insE .s4 .v0 0 .v1 4))).isOk
#guard !(vgForm (.vop (.insE .s4 .v0 4 .v1 0))).isOk
#guard !(vgForm (.vop (.addv .d2 .v0 .v1))).isOk
#guard !(vgForm (.vop (.uaddlv .d2 .v0 .v1))).isOk
#guard !(vgForm (.vop (.shift .sli .b16 .v0 .v1 8))).isOk
#guard !(vgForm (.vop (.shift .sshr .h8 .v0 .v1 0))).isOk
#guard !(vgForm (.vop (.shift .usra .s4 .v0 .v1 1))).isOk
#guard !(vgForm (.vop (.shift .ushr .s4 .v0 .v1 33))).isOk
#guard !(vgForm (.vop (.tblN true 0 .v0 .v1 .v2))).isOk
#guard !(vgForm (.vop (.tblN false 5 .v0 .v1 .v2))).isOk
#guard !(vgForm (.vop (.mulHE .mul .v0 .v1 .v16 0))).isOk
#guard !(vgForm (.vop (.mulHE .sqdmulh .v0 .v1 .v15 8))).isOk
#guard !(vgForm (.ldp .x0 .x0 .x1 0)).isOk
#guard !(vgForm (.stp .x0 .x0 .x1 512)).isOk
#guard !(vgForm (.stpq .v0 .v1 .x2 8)).isOk
#guard !(vgForm (.stpq .v0 .v1 .x2 1024)).isOk
#guard !(vgForm (.movn .w .x0 0 2)).isOk
#guard !(vgForm (.movn .x .x0 0 4)).isOk
#guard !(rindForm (.ldpPost .x0 .x1 .x1 8)).isOk
#guard !(rindForm (.ldpD .v0 .v0 0)).isOk
#guard !(rindForm (.ldpDPost .v0 .v1 8)).isOk
#guard !(rindForm (.stpDPre .v0 .v1 0)).isOk
#guard !(rindForm (.ldpQ .v0 .v1 .x2 (-1040))).isOk
#guard !(rindForm (.ldpQPost .v0 .v1 .x2 1024)).isOk
#guard !(rindForm (.stpD .v0 .v1 7)).isOk
#guard !(rindForm (.ld1 0 .b16 .v0 .x1 false)).isOk
#guard !(rindForm (.st1 5 .b16 .v0 .x1 true)).isOk
#guard !(vgForm (.alloc 24)).isOk
#guard !(rindForm (.cmpImm .x1 4096)).isOk
#guard !(vgForm (.align 7)).isOk
#guard !(vgForm (.ldrqTbl .v1 .x1 65536 "T" [])).isOk
#guard !(vgForm (.ccmp .x .x1 32 0 .eq)).isOk
#guard !(vgForm (.ccmp .x .x1 0 16 .eq)).isOk
#guard !(vgForm (.umov .x .x1 .v1 2)).isOk
#guard !(vgForm (.vop (.ext .v0 .v1 .v2 16))).isOk
#guard (rindForm (.adrOffset .x0 "T" (2^63-1))).isOk
#guard !(rindForm (.adrOffset .x0 "T" (2^63))).isOk
#guard !(rindForm (.ldrWPost .x0 .x0)).isOk
#guard !(rindForm (.ldpW .x0 .x0 .x1 0)).isOk
#guard !(rindForm (.ldpWPost .x0 .x0 .x1)).isOk
#guard !(rindForm (.ldpWPost .x0 .x1 .x0)).isOk
#guard !(rindForm (.ldpWPost .x0 .x1 .x1)).isOk
#guard (rindForm (.ldpW .x0 .x1 .x0 63)).isOk
#guard !(rindForm (.ldpFrame .x0 .x0 .fp 1)).isOk
#guard !(rindForm (.ldpSp .x0 .x0 1)).isOk
#guard !(rindForm (.restorePair .x0 .x0)).isOk
#guard !(rindForm (.eorImm .x0 .x1 0 1)).isOk
#guard !(rindForm (.eorImm .x0 .x1 64 1)).isOk
#guard !(rindForm (.eorImm .x0 .x1 1 64)).isOk
#guard !(rindForm (.ldrbPreDec .x1 .x1)).isOk
#guard !(rindForm (.strbPostInc .x1 .x1)).isOk
#guard !(rindForm (.umovB .x1 .v2 16)).isOk
#guard !(rindForm (.ldrPost .x1 .x1 8)).isOk
#guard (rindForm (.ldrPost .x9 .x2 255)).isOk
#guard !(rindForm (.vg (.blr .x1))).isOk

-- The same LDR bytes have two model interpretations. Swapping Rt and Rn
-- or flipping the opcode to STR must fail even if the printed text stays.
#guard (importedForms "insn\tldr x0, [x1, #8]\t200440f9").toOption ==
  some ["VG.AArch64.Instr.ldr sail", "VG.AArch64.Instr.ldrTbl sail"]
#guard !(importedForms "insn\tldr x0, [x1, #8]\t010440f9").isOk
#guard !(importedForms "insn\tldr x0, [x1, #8]\t200400f9").isOk
-- CBNZ x3 back one instruction, then the same word with the CBZ opcode.
#guard (importedForms "branch\tcbnz x3, 1b\te3ffffb5").isOk
#guard !(importedForms "branch\tcbnz x3, 1b\te3ffffb4").isOk
#guard (importedForms "jump\tb 1b\tffffff17").isOk
#guard !(importedForms "jump\tb 1b\tffffff97").isOk

#guard (importedForms "call\tbl 1b\tffffff97").isOk
#guard !(importedForms "call\tbl 1b\tffffff17").isOk
#guard (ArmPilot.callWord (-2^25)).isSome
#guard (ArmPilot.callWord (2^25)).isNone
#guard (importedForms "ret\tret\tc0035fd6").isOk
#guard !(importedForms "ret\tret\tc0033fd6").isOk
#guard (importedForms "sym\tadrp x1, {T}\t01000090").isOk
#guard !(importedForms "sym\tadrp x1, {T}\t010000b0").isOk
#guard (importedForms "sym\tadd x1, x1, {T}\t21000091").isOk
#guard !(importedForms "sym\tadd x1, x1, {T}\t41000091").isOk

/-- Check that a relocation names a declared static or registered function. -/
private def validReloc (p : Rind.AArch64.Proven) (r : Rind.AArch64.Reloc) : Bool :=
  match r.type with
  | "R_AARCH64_CALL26" => Rind.AArch64.proven.any fun q => q.path == r.sym
  | "R_AARCH64_ADR_PREL_PG_HI21" | "R_AARCH64_ADD_ABS_LO12_NC" =>
    p.statics.any fun (sym, _, _) => sym == r.sym
  | _ => false

/-- Print the exact set of constructor families and their coverage, by source. -/
def printForms (path : System.FilePath) : IO Unit := do
  let mut rows : Std.TreeSet String := {}
  for line in ← IO.FS.lines path do
    match importedForms line with
    | .error msg => throw (IO.userError msg)
    | .ok forms => for form in forms do rows := rows.insert s!"vg {form}"
  -- Inspect the actual function layout, including shared exits and padding.
  -- Inline blocks have no implicit return.
  let mut layouts := #[]
  let some mont := Rind.AArch64.BnMulMont.code
    | throw (IO.userError "cannot lay out bn_mul_mont")
  unless mont.getLast? == some retWord do throw (IO.userError "bn_mul_mont: missing return")
  layouts := layouts.push (Rind.AArch64.BnMulMont.path, mont)
  for p in Rind.AArch64.proven do
    let some (words, relocs) := Rind.AArch64.function p.prog
      | throw (IO.userError s!"{p.path}: cannot emit AArch64 function")
    unless relocs.all (validReloc p) do
      throw (IO.userError s!"{p.path}: relocation target is not a declared static or proven function")
    unless words.getLast? == some retWord do throw (IO.userError s!"{p.path}: missing return")
    rows := rows.insert "rind layout.ret sail"
    layouts := layouts.push (p.path, words)
  for (name, prog) in Rind.AArch64.provenBlocks do
    let some (words, relocs) := Rind.AArch64.layout prog 0
      | throw (IO.userError s!"{name}: cannot lay out AArch64 block")
    unless relocs.isEmpty do
      throw (IO.userError s!"{name}: relocation in relocation-free AArch64 block")
    layouts := layouts.push (name, words)
  for (name, words) in layouts do
    for w in words do
      if w ≥ 2^32 then throw (IO.userError s!"{name}: word exceeds 32 bits: {w}")
      if w >>> 26 == 0b000101 then rows := rows.insert "rind layout.jump sail"
      if w >>> 26 == 0b100101 then
        if ArmPilot.callWord (BitVec.ofNat 26 w).toInt != some w then
          throw (IO.userError s!"{name}: invalid BL encoding: {w}")
        rows := rows.insert "rind layout.call sail"
  for (name, prog) in Rind.programs do
    let (is, cs) := Rind.parts prog
    for i in is do
      match rindForm i with
      | .error msg => throw (IO.userError s!"{name}: {msg}")
      | .ok form => rows := rows.insert s!"rind {form}"
      if (Cosim.Rind.addressLoad i).isSome then rows := rows.insert "rind layout.adr sail"
    for c in cs do rows := rows.insert s!"rind {branchForm c}"
  for row in rows do IO.println row

end Cosim.Inventory
