import Lean

open Lean

-- Serialize the parts together. Swapping files would also break compacted
-- regions' references into earlier parts, before replay can inspect them.
unsafe def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected fixture directory"
  let output (m : Name) (exported server full : ModuleData) := do
    let file := System.FilePath.mk dir / s!"{m}.olean"
    saveModuleDataParts m #[(file, exported), (OLeanLevel.server.adjustFileName file, server),
      (OLeanLevel.private.adjustFileName file, full)]
  let part (value : Nat) : ModuleData := { (default : ModuleData) with
    isModule := true, imports := #[{ module := `Init }], constNames := #[`answer]
    constants := #[.defnInfo {
      name := `answer, levelParams := [], type := mkConst ``Nat
      value := mkRawNatLit value, hints := .abbrev, safety := .safe }] }
  let good := part 42
  output `SplitPublic (part 43) good good
  output `SplitServer good (part 43) good
  output `SplitBoth (part 43) (part 43) good
  output `SplitClean good good good
  let forged := { good with entries := #[(`rind.witness.checked, unsafeCast #[`rind.test.contract])] }
  output `ForgedWitness forged forged forged
