import Lean4Lean.Replay
import Lake.Load.Manifest

open Lean Lean4Lean.Replay

def nameOfJson (j : Json) : Except String Name := do
  let mut n := Name.anonymous
  for part in ← j.getArr? do
    match part with
    | .str s => n := n.str s
    | _ => n := n.num (← part.getNat?)
  return n

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [file] := args | throw <| IO.userError "expected a group file"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let mods : Array String ← IO.ofExcept (j.getObjValAs? (Array String) "modules")
  let decls ← IO.ofExcept ((j.getObjVal? "declarations").bind Json.getArr?)
  let roots ← IO.ofExcept (decls.mapM nameOfJson)
  withImportModules (mods.map fun m => {module := m.toName}) {} (trustLevel := 0) fun env => do
    let ctx : Context := { newConstants := env.constants.map₁, checkQuot := false }
    let mut remaining : NameSet := {}
    for (n, ci) in ctx.newConstants do
      if !ci.isUnsafe && !ci.isPartial then remaining := remaining.insert n
    for n in roots do
      unless remaining.contains n do throw <| IO.userError s!"missing {n}"
    let (_, s) ← StateRefT'.run (s := { env := .empty `Roots (stage₁ := false), remaining }) do
      ReaderT.run (r := ctx) do
        for n in roots do replayConstant n
        checkPostponedConstructors
        checkPostponedRecursors
    IO.println s!"checked {s.numAdded} declarations"
