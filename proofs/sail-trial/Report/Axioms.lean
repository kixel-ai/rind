import Trial.EndToEnd
import Trial.Model
import Lean
/-! What the trial rests on: every axiom behind its theorems, with `bv_decide`'s per-call
certificates counted as one line (rind re-checks those with `admin/check-bv-lrat`), and every
declaration a reader of the result must believe. -/
open Lean
run_meta do
  let env ← getEnv
  let mut plain : NameSet := {}
  let mut bv := 0
  let mut n := 0
  for (c, i) in env.constants.map₁.toList do
    -- a module keeps `bv_decide`'s axioms, and lemmas that tactics make, to itself
    let c := (privateToUserName? c).getD c
    if (`Trial).isPrefixOf c && i matches .thmInfo _ && !c.isInternal then
      unless isPrivateName i.name do n := n + 1
      for a in ← collectAxioms c do
        unless ((a.toString.splitOn "._native.bv_decide.ax_").length == 2) do plain := plain.insert a
    if (`Trial).isPrefixOf c && ((c.toString.splitOn "._native.bv_decide.ax_").length == 2) && i matches .axiomInfo _ then bv := bv + 1
  IO.println s!"{n} theorems; axioms: {plain.toList}; bv_decide certificates: {bv}"

/-! What the claim means, that Sail's output runs from one state to another: the types and definitions it
is made of, all the way down, but no proofs. None is an instruction of the slice. -/
run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``Trial.OnSail]
  let mut count : Std.TreeMap String Nat := {}
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let info ← getConstInfo c
    todo := info.type.getUsedConstants.toList ++ todo
    match info with
    | .defnInfo d => todo := d.value.getUsedConstants.toList ++ todo
    | .opaqueInfo d => todo := d.value.getUsedConstants.toList ++ todo
    | .inductInfo d => todo := d.ctors ++ todo
    | _ => pure ()
    let some i := env.getModuleIdxFor? c | throwError "{c} is from no module"
    let source := env.header.moduleNames[i.toNat]!
    if (`ArmPilot.Generated).isPrefixOf source then throwError "the result rests on the slice's {c}"
    if [`Init, `Std, `Lean].contains source.getRoot || c.isInternalDetail || info matches .ctorInfo _ | .recInfo _ then continue
    let part := if (`Armv9).isPrefixOf source && source != `Armv9.Hooks then "Sail's output" else source.toString
    count := count.insert part (count.getD part 0 + 1)
  IO.println s!"declarations the result rests on: {", ".intercalate (count.toList.map fun (p, k) => s!"{p} {k}")}"
