module
public import Lean
@[expose] public section

/-!
What each generated call runs: the byte-checked program that `RindIsa.Proven`
registers for a Rust path, and the statics beside it. A path with no program, or
with two, is an error.
-/

open Lean Meta Elab

namespace rind.x86_64.registry

private meta def app (e : Expr) (head : Name) (arity : Nat) : MetaM (Array Expr) := do
  unless e.isAppOfArity head arity do
    throwError "expected {head}, got {e}"
  return e.getAppArgs

private meta partial def elems (l : Expr) : MetaM (List Expr) := do
  let l ← withTransparency .default <| whnf l
  if l.isAppOfArity ``List.nil 1 then
    return []
  let args ← app l ``List.cons 3
  return args[1]! :: (← elems args[2]!)

private meta def same (lhs rhs : Expr) : MetaM Bool :=
  withTransparency .all <| withNewMCtxDepth <| isDefEq lhs rhs

/-- The program registered for a path, and its statics unless it is an inline
block. Only read lists defined by an imported RindIsa.Proven.X86_64.<family>.
The release inventory concatenates these same lists (admin/lean_registry.py
checks the two directions). This module imports no program. -/
private meta def registered (path : String) : MetaM (Expr × Option Expr) := do
  let env ← getEnv
  let mut matching : List (Expr × Option Expr) := []
  for mod in env.header.moduleNames do
    let .str `RindIsa.Proven.X86_64 family := mod | continue
    if family == "ChaCha20" then
      if ← same (mkConst `Rind.X86_64.ChaCha20Ssse3.path) (mkStrLit path) then
        let start ← mkAppM ``some #[mkConst `Rind.X86_64.ChaCha20Ssse3.Label.start]
        matching := (start, some (mkConst `Rind.X86_64.ChaCha20Ssse3.tables)) :: matching
    for (kind, ctor, arity, first) in [(`functions, `Rind.X86_64.Proven.mk, 5, 0), (`blocks, ``Prod.mk, 4, 2)] do
      let registry := Name.str (`Rind.X86_64 ++ kind) family
      let some idx := env.getModuleIdxFor? registry | continue
      unless env.header.moduleNames[idx.toNat]! == mod do
        throwError "{registry} must be defined in {mod}"
      for entry in ← elems (mkConst registry) do
        let fields ← app (← withTransparency .default <| whnf entry) ctor arity
        unless ← same fields[first]! (mkStrLit path) do continue
        matching := (fields[first + 1]!, if kind == `functions then some fields[3]! else none) :: matching
  match matching with
  | [program] => return program
  | [] => throwError "no byte-checked program registered for {path}"
  | _ => throwError "multiple byte-checked programs registered for {path}"

/-- The byte-checked program registered for the routine at a Rust path: a
`VG.Prog`, or the first label of the SSSE3 ChaCha20, whose blocks' jumps are not
structured. -/
elab "registered_program% " path:str : term => return (← registered path.getString).1

/-- The statics registered beside that program, which `admin/prove lean` compares with those the built
function names. Only this entry's reach a calling rule, not the whole registry. -/
elab "registered_statics% " path:str : term => do
  let some statics := (← registered path.getString).2
    | throwError "{path.getString} is not a registered function with statics"
  return statics

end rind.x86_64.registry
