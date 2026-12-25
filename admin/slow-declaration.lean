import Lean

/-!
Names the declaration Lean's kernel is slow on, while it is still running.
`admin/kernel-replay.lean` names only a slow chunk of up to 16 modules, since
the toolchain's replay takes no hook. Give this those modules, once built,
from `proofs/`:

    lake env lean --run ../admin/slow-declaration.lean <module>...

This is a diagnostic, never a check. It gives no verdict, writes nothing, and
nothing may gate on it: it exits 0 even where the kernel refuses a declaration.
It loads each module's private part and those of all it imports, as the replay
does, so proofs unfold as far here as there. Unlike the replay, it trusts all it
loads, then has the kernel check each declaration again under another name. That
leaves out inductive types, with their constructors and recursors.
-/

open Lean

/-- `ci` under a name of its own, or none for what this does not time. -/
def renamed (ci : ConstantInfo) : Option Declaration :=
  let name := ci.name.str "slow-declaration"
  if ci.isUnsafe || ci.isPartial then none else match ci with
  | .thmInfo i => some (.thmDecl { i with name })
  | .defnInfo i => some (.defnDecl { i with name })
  | .opaqueInfo i => some (.opaqueDecl { i with name })
  | .axiomInfo i => some (.axiomDecl { i with name })
  | _ => none

/-- Names what `current` holds, a declaration, its module and when it started,
after 5 seconds and each time that doubles, as the replay names a chunk. -/
def watch (current : IO.Ref (Name × Name × Nat)) : IO Unit := do
  let mut last := 0
  let mut next := 5000
  while !(← IO.checkCanceled) do
    let (n, m, start) ← current.get
    if start != last then
      last := start
      next := 5000
    let elapsed := (← IO.monoMsNow) - start
    if elapsed ≥ next then
      IO.eprintln s!"slow-declaration: after {elapsed / 1000} s, still checking {n} of {m}"
      next := 2 * next
    IO.sleep 100

def main (args : List String) : IO Unit := do
  let names := args.toArray.map (·.toName)
  if names.isEmpty || names.any (·.isAnonymous) then
    throw <| IO.userError "usage: slow-declaration <module>..."
  IO.eprintln "slow-declaration: a diagnostic, not a verdict: only admin/kernel-replay.lean checks a proof"
  initSearchPath (← findSysroot)
  let env ← importModules (names.map ({ module := · })) {}
  let kernel := env.toKernelEnv
  let current ← IO.mkRef (Name.anonymous, Name.anonymous, ← IO.monoMsNow)
  let watcher ← IO.asTask (prio := .dedicated) (watch current)
  let mut timed := 0
  let mut slowest := (0, Name.anonymous, Name.anonymous)
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains m do continue
    for ci in data.constants do
      let some decl := renamed ci | continue
      let start ← IO.monoMsNow
      current.set (ci.name, m, start)
      -- The replay's own limits: none.
      let result ← IO.lazyPure fun _ => kernel.addDeclCore 0 0 decl none
      let elapsed := (← IO.monoMsNow) - start
      if let .error e := result then
        IO.eprintln s!"slow-declaration: the kernel refuses {ci.name} of {m}: {← (e.toMessageData {}).toString}"
      if elapsed ≥ 5000 then
        IO.eprintln s!"slow-declaration: {ci.name} of {m} took {elapsed / 1000} s"
      if elapsed ≥ slowest.1 then slowest := (elapsed, ci.name, m)
      timed := timed + 1
  IO.cancel watcher
  IO.eprintln s!"slow-declaration: timed {timed} declarations, but no inductive types, and gave no verdict"
  let (elapsed, n, m) := slowest
  if timed > 0 then
    IO.eprintln s!"slow-declaration: the slowest, {n} of {m}, took {elapsed} ms"
