import Lean
import Std.Sync.Mutex

/-!
Replays every declaration of the modules named on the command line, or one
per line in the file an `@<file>` argument names, through a fresh copy of
Lean's kernel, with `Kernel.Environment.replay`, the function
the toolchain's `leanchecker` calls, and fails when the kernel rejects one. So
a declaration some elaborator or tactic added without the kernel's check,
which `#print axioms` reads from the same environment and would not notice,
fails the run. `admin/prove lean` runs it, with `lake env lean --run`, on
every module the proofs build from this repository.

Each module is replayed once, against the declarations it imports, as
`leanchecker` replays it. `leanchecker` imports each module's imports on its
own, though, and for hundreds of modules over Mathlib that took most of its
time and memory, and a second import of a module in one process copies it
into memory rather than mapping it. So this imports the modules from outside
the arguments once per group of modules that can share an environment, the
import closure of some modules nothing else imports, whose declarations
share no name (rind's per-target translations share global names). Each
group's modules replay in chunks, in parallel, as many as `lean -j` allows,
which `admin/prove` sizes by memory (`lean --run` ignores
`LEAN_NUM_THREADS`); a chunk adds the declarations it imports from other
chunks without checking them, since their own chunks check them.

With `--dependencies=<dir>` the audit streams one declaration graph per
group to <dir>/<n>.jsonl. Only consume it after successful replay. Rows
give the owning module, declaration, kind and direct dependencies. Keep
all rows for a name, since imported proofs can differ.

With `--export-only=<dir>` it skips replay and writes `<dir>/<n>.json` for the `n`th
group, for `admin/external-kernels`: the group's leaves, which import every
module it replays, the declarations of those modules an external kernel must
check, and the fewest of them as roots whose export holds the rest.
-/

open Lean

/-- What the replay reads of one module: its imports, and the declarations of
its most private part, which holds every declaration of the others. -/
structure Replayed where
  imports : Array Import
  constants : Array (Name × ConstantInfo)
  deriving Inhabited

unsafe def readModule (module : Name) : IO Replayed := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"kernel-replay: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  -- The regions stay mapped until exit, since the declarations live in them.
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"kernel-replay: cannot read {module}"
  -- A module-system file's exported part leaves out its private declarations
  -- and unexposed bodies, which only its private part holds.
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"kernel-replay: {module} has no .olean.private beside {mFile}"
  -- A file that left the module system can keep stale parts beside its `.olean`.
  let some (last, _) := (if first.isModule then parts.back? else parts[0]?) | unreachable!
  return { imports := first.imports, constants := last.constNames.zip last.constants }

/-- The modules of `mods` that `roots` reach through imports, roots included,
each after its imports. -/
partial def postorder (mods : Std.HashMap Name Replayed) (roots : Array Name) : Array Name :=
  let rec visit (m : Name) (s : NameSet × Array Name) : NameSet × Array Name :=
    if s.1.contains m || !mods.contains m then s
    else
      let s := mods[m]!.imports.foldl (fun s i => visit i.module s) (s.1.insert m, s.2)
      (s.1, s.2.push m)
  (roots.foldl (fun s r => visit r s) ({}, #[])).2

/-- Modules per chunk. Each chunk adds the declarations it imports from the
others, so smaller chunks cost more of that and run more in parallel. -/
def chunkSize := 16

/-- Adds the declaration `n` of `trusted`, after those of `trusted` it uses,
without checking it, unless the environment has it. -/
partial def trust (trusted : Std.HashMap Name ConstantInfo) (n : Name) :
    StateT (Kernel.Environment × NameSet) IO Unit := do
  let some ci := trusted[n]? | return
  if (← get).2.contains n then return
  let visit (ns : List Name) := modify fun (k, seen) => (k, ns.foldl NameSet.insert seen)
  let add (d : Declaration) : StateT (Kernel.Environment × NameSet) IO Unit := do
    match (← get).1.addDeclWithoutChecking d with
    | .ok k => modify fun (_, seen) => (k, seen)
    | .error e => throw <| IO.userError s!"kernel-replay: cannot add {n}: {← (e.toMessageData {}).toString}"
  if ((← get).1.find? n).isSome then return
  match ci with
  | .ctorInfo i => trust trusted i.induct
  | .recInfo i => i.all.forM (trust trusted)
  | .inductInfo i =>
    let ctors := i.all.flatMap fun t => match (trusted[t]? : Option ConstantInfo) with
      | some (.inductInfo ti) => ti.ctors
      | _ => []
    visit (i.all ++ ctors)
    for t in i.all ++ ctors do
      if let some c := trusted[t]? then
        for d in c.getUsedConstantsAsSet do trust trusted d
    let types ← i.all.mapM fun t => do
      let some (.inductInfo ti) := (trusted[t]? : Option ConstantInfo) | throw <| IO.userError s!"kernel-replay: {t} is not an inductive"
      let ctors ← ti.ctors.mapM fun c => do
        let some (.ctorInfo ci) := (trusted[c]? : Option ConstantInfo) | throw <| IO.userError s!"kernel-replay: {c} is not a constructor"
        pure { name := c, type := ci.type : Constructor }
      pure { name := t, type := ti.type, ctors : InductiveType }
    add (.inductDecl i.levelParams i.numParams types i.isUnsafe)
  | _ =>
    visit [n]
    for d in ci.getUsedConstantsAsSet do trust trusted d
    match ci with
    | .defnInfo i => add (.defnDecl i)
    | .thmInfo i => add (.thmDecl i)
    | .axiomInfo i => add (.axiomDecl i)
    | .opaqueInfo i => add (.opaqueDecl i)
    | _ => add .quotDecl

/-- Builds the kernel environment for `chunk` by adding only the constants of
its imported local modules that `newConstants` transitively reference, then
drops the temporary `trusted` map before kernel checking begins. -/
def buildChunkEnv (mods : Std.HashMap Name Replayed) (base : Kernel.Environment)
    (chunk : Array Name) (newConstants : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let own := chunk.foldl NameSet.insert {}
  let mut trusted : Std.HashMap Name ConstantInfo := {}
  for m in postorder mods (chunk.flatMap fun m => mods[m]!.imports.map (·.module)) do
    unless own.contains m do
      for (n, ci) in mods[m]!.constants do
        trusted := trusted.insert n ci
  let mut roots : Array Name := #[]
  for (_, ci) in newConstants do
    for d in ci.getUsedConstantsAsSet do
      if trusted.contains d then
        roots := roots.push d
    if let .inductInfo i := ci then
      for t in i.all do
        if trusted.contains t then
          roots := roots.push t
  let (_, env, _) ← (roots.forM (trust trusted)).run (base, {})
  return env

/-- Replays the declarations of `chunk` over `base`, the modules from outside
the arguments, with only the reachable imported local declarations added
unchecked. -/
unsafe def replayChunk (mods : Std.HashMap Name Replayed) (base : Kernel.Environment)
    (chunk : Array Name) : IO Unit := do
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for m in chunk do
    for (n, ci) in mods[m]!.constants do
      newConstants := newConstants.insert n ci
  let env ← buildChunkEnv mods base chunk newConstants
  try
    discard <| env.replay newConstants
  catch e =>
    throw <| IO.userError s!"kernel-replay: the kernel rejects a declaration of one of {chunk}: {e}"

/-- The components of `n`, as JSON, so a reader can compare names without
parsing Lean's escapes. -/
def nameJson : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameJson p).push s
  | .num p i => (nameJson p).push i

def isStandard (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Count certificate markers in the name itself. A dot inside an escaped
component never starts a new namespace. -/
def bvMarkers : Name → Nat
  | .anonymous => 0
  | .num p _ => bvMarkers p
  | .str p s =>
    let count := bvMarkers p
    match p with
    | .str (.str root "_native") "bv_decide" =>
      if !root.isAnonymous && s.startsWith "ax_" && s.toList.all isIdRest then count + 1 else count
    | _ => count

/-- Read the components directly: a dotted string, a numeric string and a
numeric component must stay distinct. Certificate names are never ordinary
allowances, since that would bypass the type check below. -/
def readAllowed (path : String) : IO NameSet := do
  let mut allowed : NameSet := {}
  for line in ← IO.FS.lines path do
    let invalid := IO.userError s!"kernel-replay: invalid allowed axiom {line}"
    let .ok (.arr parts) := Json.parse line | throw invalid
    let mut n := Name.anonymous
    for part in parts do
      match part with
      | .str s =>
        if s.isEmpty then throw invalid
        n := .str n s
      | _ =>
        let .ok i := part.getNat? | throw invalid
        n := .num n i
    if n.isAnonymous || n == ``sorryAx || isStandard n || bvMarkers n != 0 then
      throw invalid
    if allowed.contains n then
      throw <| IO.userError s!"kernel-replay: duplicate allowed axiom {line}"
    allowed := allowed.insert n
  return allowed

/-- The same certificate shape as Rind.BvAxioms, without importing any
of the code under replay into this checker. -/
def isBvAxiom (info : AxiomVal) : Bool := Id.run do
  unless bvMarkers info.name == 1 do return false
  -- #bv_axioms also counts marker text inside escaped components.
  unless (info.name.toString.splitOn "._native.bv_decide.ax_").length == 2 do return false
  let .app (.app (.app (.const ``Eq [.succ .zero]) (.const ``Bool [])) lhs)
      (.const ``Bool.true []) := info.type | return false
  let .app (.app (.const `Std.Tactic.BVDecide.Reflect.verifyBVExpr []) (.const _ []))
      (.const _ []) := lhs | return false
  return info.levelParams.isEmpty

/-- Audit every safe declaration, even an unused axiom generated by a tactic.
Follow types and bodies into the imported environment (including sorryAx in Init).
Use one worklist per group since different translations reuse names. -/
def audit (mods : Std.HashMap Name Replayed) (members : Array Name)
    (base : Environment) (allowed unused : NameSet) (graph : Option IO.FS.Handle) : IO NameSet := do
  let mut unused := unused
  -- Lean allows different proofs of the same theorem, even across imported
  -- and replayed modules. Environment.find? retains only one of them.
  let data := base.header.moduleData
  let size := data.foldl (fun n m => n + m.constants.size) 0
  let mut imported : Std.HashMap Name (List (Name × ConstantInfo)) := .emptyWithCapacity size
  for m in data, owner in base.header.moduleNames do
    for n in m.constNames, ci in m.constants do
      imported := imported.insert n ((owner, ci) :: imported.getD n [])
  let mut localNames : Std.HashSet Name := {}
  let mut todo := #[]
  for m in members do
    for (n, ci) in mods[m]!.constants do
      unless ci.isUnsafe || ci.isPartial do
        localNames := localNames.insert n
        todo := todo.push (m, ci)
  let mut seen : Std.HashSet Name := {}
  while let some (owner, ci) := todo.back? do
    todo := todo.pop
    let n := ci.name
    if let .axiomInfo ax := ci then
      if n == ``sorryAx || !(isStandard n || isBvAxiom ax || allowed.contains n) then
        throw <| IO.userError s!"kernel-replay: unpermitted axiom {n}"
      unused := unused.erase n
    -- getUsedConstantsAsSet includes an inductive's own constructors.
    -- The kernel checks the whole mutual block, including sibling types.
    let deps := ci.getUsedConstantsAsSet
    let deps := match ci with
      | .inductInfo i => i.all.foldl NameSet.insert deps
      | _ => deps
    if let some out := graph then
      let kind := match ci with
        | .axiomInfo ax => if isBvAxiom ax then "bv_decide" else "axiom"
        | .thmInfo _ => "theorem"
        | _ => "definition"
      out.putStrLn (Json.arr #[toJson (nameJson owner), toJson (nameJson n), toJson kind,
        toJson (deps.toList.map nameJson)]).compress
    for d in deps do
      unless seen.contains d do
        seen := seen.insert d
        if let some deps := imported[d]? then
          for dep in deps do todo := todo.push dep
        else unless localNames.contains d do
          throw <| IO.userError s!"kernel-replay: unknown dependency {d}"
  return unused

/-- What `admin/external-kernels` exports of the modules `order` of a group
whose leaves are `leaves`: every declaration of theirs an external kernel can
check, all but unsafe and partial definitions, which no kernel checks, and
axioms, which one checks where a declaration uses one; and as roots for
`leanexport`, those of them no other uses, but constructors and recursors,
which their inductive's export holds, so the export of the roots holds all. -/
def exportRoots (mods : Std.HashMap Name Replayed) (leaves order : Array Name) : Json := Id.run do
  let decls := order.flatMap fun m => mods[m]!.constants.filter fun (_, ci) =>
    match ci with
    | .axiomInfo _ => false
    | .defnInfo i => i.safety == .safe
    | _ => !ci.isUnsafe
  let used := decls.foldl (init := ({} : NameSet)) fun s (_, ci) =>
    ci.getUsedConstantsAsSet.foldl NameSet.insert s
  let roots := decls.filterMap fun (n, ci) => match ci with
    | .ctorInfo _ | .recInfo _ => none
    -- Name.toString skips escaping for macro scopes. leanexport parses
    -- name literals, where even a generated _@ component needs guillemets.
    | _ => if used.contains n then none else some (Name.toStringWithSep "." true n)
  return Json.mkObj [
    ("modules", toJson (leaves.map toString)),
    ("roots", toJson roots),
    ("declarations", toJson (decls.map fun (n, _) => nameJson n))]

/-- Lean 4.36's `findOLean` caches each package's root, keyed by a name it
may read from an imported `.olean`, so freeing those regions would leave the
cache reading freed memory. While they are still mapped, this replaces its
entries with one under another search path, which the next call discards. -/
def dropOLeanCache : IO Unit := do
  let sp ← searchPathRef.get
  searchPathRef.set (sp ++ sp)
  try discard <| findOLean `Init finally searchPathRef.set sp

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Optional `--workers=<N>` caps concurrent chunk tasks in the streaming pool
  -- (default 4) so hundreds of chunk closures are never queued upfront.
  let (workers, args) ← match args with
    | arg :: rest =>
      if arg.startsWith "--workers=" then
        let raw := (arg.drop 10).toString
        match raw.toNat? with
        | some n =>
          if n > 0 then pure (n, rest)
          else throw <| IO.userError s!"kernel-replay: --workers must be positive, got {raw}"
        | none => throw <| IO.userError s!"kernel-replay: invalid --workers value {raw}"
      else pure (4, args)
    | [] => pure (4, [])
  let (skipFile, args) ← match args with
    | arg :: rest =>
      if arg.startsWith "--skip-replay=" then pure (some (arg.drop 14).toString, rest)
      else pure (none, args)
    | [] => pure (none, [])
  let mut skipped : NameSet := {}
  if let some path := skipFile then
    for line in ← IO.FS.lines path do
      let name := line.toName
      unless name.isAnonymous do skipped := skipped.insert name
  -- The standalone Arm slice admits no partial definitions, including
  -- private helpers in the local models its proof statements depend on.
  let total := args.head? == some "--total"
  let args := if total then args.drop 1 else args
  -- The Lake workspace, `proofs/`, whose own builds are this repository's.
  let root := (← IO.FS.realPath (← IO.currentDir)).toString
  let mode :: args := args | throw <| IO.userError "kernel-replay: missing mode"
  let exportOnly := mode.startsWith "--export-only=" && !total
  let allowed ← if mode.startsWith "--allowed-axioms=" then
    readAllowed (mode.drop 17).toString
  else if exportOnly then pure {} else
    throw <| IO.userError "kernel-replay: expected --allowed-axioms=<file> or --export-only=<dir>"
  let checkUnused := !exportOnly && args.head? == some "--check-unused"
  let args := if checkUnused then args.drop 1 else args
  let (graphs, args) := match args with
    | arg :: rest => if !exportOnly && arg.startsWith "--dependencies=" then
        (some (arg.drop 15).toString, rest)
      else (none, args)
    | [] => (none, [])
  let mut unused := if checkUnused then allowed else {}
  -- `@<file>` stands for the modules its lines name, since Windows caps a
  -- command line at 32,767 characters and the proofs' modules take more.
  let mut names : Array Name := #[]
  for arg in args do
    if arg.startsWith "@" then
      for line in ← IO.FS.lines (String.ofList (arg.toList.drop 1)) do
        names := names.push line.toName
    else
      names := names.push arg.toName
  if names.isEmpty || names.any (·.isAnonymous) then
    throw <| IO.userError "usage: kernel-replay [--workers=<N>] [--skip-replay=<file>] [--total] (--allowed-axioms=<file> [--check-unused] [--dependencies=<dir>] | --export-only=<dir>) (<module> | @<file of modules>)..."
  let mut mods : Std.HashMap Name Replayed := {}
  for m in names do
    let data ← readModule m
    if total then
      -- A partial def has an opaque logical body. The compiler's
      -- _unsafe_rec helper is marked partial even for total recursion.
      for (name, ci) in data.constants do
        if let .opaqueInfo _ := ci then
          throw <| IO.userError s!"kernel-replay: opaque or partial definition {name} in {m}"
    mods := mods.insert m data
  if mods.size != names.size then
    throw <| IO.userError "kernel-replay: a module is named twice"
  -- The modules nothing else imports, each of whose closures elaboration
  -- built as one environment.
  let imported : NameSet := mods.fold (init := {}) fun s _ d =>
    d.imports.foldl (fun s i => s.insert i.module) s
  let leaves := (names.filter (!imported.contains ·)).qsort Name.lt
  -- Groups of leaves whose closures' declarations share no name, each with
  -- the module that declares each name.
  let mut groups : Array (Array Name × NameMap Name) := #[]
  for leaf in leaves do
    let members := postorder mods #[leaf]
    let fits (owners : NameMap Name) : Bool := members.all fun m =>
      mods[m]!.constants.all fun (n, _) => (owners.find? n).all (· == m)
    let add (owners : NameMap Name) : NameMap Name := members.foldl (init := owners) fun o m =>
      mods[m]!.constants.foldl (fun o (n, _) => o.insert n m) o
    match groups.findIdx? (fits ·.2) with
    | some i => groups := groups.modify i fun (ls, o) => (ls.push leaf, add o)
    | none => groups := groups.push (#[leaf], add {})
  let mut done : NameSet := {}
  let hits := skipped.size
  let mut failed := false
  for (ls, _) in groups, n in [0:groups.size] do
    let members := postorder mods ls
    let order := members.filter (!done.contains ·)
    done := order.foldl NameSet.insert done
    if exportOnly then
      let dir := (mode.drop 14).toString
      IO.FS.writeFile s!"{dir}/{n}.json" (exportRoots mods ls order).compress
      continue
    -- What the group's modules import from outside the arguments.
    let mut imports : Array Import := #[]
    let mut seen : NameSet := {}
    for m in members do
      for i in mods[m]!.imports do
        unless mods.contains i.module || seen.contains i.module do
          seen := seen.insert i.module
          imports := imports.push { module := i.module, importAll := true }
    -- A module of this repository's own build that is not an argument would
    -- load unchecked here, so the caller's list of modules missed it.
    for i in imports do
      let path ← IO.FS.realPath (← findOLean i.module)
      if path.toString.startsWith (root ++ "/") && !path.toString.startsWith (root ++ "/.lake/packages/") then
        throw <| IO.userError s!"kernel-replay: {i.module}, from this build at {path}, is imported but not an argument"
    let env ← importModules imports {} (loadExts := false)
    let graph ← graphs.mapM fun dir => IO.FS.Handle.mk s!"{dir}/{n}.jsonl" .write
    unused ← audit mods members env allowed unused graph
    -- A trusted inductive cannot depend on a declaration still awaiting replay
    -- in its chunk. Postorder visits imports first, so erasing a hit propagates
    -- to all its importers, including those in later groups.
    for m in order do
      if skipped.contains m && mods[m]!.imports.any (fun i =>
          mods.contains i.module && !skipped.contains i.module) then
        skipped := skipped.erase m
    let replayOrder := order.filter (!skipped.contains ·)
    let mut chunks : Array (Array Name) := #[]
    for i in [0:replayOrder.size:chunkSize] do
      chunks := chunks.push replayOrder[i:i + chunkSize].toArray
    -- Process largest chunks first (LPT) through a bounded worker pool so at
    -- most `workers` chunk environments are live in memory at once.
    let chunkCost (c : Array Name) : Nat :=
      c.foldl (fun acc m => acc + mods[m]!.constants.size) 0
    chunks := chunks.qsort fun a b => chunkCost a > chunkCost b
    let sortedChunks := chunks
    let baseKernel := env.toKernelEnv
    let workerCount := min workers sortedChunks.size
    if workerCount <= 1 then
      for chunk in sortedChunks do
        try
          replayChunk mods baseKernel chunk
        catch e =>
          IO.eprintln e
          failed := true
    else
      let nextIdx ← Std.Mutex.new (0 : Nat)
      let mut pool := #[]
      for _ in [0:workerCount] do
        pool := pool.push (← IO.asTask (prio := .dedicated) do
          let mut workerFailed := false
          while true do
            let idx ← nextIdx.atomically do
              let i ← get
              set (i + 1)
              return i
            if h : idx < sortedChunks.size then
              try
                replayChunk mods baseKernel sortedChunks[idx]
              catch e =>
                IO.eprintln e
                workerFailed := true
            else
              break
          return workerFailed)
      for t in pool do
        match t.get with
        | .ok wf => if wf then failed := true
        | .error e =>
          IO.eprintln e
          failed := true
    dropOLeanCache
    env.freeRegions
  if skipped.size < hits then
    IO.eprintln s!"kernel-replay: cache hits promoted to replay for uncached local imports: {hits - skipped.size}"
  if done.size != mods.size then
    throw <| IO.userError s!"kernel-replay: replayed {done.size} of {mods.size} modules"
  unless unused.isEmpty do
    throw <| IO.userError s!"kernel-replay: unused allowed axioms: {unused.toList}"
  return if failed then 1 else 0
