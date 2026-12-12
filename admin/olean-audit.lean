import Lean

/-!
Audits the compiled `.olean` files of the modules named on the command line,
or one per line in the file an `@<file>` argument names, for every construct
that makes compiled code run something the kernel did not check, or that the
kernel never checks, against `admin/tcb-allowlist` (the first argument), which
`admin/ledger` checks the sources against too:

- `@[implemented_by]`, `@[extern]`, `@[csimp]`, `@[init]`, `@[builtin_init]`,
  and `@[export]` entries, read from each module's serialized
  `ModuleData.entries` across all its `.olean*` parts, without importing it, so
  no module initializer or extension callback runs;
- `unsafe` and `partial` declarations, by each constant's kernel kind (a
  `partial def f` compiles through `f._unsafe_rec`, an `unsafe` term in `f`
  through `f.unsafe_<n>`, both attributed to `f`);
- any reference to `Lean.trustCompiler`, and any `native_decide` axiom, which
  are never allowed.

Each pinned `@[implemented_by]` that names a theorem must have that theorem,
in the same module, state exactly `@decl = @replacement`; the kernel replay
checks its proof. Any construct the allowlist does not pin for the module's
file fails the run. `debug.skipKernelTC` leaves no trace in `ModuleData`, so
`admin/ledger` bans it in the sources and kernel replay rejects what it adds.
-/

open Lean

structure Pin where
  kind : String
  decl : Name
  theorem? : Option Name

/-- Where `admin/tcb-allowlist` names a module's source. -/
def fileOf (m : Name) : String :=
  let path := "/".intercalate (m.components.map (·.toString (escape := false)))
  if [`VerifiedGarbage, `RindIsa, `AvxIfma, `Cosim].contains m.getRoot then
    s!"proofs/verified-garbage/{path}.lean"
  else s!"proofs/{path}.lean"

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- The declaration a compiler-generated auxiliary stands for. -/
def owner (n : Name) : Name :=
  match n with
  | .str p s => if s == "_unsafe_rec" || s.startsWith "unsafe_" then owner p else n
  | _ => n

def parsePins (text : String) : Except String (Std.HashMap String (Array Pin)) := do
  let mut pins : Std.HashMap String (Array Pin) := {}
  for line in text.splitOn "\n" do
    let words := (((line.splitOn "#")[0]!).splitOn " ").filter (· ≠ "")
    match words with
    | [] => pure ()
    | kind :: _ =>
      unless ["implemented_by", "csimp", "unsafe", "partial"].contains kind do
        throw s!"olean-audit: unknown kind in allowlist line {line}"
      match words with
      | [_, file, decl] => pins := pins.alter file (·.getD #[] |>.push ⟨kind, decl.toName, none⟩ |> some)
      | [_, file, decl, thm] => pins := pins.alter file (·.getD #[] |>.push ⟨kind, decl.toName, some thm.toName⟩ |> some)
      | _ => throw s!"olean-audit: cannot read allowlist line {line}"
  return pins

/-- The data of a module's most private part, which holds every declaration
and extension entry of the others. -/
unsafe def readModule (module : Name) : IO ModuleData := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"olean-audit: {module} has no .olean at {mFile}"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  let some (first, _) := parts[0]? | throw <| IO.userError s!"olean-audit: cannot read {module}"
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"olean-audit: {module} has no .olean.private beside {mFile}"
  let some (last, _) := (if first.isModule then parts.back? else parts[0]?) | unreachable!
  return last

/-- `bv_decide`'s LRAT-checked reflection uses `Lean.ofReduceBool` too, so only
the name `native_decide`'s axioms carry tells them apart. -/
def trustsCompiler : List Name := [`Lean.trustCompiler]

/-- Each finding of one module: (kind, declaration, replacement). -/
unsafe def findings (d : ModuleData) : Array (String × Name × Name) × Array String := Id.run do
  let mut out := #[]
  let mut banned := #[]
  let pairs (ext : Name) : Array (Name × Name) :=
    match d.entries.find? (·.1 == ext) with
    | some (_, es) => unsafeCast es
    | none => #[]
  for (decl, target) in pairs Compiler.implementedByAttr.ext.name do
    -- An `unsafe` term's opaque wrapper and a `partial def`'s implementation
    -- are attributed to their declaration below.
    let generated := match decl, target with
      | .str p s, .str q t => p == q && s.startsWith "unsafe_impl_" && t.startsWith "unsafe_"
      | _, _ => false
    unless generated || target == decl.str "_unsafe_rec" do
      out := out.push ("implemented_by", userName decl, userName target)
  for (kind, ext) in [("extern", externAttr.ext.name), ("init", regularInitAttr.ext.name),
      ("builtin_init", builtinInitAttr.ext.name), ("export", exportAttr.ext.name)] do
    for (decl, _) in pairs ext do
      out := out.push (kind, userName decl, .anonymous)
  match d.entries.find? (·.1 == Compiler.CSimp.ext.ext.name) with
  | some (_, es) =>
    for e in (unsafeCast es : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry)) do
      let e := match e with | .global e => e | .scoped _ e => e
      out := out.push ("csimp", userName e.thmName, .anonymous)
  | none => pure ()
  for ci in d.constants do
    let n := userName ci.name
    match ci with
    | .defnInfo v =>
      if v.safety == .unsafe then out := out.push ("unsafe", owner n, .anonymous)
      else if v.safety == .partial then out := out.push ("partial", owner n, .anonymous)
    | _ => if ci.isUnsafe then out := out.push ("unsafe", owner n, .anonymous)
    if n.components.any (· == `native_decide) then
      banned := banned.push s!"{n} is a native_decide axiom"
    for c in ci.getUsedConstantsAsSet do
      if trustsCompiler.contains c then
        banned := banned.push s!"{n} uses {c}"
  return (out.qsort (fun a b => a.1 < b.1 || a.1 == b.1 && Name.quickLt a.2.1 b.2.1), banned)

def moduleArgs (args : List String) : IO (Array Name) := do
  let mut mods := #[]
  for a in args do
    if a.startsWith "@" then
      for l in (← IO.FS.lines (a.drop 1).toString) do
        if l.trimAscii.toString != "" then mods := mods.push l.trimAscii.toString.toName
    else mods := mods.push a.toName
  return mods

unsafe def main (args : List String) : IO UInt32 := do
  let allow :: rest := args | throw <| IO.userError "usage: olean-audit <allowlist> <module | @file>..."
  let pins ← IO.ofExcept (parsePins (← IO.FS.readFile allow))
  initSearchPath (← findSysroot)
  let mut errors := #[]
  let mut count := 0
  for m in ← moduleArgs rest do
    let d ← readModule m
    let file := fileOf m
    let mine := pins.getD file #[]
    let (found, banned) := findings d
    errors := errors ++ banned.map (s!"{m}: " ++ ·)
    let theorems : Std.HashMap Name ConstantInfo :=
      d.constants.foldl (fun s ci => s.insert (userName ci.name) ci) {}
    for (kind, decl, target) in found do
      count := count + 1
      match mine.find? (fun p => p.kind == kind && p.decl == decl) with
      | none => errors := errors.push s!"{m}: {kind} {decl} is not pinned for {file} in admin/tcb-allowlist"
      | some p =>
        let some thm := p.theorem? | continue
        let ok := match theorems[thm]? with
          | some (.thmInfo v) => match v.type.eq? with
            | some (_, lhs, rhs) => userName lhs.constName == decl && userName rhs.constName == target
              && lhs.isConst && rhs.isConst
            | none => false
          | _ => false
        unless ok do
          errors := errors.push s!"{m}: {thm} is not a theorem in {m} stating @{decl} = @{target}, which its @[implemented_by] needs"
  if errors.isEmpty then
    IO.println s!"olean-audit: {count} pinned constructs, none unpinned"
    return 0
  for e in errors do IO.eprintln e
  IO.eprintln s!"olean-audit: {errors.size} unpinned or unproven compiler overrides or unchecked declarations"
  return 1
