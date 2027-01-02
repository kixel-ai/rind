import Rind.Drop.Aarch64Entries
import Rind.Drop.X86_64Entries

/-! The certificates that the listed drop code needs, for `just prove
drop-listings`: `lean --run DropPaths.lean <aarch64> <x86_64>`, from the files
`admin/drop-glue`'s `code` mode wrote. It explores each entry at the size the
release build gives it, and prints the certificate, as `RindIsa/Drop.lean`
spells it, of each one whose size or paths are others. An entry that no such
certificate fits, because what the theorems say of it would have to change, it
prints as refused, with what to look at.

No proof uses this file. The kernel explores every entry again. -/

open Rind.Drop

/-! ## Certificates as Lean -/

def bracket (items : List String) (sep : String := ", ") : String := "[" ++ sep.intercalate items ++ "]"
def base (b : Base) : String := bracket (b.map toString)

def len : Len → String
  | .const n => s!"(.const {n})"
  | .field b off width shift => s!"(.field {base b} {off} {width} {shift})"

def effect : Effect → String
  | .wipe b off l => s!".wipe {base b} {off} {len l}"
  | .clobber b off l => s!".clobber {base b} {off} {len l}"
  | .free b l => s!".free {base b} {len l}"
  | .release b l => s!".release {base b} {len l}"
  | .box off => s!".box {off}"

def path (es : List Effect) : String := bracket (es.map effect)

def glue (g : Glue) : String :=
  s!"⟨\"{g.name}\", {g.size}, .{g.wipes.str},\n     {bracket (g.paths.map path) ",\n      "}⟩"

def enum (e : Enum) : String :=
  let variant v := s!"⟨\"{v.name}\", {v.lo}, {v.hi}, {v.off}, {v.size}, .{v.wipes.str}⟩"
  s!"⟨\"{e.name}\", {e.size}, {e.tagOff}, {e.tagWidth},\n     {bracket (e.variants.map variant) ",\n      "},\n     " ++
    s!"{bracket (e.paths.map fun (lo, hi, es) => s!"({lo}, {hi}, {path es})") ",\n      "}⟩"

/-! ## What an architecture's code does -/

/-- The state that stops `exploreAll`: the first that `step` refuses. -/
def stop {σ : Type} [Same σ] (step : σ → Option (Next σ)) : Nat → List σ → List σ → Option σ
  | _, [], [] => none
  | 0, _, _ => none
  | n + 1, [], later => stop step n later []
  | n + 1, s :: now, later => match step s with
    | none => some s
    | some (.done _) => stop step n now later
    | some (.go ss) => stop step n (ss ++ now) later
    | some (.meet s) => stop step n now (if later.any (Same.same s) then later else s :: later)

/-- The end of every path, or where one stops, as `at'` says it of a state. -/
def follow {σ : Type} [Same σ] (at' : σ → String) (step : σ → Option (Next σ)) (fuel : Nat) (s : σ) : Except String (List End) :=
  match explore step fuel s with
  | some ends => .ok ends
  | none => .error ((stop step fuel [s] []).elim s!"takes more than {fuel} steps" at')

/-- `admin/drop-listings` prints the instruction, the `i`th that the listing has of the function `f`. -/
def stopsAt (i : Nat) (f : String) : String := s!"stops at {i} of {f}"
def frees : String := "frees another block than `Blocks.lean` and `shape` in `Entries.lean` say it owns, or one it has not wiped"

def armAt (s : AArch64.Sym) : String :=
  if (s.fn.relocs.find? (·.off = 4 * s.at')).any (·.sym = AArch64.deallocName) then frees else stopsAt s.at' s.fn.name

def x86At (s : X86_64.Sym) : String :=
  match s.loc with
  | .fn f i => stopsAt i f.name
  | .leaf _ => "wipes more than the value and the blocks that `Blocks.lean` and `shape` in `Entries.lean` say it owns"
  | .dealloc => frees

/-- What is there under a name. -/
def named {α : Type} (name : String) (x : Option α) : Except String α := x.elim (.error s!"has no {name} in `Entries.lean`") .ok

/-- How each architecture explores its code, with the bounds of its theorems. -/
structure Arch where
  name : String
  glues : List Glue
  enums : List Enum
  /-- The certificates that `drops` is about. -/
  entries : List String
  /-- An entry's paths where its value has the size, and how much more stack than it is given they need. -/
  ends : String → Nat → (more : Nat) → Except String (List End)
  /-- An HPKE key's under its tags, likewise. -/
  hpke : Option Nat → Nat → (more : Nat) → Except String (List End)
  /-- What `hpkeAgrees` explores, its boxes' code too. -/
  boxed : Option Nat → Nat → (more : Nat) → Except String (List End)
  /-- An enum's under a variant's tag, likewise, and its accessor's. -/
  pair : Enum → Variant → Nat → (more : Nat) → Except String (List End)
  accessor : Enum → Variant → Except String (List End)

/-- An HPKE key without its boxes' code, for which a store of four zero bytes stands in. -/
def unboxed (sh : Shape) : Shape := { sh with blocks := [] }
def isBox (name : String) : Bool := name.startsWith "box_"

def arm : Arch where
  name := "aarch64"
  glues := aarch64
  enums := aarch64Enums
  entries := AArch64.entries.map (·.glue)
  ends name size more := do
    let e ← named name (AArch64.entries.find? (·.glue == name))
    let fn ← named e.symbol (AArch64.code.find? (·.name == e.symbol))
    follow armAt (AArch64.step AArch64.code (AArch64.shape name size) (e.room + more)) 1000 { fn }
  hpke d e more :=
    -- str wzr, [x0]; ret
    let code := AArch64.hpkeCode.map fun f => if isBox f.name then { name := f.name, words := [0xb900001f, 0xd65f03c0] } else f
    follow armAt (AArch64.step code (unboxed (AArch64.hpkeKeyShape d e)) (128 + more)) 4000 { fn := AArch64.hpkeDrop d }
  boxed d e more := follow armAt (AArch64.step AArch64.hpkeCode (AArch64.hpkeKeyShape d e) (128 + more)) 4000 { fn := AArch64.hpkeDrop d }
  pair e v t more := follow armAt (AArch64.step AArch64.enumCode (e.shape AArch64.table v t) (80 + more)) 1000 { fn := AArch64.keyPairDrop }
  accessor e v := do
    let fn ← named (e.accessor v) (AArch64.code.find? (·.name == e.accessor v))
    follow armAt (AArch64.step AArch64.code e.any 0) 8 { fn }

def x86 : Arch where
  name := "x86_64"
  glues := x86_64
  enums := x86_64Enums
  entries := X86_64.entries.map (·.glue)
  -- Its theorems give every drop the same stack, which `step` does not count.
  ends name size _ := do
    let e ← named name (X86_64.entries.find? (·.glue == name))
    let fn ← named e.symbol (X86_64.code.find? (·.name == e.symbol))
    follow x86At (X86_64.step X86_64.code (X86_64.shape name size)) 2000 { loc := .fn fn 0 }
  hpke d e _ :=
    let code := X86_64.hpkeCode.map fun f => if isBox f.name then { name := f.name, body := [.clear32 .rdi 0, .ret] } else f
    follow x86At (X86_64.step code (unboxed (X86_64.hpkeKeyShape d e))) 20000 { loc := .fn (X86_64.hpkeDrop d) 0 }
  boxed d e _ := follow x86At (X86_64.step X86_64.hpkeCode (X86_64.hpkeKeyShape d e)) 20000 { loc := .fn (X86_64.hpkeDrop d) 0 }
  pair e v t _ := follow x86At (X86_64.step X86_64.enumCode (e.shape X86_64.table v t)) 4000 { loc := .fn X86_64.keyPairDrop 0 }
  accessor e v := do
    let fn ← named (e.accessor v) (X86_64.code.find? (·.name == e.accessor v))
    follow x86At (X86_64.step X86_64.code e.any) 8 { loc := .fn fn 0 }

/-! ## New certificates -/

/-- The paths found, once each: the certified ones as they were, then the new ones. -/
def renew (old : List (List Effect)) (ends : List End) : List (List Effect) :=
  let new := (ends.map (·.effects)).eraseDups
  old.filter new.contains ++ new.filter (!old.contains ·)

/-- What `run` finds, or how much more stack than `file` gives would let it, or else what stops it. -/
def within (file : String) (run : (more : Nat) → Except String (List End)) : Except String (List End) :=
  match run 0 with
  | .ok ends => .ok ends
  | .error why => match (List.range 32).find? fun n => (run (16 * n)).isOk with
    | some n => .error s!"needs {16 * n} bytes of stack more than `{file}` gives it"
    | none => .error why

/-- The possible decapsulation tags for each HPKE key. -/
def hpkeTags : String → List (Option Nat)
  | "hpke_private_key" => (List.range 5).map some
  | "hpke_public_key" => [none]
  | _ => []

/-- The certificate of a drop at a size, or what is wrong. An HPKE key's rests on its boxes', which `certs` has. -/
def certify (a : Arch) (certs : List Glue) (g : Glue) (size : Nat) (wipes : String) : Except String Glue := do
  if wipes ≠ g.wipes.str then throw s!"must wipe {wipes} and not {g.wipes.str}"
  let paths ← if !(hpkeTags g.name).isEmpty then hpke else
    if !a.entries.contains g.name then throw "is no entry of `Entries.lean`"
    renew g.paths <$> within "Aarch64Entries.lean" (a.ends g.name size)
  let new := { g with size, paths }
  unless new.ok && new.boxed do throw "leaves a byte that it must wipe, or frees a block with one"
  if !(hpkeTags g.name).isEmpty then
    for d in hpkeTags g.name do for e in List.range 5 do
      let paths := hpkePaths (new :: certs) d e
      unless paths.all (wipesLast size ·.reverse) do
        throw "has a path that does not end as `wipesLast` in `Tagged.lean` says, which `hpkeAgrees` needs"
      let ends ← within "Aarch64Entries.lean" (a.boxed d e)
      unless found paths ends do throw "takes other paths with its boxes' code than their certificates have"
  return new
where
  hpke := do
    let mut paths := []
    for d in hpkeTags g.name do for e in List.range 5 do
      let sh := hpkeShape (fun _ => []) d e
      if size ≠ sh.size then throw s!"has {size} bytes and not the {sh.size} of `Tagged.lean`"
      let ends ← within "Aarch64Entries.lean" (a.hpke d e)
      let held := (hpkeBoxes d e).map (·.off)
      paths := paths ++ ends.map fun p => { p with effects := p.effects.map fun
        | .wipe [] off (.const 4) => if held.contains off then .box off else .wipe [] off (.const 4)
        | other => other }
    return renew g.paths paths

/-- The same of an enum whose variants have the sizes `variants`. -/
def certifyEnum (a : Arch) (e : Enum) (size : Nat) (variants : List (String × Nat × String)) : Except String Enum := do
  if variants.map (·.1) ≠ e.variants.map (·.name) then throw s!"has the variants {variants.map (·.1)}"
  let new := { e with size, variants := (e.variants.zip variants).map fun (v, _, size, _) => { v with size } }
  let mut paths := []
  for v in new.variants, (_, _, wipes) in variants do
    if wipes ≠ v.wipes.str then throw s!"must wipe {wipes} of its variant {v.name} and not {v.wipes.str}"
    unless v.found new (← a.accessor new v) do throw s!"finds its variant {v.name} by another tag or at another offset"
    for t in (List.range (v.hi + 1)).drop v.lo do
      let ends ← (within "Aarch64Tagged.lean" (a.pair new v t)).mapError (s!"with its variant {v.name}: {·}")
      -- The certified range, whose end may be past the last variant's tag.
      let (lo, hi) := ((e.paths.find? fun (lo, hi, _) => lo ≤ t ∧ t ≤ hi).map fun (lo, hi, _) => (lo, hi)).getD (t, t)
      paths := paths ++ (renew (e.on t) ends).map (lo, hi, ·)
  let new := { new with paths }
  unless new.ok do throw "leaves a byte that it must wipe, or frees a block with one"
  return new

/-! ## The release build's drops -/

def certifyAll (a : Arch) (header : List String) : List String :=
  let words := header.map (·.splitOn " ")
  let drops := words.filterMap fun | ["drop", name, size, wipes] => some (name, size.toNat?.getD 0, wipes) | _ => none
  let variants e := words.filterMap fun
    | ["variant", e', name, size, wipes] => if e' = e then some (name, size.toNat?.getD 0, wipes) else none
    | _ => none
  let known := a.glues.map (·.name) ++ a.enums.map (·.name)
  let show' {α : Type} (kind name : String) (old : String) (text : α → String) : Except String α → List String
    | .ok new => if text new = old then [] else [s!"{kind} {a.name} {name}", text new]
    | .error e => [s!"refused {a.name} {name}: {e}"]
  -- Every certificate at its new size except the HPKE keys that depend on the others.
  let certs := (a.glues.filter fun g => (hpkeTags g.name).isEmpty).map fun g =>
    ((drops.find? (·.1 = g.name)).bind fun (_, size, wipes) => (certify a [] g size wipes).toOption).getD g
  (known.filter fun n => !(drops.map (·.1)).contains n).map (s!"refused {a.name} {·}: has a certificate but is no drop of the release build") ++
    drops.flatMap fun (name, size, wipes) =>
      match a.glues.find? (·.name == name), a.enums.find? (·.name == name) with
      | some g, _ => show' "glue" name (glue g) glue (certify a certs g size wipes)
      | none, some e => show' "enum" name (enum e) enum (certifyEnum a e size (variants name))
      | none, none => [s!"refused {a.name} {name}: is new, so it needs a certificate, an entry in `Entries.lean` and its blocks in `Blocks.lean`"]

def main (args : List String) : IO Unit := do
  let [armFile, x86File] := args | throw <| IO.userError "usage: DropPaths.lean <aarch64> <x86_64>"
  for (a, file) in [(arm, armFile), (x86, x86File)] do
    let header := (← IO.FS.lines file).toList.takeWhile (!·.startsWith "function ")
    for line in certifyAll a header do IO.println line
