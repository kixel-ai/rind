module
public import Trial.Start
public import Compare.Concrete
public import Trial.Slice
@[expose] public section

/-! The random comparisons. For each form, random words matching its mask on random states, run by
Sail's output (`sailStep`) and by the slice (`step`), with random undefined values:
`compare <forms.tsv> <first form> <last form> <runs per form> <seed>`
or written for `admin/vg-cosim-runner.rs` to run on this machine's CPU:
`compare cpu <forms.tsv> <first form> <last form> <runs per form> <seed> <file>` -/

namespace Trial
open Armv9 Sail
attribute [local instance] hooks

abbrev Gen := StateM UInt64
def draw : Gen UInt64 := modifyGet fun s0 =>
  let s : UInt64 := s0 + 0x9E3779B97F4A7C15
  let z : UInt64 := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z : UInt64 := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)
def upTo (n : Nat) : Gen Nat := return (← draw).toNat % n

/-- A 64-bit value, uniform half of the time and otherwise built from lanes at the edges. -/
def word : Gen Nat := do
  let r := (← draw).toNat
  match ← upTo 8 with
  | 0 => pure 0
  | 1 => pure (2 ^ 64 - 1)
  | 2 | 3 =>
    let w := 8 <<< (← upTo 4)
    let mut v := 0
    for i in List.range (64 / w) do
      let lane ← match ← upTo 6 with
        | 0 => pure 0 | 1 => pure 1 | 2 => pure (2 ^ (w - 1)) | 3 => pure (2 ^ (w - 1) - 1)
        | 4 => pure (2 ^ w - 1) | _ => return r
      v := v ||| lane <<< (i * w)
    pure v
  | _ => pure r
def words (n : Nat) : Gen Nat := do
  let mut v := 0
  for i in List.range n do v := v ||| (← word) <<< (64 * i)
  pure v

/-- Features any answer to which will do: LSE2 picks the combined or the split path of a pair, and
the others are asked about but change nothing here. -/
def either : List Feature := [.FEAT_LSE2, .FEAT_AFP, .FEAT_GCS, .FEAT_SPE, .FEAT_BRBE, .FEAT_PAuth, .FEAT_TME]

structure Start where
  x : Array Nat
  sp : Nat
  pc : Nat
  z : Array Nat
  nzcv : BitVec 4
  dit : Bool
  vl : ArmPilot.VL
  undefined : UInt64
  lacks : List Feature

def start : Gen Start := do
  let vl := [ArmPilot.VL.b128, .b256, .b512, .b1024, .b2048].getD (← upTo 5) .b128
  let mut x := #[]
  for _ in List.range 31 do x := x.push (← word)
  let sp ← word
  let sp := if (← upTo 8) == 0 then sp else sp / 16 * 16
  -- A branch goes at most 2^27 either way, or to a register's value below 2^55: see `runForm`.
  let pc := (← word) % 2 ^ 54 + 2 ^ 30
  -- Low 128 bits by lanes, the rest a cheap repetition.
  let mut z := #[]
  for _ in List.range 32 do
    let lo ← words 2
    let hi ← word
    z := z.push (lo ||| (hi * ((2 ^ 1920 - 1) / (2 ^ 64 - 1))) <<< 128)
  let mut lacks := []
  for f in either do if (← upTo 2) == 0 then lacks := f :: lacks
  pure { x, sp, pc, z, nzcv := BitVec.ofNat 4 (← upTo 16), dit := (← upTo 2) == 1, vl, undefined := ← draw, lacks }

def Start.machine (s : Start) : ArmPilot.Machine where
  x i := .ofNat 64 s.x[i]!
  sp := .ofNat 64 s.sp
  pc := .ofNat 64 s.pc
  nzcv := s.nzcv
  dit := s.dit
  vl := s.vl
  z i := .ofNat 2048 s.z[i]!
  mem := background

def answers (seed : UInt64) (n : Nat) (p : Sail.Primitive) : p.reflect :=
  let r := ((words 4).run (seed + UInt64.ofNat n)).1
  match p with
  | .bool => r % 2 == 1
  | .int => (r % 2 ^ 70 : Int) - 2 ^ 69
  | .fin n => ⟨r % (n + 1), Nat.mod_lt _ (by omega)⟩
  | .bitvector n => BitVec.ofNat n r

/-- `Trial/Start.lean`'s state for `s`, with any value where any value will do. -/
def Start.sail (s : Start) : Whole :=
  let v := valuesOf s.machine
  let v := upd v .FeatureImpl (s.lacks.foldl (fun fs f => fs.set! (Functions.num_of_Feature f).toNat false) (v .FeatureImpl))
  let v := upd v .FPCR (.ofInt 64 (answers s.undefined 0 .int))
  let v := upd v .InGuardedPage (s.undefined % 2 == 0)
  let v := upd v .SPESampleInFlight (s.undefined % 3 == 0)
  { outside := {}, choiceState := answers s.undefined, regs := load v allRegisters }

def Whole.reg (σ : Whole) (r : Register) : RegisterType r := (σ.regs.get? r).getD default
/-- x0-x30, by Arm's own `get_R`. -/
def Whole.x (σ : Whole) (i : Nat) : BitVec 64 := match Functions.get_R i σ with | .ok v _ => v | .error .. => panic! "get_R"
def Whole.z (σ : Whole) (i : Nat) : BitVec 2048 := (σ.reg ._Z : Vector (BitVec 2048) 32)[i]!
def Whole.nzcv (σ : Whole) : BitVec 4 := let p : ProcState := σ.reg .PSTATE; p.N ++ p.Z ++ p.C ++ p.V

/-- What differs between the two final states. -/
def differs (s : Start) (m : ArmPilot.Machine) (σ : Whole) : List String := Id.run do
  let mut out := []
  for i in List.range 31 do
    if m.x i != σ.x i then out := s!"x{i}" :: out
  if m.sp != σ.reg .SP_EL0 then out := "sp" :: out
  if m.pc != σ.reg ._PC then out := "pc" :: out
  for i in List.range 32 do
    if (m.z i).setWidth m.vl.bits != (σ.z i).setWidth m.vl.bits then out := s!"z{i}" :: out
  if σ.nzcv != m.nzcv then out := "nzcv" :: out
  if (σ.reg .PSTATE : ProcState).DIT != BitVec.ofBool m.dit || m.dit != s.dit || m.vl != s.vl then out := "dit" :: out
  if m.trace != σ.outside.log.toList then out := "trace" :: out
  for a in m.trace do
    for i in List.range 96 do
      let p := a - 32 + BitVec.ofNat 64 i
      if m.mem p != byte σ p then out := s!"mem" :: out; break
  if σ.reg .FPSR != (0 : BitVec 64) then out := "fpsr" :: out
  out

def explain : Sail.Error exception → String
  | .User e => match e with
    | .Error_Undefined _ => "undefined" | .Error_See s => "see " ++ s
    | .Error_ConstrainedUnpredictable _ => "constrained-unpredictable"
    | .Error_ExceptionTaken _ => "exception" | _ => "other exception"
  | .Assertion s => "assert " ++ s
  | .Unreachable => "unreachable"
  | .Exit => "exit"

structure Tally where
  both : Nat := 0
  wrong : Nat := 0
  sliceOnly : List (String × Nat) := []
  sailOnly : Nat := 0
  neither : Nat := 0
  undispatched : Nat := 0
  sample : String := ""

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l with
  | [] => [(k, 1)]
  | (a, n) :: t => if a == k then (a, n + 1) :: t else (a, n) :: bump t k

def parse (s : String) : Nat := (s.drop 2).toString.toList.foldl (fun n c =>
  16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

def runForm (mask value : Nat) (runs : Nat) (seed : UInt64) : Tally := Id.run do
  let mut t : Tally := {}
  let mut g := seed
  for _ in List.range runs do
    let ((w, s), g') := (do
      let r := (← draw).toNat % 2 ^ 32
      let w := BitVec.ofNat 32 (r &&& (0xffffffff ^^^ mask) ||| value)
      return (w, ← start) : Gen (BitVec 32 × Start)).run g
    g := g'
    -- the theorems ask for branches below 2^55
    let low := (step w s.machine).all (·.pc.toNat < 2 ^ 55)
    let s := if low then s else { s with x := s.x.map (· % 2 ^ 55) }
    let sail := sailStep 0 w s.sail
    match ArmPilot.dispatch w with
    | none => t := { t with undispatched := t.undispatched + 1 }
    | some _ =>
      match step w s.machine, sail with
      | some m, .ok _ σ =>
        let d := differs s m σ
        if d.isEmpty then t := { t with both := t.both + 1 }
        else t := { t with wrong := t.wrong + 1, sample := if t.wrong == 0 then s!"{w} {d}" else t.sample }
      | some _, .error e _ => t := { t with sliceOnly := bump t.sliceOnly (explain e), sample := s!"{w}" }
      | none, .ok _ _ => t := { t with sailOnly := t.sailOnly + 1 }
      | none, .error _ _ => t := { t with neither := t.neither + 1 }
  t

/-! ## For the CPU -/

/-- `vg-cosim-runner.rs`'s addresses: its one instruction, where a taken branch goes, its data. -/
def cpuInsn := 0x1000001000
def cpuTarget := cpuInsn + 0x100
def cpuData := 0x1040000000
def cpuDataLen := 2048

/-- A word and a state the runner can run: a 128-bit vector length, SP and half of the registers
in its data, memory offsets small, branches to its target. -/
def cpuCase (group : String) (mask value : Nat) (fields : List (String × Nat × Nat)) : Gen (Nat × Start) := do
  let r := (← draw).toNat % 2 ^ 32
  let put (w : Nat) (f : Nat × Nat) (v : Nat) := w &&& (0xffffffff ^^^ ((2 ^ f.2 - 1) <<< f.1)) ||| (v % 2 ^ f.2) <<< f.1
  let field (n : String) := fields.lookup n
  let mut w := r &&& (0xffffffff ^^^ mask) ||| value
  let s ← start
  let mut x := #[]
  for _ in List.range 31 do
    x := x.push (← match ← upTo 4 with
      | 0 | 1 => (cpuData + 256 + ·) <$> upTo 1024
      | 2 => upTo 256
      | _ => word)
  if group == "LoadStore" then
    if let some f := field "imm12" then w := put w f (← upTo 64)
    if let some f := field "Rm" then x := x.setIfInBounds (w >>> f.1 % 32) (← upTo 64)
  if group == "BranchExcSys" then
    for n in ["imm26", "imm19", "imm14"] do
      if let some f := field n then w := put w f 0x40
    if let some f := field "Rn" then x := x.setIfInBounds (w >>> f.1 % 32) cpuTarget
  return (w, { s with x, sp := cpuData + 512 + 16 * (← upTo 64), pc := cpuInsn, z := s.z.map (· % 2 ^ 128), vl := .b128 })

def le (bytes n : Nat) : ByteArray := ⟨(Array.range bytes).map fun i => UInt8.ofNat (n >>> (8 * i))⟩

/-- A state as the runner lays it out: x0-x30, SP, NZCV, DIT, v0-v31, the data. -/
def cpuState (σ : Whole) : ByteArray :=
  let v := (List.range 32).foldl (fun b i => b ++ le 16 (σ.z i).toNat) .empty
  let data : ByteArray := ⟨(Array.range cpuDataLen).map fun i => ⟨byte σ (BitVec.ofNat 64 (cpuData + i))⟩⟩
  let x := (List.range 31).foldl (fun b i => b ++ le 8 (σ.x i).toNat) .empty
  x ++ le 8 (σ.reg .SP_EL0 : BitVec 64).toNat ++ le 4 σ.nzcv.toNat ++ le 4 (σ.reg .PSTATE : ProcState).DIT.toNat ++ v ++ data

/-- One case, unless Sail refuses it, the slice does, or it leaves the runner's data. -/
def cpuCaseBytes (w : Nat) (s : Start) : Option (UInt8 × ByteArray) := do
  let word := BitVec.ofNat 32 w
  let _ ← step word s.machine
  let .ok _ (σ : Whole) := sailStep 0 word s.sail | none
  let inside (lo hi a : Nat) : Bool := lo ≤ a && a ≤ hi
  let (sp, pc) := ((σ.reg .SP_EL0 : BitVec 64).toNat, (σ.reg ._PC : BitVec 64).toNat)
  guard (σ.outside.log.all fun a => inside cpuData (cpuData + cpuDataLen - 16) a.toNat)
  guard (inside (cpuData - 0x8000) (cpuData + cpuDataLen) sp && sp % 16 == 0)
  let marker ← if pc == cpuTarget then some 1 else if pc == cpuInsn + 4 then some 0 else none
  return (marker, cpuState s.sail ++ cpuState σ ++ ⟨#[marker, 15]⟩)

/-- Each word is a block of its own, with one case. Gives the bytes and the number of cases. -/
def cpuForm (name group : String) (mask value : Nat) (fields : List (String × Nat × Nat)) (runs : Nat)
    (seed : UInt64) : ByteArray × Nat := Id.run do
  let mut out := .empty
  let mut g := seed
  let mut cases := 0
  for _ in List.range (20 * runs) do
    if cases < runs then
      let ((w, s), g') := (cpuCase group mask value fields).run g
      g := g'
      if let some (_, c) := cpuCaseBytes w s then
        cases := cases + 1
        let kind : UInt8 := if group == "BranchExcSys" then 1 else 0
        out := out ++ ⟨#[1]⟩ ++ le 2 name.utf8ByteSize ++ name.toUTF8 ++ ⟨#[kind]⟩ ++ le 2 4 ++ le 4 w ++ le 4 1 ++ c
  return (out, cases)

end Trial

def main (args : List String) : IO UInt32 := do
  let (cpu, args) := if args.head? == some "cpu" then (true, args.tail) else (false, args)
  let file :: lo :: hi :: runs :: seed :: out := args | throw (.userError "usage")
  let lines := (← IO.FS.lines file).toList.drop lo.toNat! |>.take (hi.toNat! - lo.toNat!)
  let mut bad := 0
  let mut stream := "VGCS".toUTF8 ++ ⟨#[1]⟩ ++ Trial.le 4 (31 * 8 + 8 + 4 + 4 + 32 * 16 + Trial.cpuDataLen)
  for l in lines do
    let c := (l.splitOn "\t").toArray
    let (mask, value) := (Trial.parse c[2]!, Trial.parse c[3]!)
    let seed := UInt64.ofNat (seed.toNat! * 1000003 + (hash c[0]!).toNat)
    if cpu then
      let fields := (c[5]!.splitOn ",").filterMap fun f => match f.splitOn ":" with
        | [n, p] => match p.splitOn "+" with
          | [a, b] => some (n, a.toNat!, b.toNat!)
          | _ => none
        | _ => none
      let (b, n) := Trial.cpuForm c[0]! c[1]! mask value fields runs.toNat! seed
      stream := stream ++ b
      IO.println s!"{c[0]!}\t{n}"
    else
      let t := Trial.runForm mask value runs.toNat! seed
      if t.wrong > 0 || !t.sliceOnly.isEmpty then bad := bad + 1
      IO.println s!"{c[0]!}\tagree={t.both}\tDIFFER={t.wrong}\tslice-only={t.sliceOnly}\tsail-only={t.sailOnly}\tneither={t.neither}\tundispatched={t.undispatched}\t{t.sample}"
  if cpu then IO.FS.writeBinFile (out.head!) (stream ++ ⟨#[0]⟩)
  return if bad > 0 then 1 else 0
