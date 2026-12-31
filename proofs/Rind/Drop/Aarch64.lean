module
public import Rind.Drop.Aarch64Ops
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Release drop glue on ArmPilot

`step` runs one word of a `Fun` on symbolic registers. It uses
`ArmPilot.dispatch` to decode the word and refuses every form it does not
list. `sound` proves the step correct against `ArmPilot.execute`. It follows
calls too, except for the release wipe (covered by `zero_bytes`) and
`__rust_dealloc` (covered by `Frees`).
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-! ## `__rust_dealloc` -/

def deallocName : String := "_RNvC7___rustc14___rust_dealloc"

/-- The allocator a drop frees to, and the bytes of stack its
`__rust_dealloc` may use. -/
structure Env where
  heap : Heap
  room : Nat

/-- For code that frees nothing. -/
def Env.none : Env := ⟨Heap.none, 0⟩

/-- `__rust_dealloc`'s contract, all that a drop assumes of the allocator's
code. It is called with the start, size and alignment of a live block, whose
bytes are all zero unless the block is public, and with an aligned stack
pointer and `env.room` bytes below it that are no other live block's and not
the allocator's. It returns as the AAPCS64 says, the block is no longer live,
and all memory but that stack, the block and the allocator's own is unchanged. -/
def Frees (im : Image) (env : Env) : Prop :=
  ∀ (a : Machine) (L : Cell → Prop) (c : Cell), a.pc = im.symbols deallocName → env.heap.live a.mem L → L c →
    a.x 0 = c.start → (a.x 1).toNat = c.size → (a.x 2).toNat = c.align → 0 < c.size →
    (c.public = false → ∀ x, c.Has x → a.mem x = 0) → a.sp.toNat % 16 = 0 →
    (∀ x, Below a.sp env.room x → env.heap.Spares (fun d => L d ∧ d ≠ c) x) →
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ env.heap.live z.mem (fun d => L d ∧ d ≠ c) ∧
      ∀ x, ¬ Below a.sp env.room x → env.heap.Spares (fun d => L d ∧ d ≠ c) x → z.mem x = a.mem x

theorem Frees.none {im : Image} : Frees im .none := fun _ _ c _ live is => (live c is).elim

/-! ## Symbolic execution -/

/-- What a register or a stack slot holds: a register's value on entry, a
constant, the value's byte at `off` on entry, the address `off` past the start
of a block, the start of a block shifted left by `s`, the address of a word of
a function or of a symbol, or anything. A quadword the value or a block of it held on entry is
the start of the block at its own base, though it may be a length. -/
inductive Val where
  | init (r : Nat)
  | const (n : BitVec 64)
  | byte (off : Nat)
  | ptr (b : Base) (off : Nat)
  | shl (b : Base) (s : Nat)
  | link (f : Fun) (i : Nat)
  | junk
  deriving DecidableEq

/-- Where in the value or a block of it this points. -/
def Val.place : Val → Option (Base × Nat)
  | .init r => if r = 0 then some ([], 0) else none
  | .ptr b off => some (b, off)
  | _ => none

/-- This as the length of a wipe or a block. -/
def Val.len : Val → Option Len
  | .const n => some (.const n.toNat)
  | .ptr b 0 => Base.len b 0
  | .shl b s => Base.len b s
  | _ => none

/-- This as an alignment. -/
def Val.num : Val → Option Nat
  | .const n => some n.toNat
  | _ => none

/-- Whether this is zero. -/
def Val.zero : Val → Option Cond
  | .const n => some (.known (n == 0))
  | .ptr b 0 => some (.zero b)
  | _ => none

/-- Whether this has the bit clear. -/
def Val.clear (bit : Nat) : Val → Option Cond
  | .const n => some (.known ((n.setWidth 32).extractLsb' bit 1 == 0))
  | .byte off => if bit < 8 then some (.fact { off, k := 0, is := true, mask := 1 <<< bit }) else none
  | _ => none

/-- Whether the low `w` bits of this are `imm`. -/
def Val.is (w : Nat) (imm : BitVec 12) : Val → Option Cond
  | .const n => some (.known (n.setWidth w == imm.setWidth w))
  | .byte off => if imm.toNat < 256 then some (.fact { off, k := imm.setWidth 8, is := true }) else none
  | _ => none

/-- What NZCV says: whether Z is set, where a test decides that, or all of it. -/
inductive Flags where
  | zero (c : Cond)
  | known (nzcv : BitVec 4)
  deriving DecidableEq

/-- NZCV after comparing the low `w` bits of this with `imm`. -/
def Val.flags (w : Nat) (imm : BitVec 12) : Val → Option Flags
  | .const n => some (.known (compared (n.setWidth w) (imm.setWidth w)))
  | v => (v.is w imm).map .zero

/-- Whether NZCV meets the condition `c`. -/
def Flags.on (c : BitVec 4) : Flags → Option Cond
  | .zero q => if c = 0 then some q else none
  | .known f => some (.known (holds c f))

/-- What a function whose `x0` holds this returns. -/
def Val.ret : Val → Ret
  | .const n => if n = 0 then .null else .any
  | .ptr [] off => .field off
  | _ => .any

/-- A point on a path: the next word of a function, what the registers hold,
the quadwords from the stack pointer up to the entry's, the ones stored below
that, latest first, the flags, and what the path found and did. -/
structure Sym extends Trace where
  fn : Fun
  at' : Nat := 0
  regs : Nat → Val := .init
  depth : Nat := 0
  slots : List (Nat × Val) := []
  flags : Option Flags := none

/-- No path here waits for another. -/
instance : Same Sym := ⟨fun _ _ => false, nofun⟩

def Sym.set (s : Sym) (r : Nat) (v : Val) : Sym := { s with regs := fun q => if q = r then v else s.regs q }

/-- `x19`-`x29` hold what they did on entry. -/
def Sym.keeps (s : Sym) : Bool := (List.range' 19 11).all fun r => s.regs r = .init r

/-- The release build's name for the wipe, whose program `Zero.correct` is about. -/
def zeroName : String := "rind::low::aarch64::cpu::zero_bytes"

/-- After a call, which the AAPCS64 lets change every register but `x19`-`x29`
and the stack below its caller's. -/
def Sym.called (s : Sym) (t : Trace) : Sym :=
  { s with toTrace := t, regs := fun r => if 19 ≤ r ∧ r ≤ 29 then s.regs r else .junk
           flags := none, slots := s.slots.filter (·.1 ≤ s.depth) }

/-- The wipe. -/
def Sym.wipe (sh : Shape) (s : Sym) : Option Sym := do
  let (b, off) ← (s.regs 0).place
  let len ← (s.regs 1).len
  return s.called (← sh.wipe s.toTrace b off len)

/-- `__rust_dealloc`. -/
def Sym.free (sh : Shape) (s : Sym) : Option Sym := do
  let (b, off) ← (s.regs 0).place
  let len ← (s.regs 1).len
  let align ← (s.regs 2).num
  if off = 0 ∧ s.depth % 2 = 0 then return s.called (← sh.free s.toTrace b len align) else none

/-- Return to where `link` says: a caller on the path, or the entry's own
once no block of the value is left. -/
def Sym.back (sh : Shape) (link : Val) (s : Sym) : Option (Next Sym) :=
  match link with
  | .link f i => some (.go [{ s with fn := f, at' := i }])
  | _ => if link = .init 30 ∧ s.keeps ∧ s.depth = 0 ∧ sh.done s.toTrace then some (.done ⟨s.toTrace, (s.regs 0).ret⟩) else none

/-- A branch to a symbol: the wipe and `__rust_dealloc` run whole, and any
other function from its entry. -/
def Sym.to (code : List Fun) (sh : Shape) (s : Sym) (name : String) : Option (Next Sym) :=
  if name = zeroName then (s.wipe sh).bind (Sym.back sh (s.regs 30))
  else if name = deallocName then (s.free sh).bind (Sym.back sh (s.regs 30))
  else (code.find? (·.name == name)).map fun f => .go [{ s with fn := f, at' := 0 }]

/-- The byte of the value at `off`, on entry. -/
def Val.tagged (sh : Shape) (off : Nat) : Val := (sh.tags.lookup off).elim (.byte off) fun k => .const (k.setWidth 64)

/-- The `n` bytes `off` past where `v` points, one or eight: zero, or what they
were on entry. -/
def Sym.load (sh : Shape) (s : Sym) (v : Val) (off n : Nat) : Option Val := do
  let (b, o) ← v.place
  match ← sh.read s.toTrace b (o + off) n, n, b with
  | true, _, _ => some (.const 0)
  | false, 8, b => some (if b = [] ∧ sh.low (o + off) then .tagged sh (o + off) else .ptr (b ++ [o + off]) 0)
  | false, 1, [] => some (.tagged sh (o + off))
  | _, _, _ => none

/-- A store of `n` zero bytes `off` past where `v` points. -/
def Sym.clean (sh : Shape) (s : Sym) (v : Val) (off n : Nat) : Option Sym := do
  let (b, o) ← v.place
  return { s with toTrace := ← sh.wipe s.toTrace b (o + off) (.const n) }

/-- The word a branch by `off` words goes to, forward or backward. -/
def Sym.target (s : Sym) {n : Nat} (off : BitVec n) : Option Nat :=
  if off.msb = false then some (s.at' + off.toNat)
  else if s.at' + off.toNat < 2 ^ n then none
  else some (s.at' + off.toNat - 2 ^ n)

/-- The paths after a test, at the word `yes` if it holds and `no` if not. -/
def Sym.fork (s : Sym) (c : Cond) (yes no : Nat) : Next Sym :=
  .go ((s.toTrace.fork c).map fun (z, t) => { s with toTrace := t, at' := if z then yes else no })

/-- Whether the words from `i` jump through the function's table. -/
def Fun.switches (f : Fun) (i : Nat) : Bool :=
  AddressAt f.object i .x9 f.data 0 ∧ [0x1000008a, 0x3868692b, 0x8b0b094a, 0xd61f0140].zipIdx.all fun (w, k) =>
    site f.object (i + 2 + k) = some (w, none)

/-- One word on symbolic registers, one jump through a table, or one call of the
wipe or `__rust_dealloc`, with `room` bytes of stack for the code itself. -/
def step (code : List Fun) (sh : Shape) (room : Nat) (s : Sym) : Option (Next Sym) :=
  let on (s : Sym) : Option (Next Sym) := some (.go [{ s with at' := s.at' + 1 }])
  match site s.fn.object s.at' with
  | some (w, none) =>
    match dispatch (.ofNat 32 w) with
    | some (.movz d imm 0 2 0) => if d = 31 then none else on (s.set d.toNat (.const (imm.setWidth 64)))
    -- mov xd, xm
    | some (.orrR d 31 0 m 0 0 1 1) => if d = 31 ∨ m = 31 then none else on (s.set d.toNat (s.regs m.toNat))
    -- add xd, xn, #imm, where register 31 is sp
    | some (.add d n imm 0 0 0 1) =>
      if d = 31 then none
      else on (s.set d.toNat (match if n = 31 then none else (s.regs n.toNat).place with
        | some (b, off) => .ptr b (off + imm.toNat)
        | none => .junk))
    -- add xd, xn, #imm, lsl #12
    | some (.add d n imm 1 0 0 1) =>
      match (s.regs n.toNat).place with
      | some (b, off) => if d = 31 ∨ n = 31 then none else on (s.set d.toNat (.ptr b (off + (imm ++ 0#12).toNat)))
      | none => none
    -- add xd, xn, xm
    | some (.addReg d n 0 m 0 0 0 1) =>
      match (s.regs n.toNat).place, s.regs m.toNat with
      | some (b, off), .const k => if d = 31 ∨ n = 31 ∨ m = 31 then none else on (s.set d.toNat (.ptr b (off + k.toNat)))
      | _, _ => none
    -- lsl xd, xn, #10
    | some (.ubfm d n 53 54 1 2 1) =>
      match s.regs n.toNat with
      | .ptr b 0 => if d = 31 ∨ n = 31 then none else on (s.set d.toNat (.shl b 10))
      | _ => none
    -- stp xt, xu, [sp, #off]!
    | some (.stpPre t 31 u off 0 2) =>
      let depth := s.depth + (128 - off.toNat)
      if t = 31 ∨ u = 31 ∨ off.msb = false ∨ 126 < off.toNat ∨ s.depth % 2 = 1 ∨ room < 8 * depth then none
      else on { s with depth, slots := (depth - 1, s.regs u.toNat) :: (depth, s.regs t.toNat) :: s.slots }
    -- stp xt, xu, [sp, #off]
    | some (.stp t 31 u off 0 2) =>
      if t = 31 ∨ u = 31 ∨ off.msb = true ∨ s.depth % 2 = 1 ∨ s.depth < off.toNat + 2 then none
      else on { s with slots := (s.depth - off.toNat - 1, s.regs u.toNat) :: (s.depth - off.toNat, s.regs t.toNat) :: s.slots }
    -- ldp xt, xu, [sp], #off
    | some (.ldpPost t 31 u off 1 2) =>
      match s.slots.lookup s.depth, s.slots.lookup (s.depth - 1) with
      | some v, some v' =>
        if t = 31 ∨ u = 31 ∨ t = u ∨ off.msb = true ∨ s.depth % 2 = 1 ∨ s.depth < 2 ∨ s.depth < off.toNat then none
        else on { (s.set t.toNat v).set u.toNat v' with depth := s.depth - off.toNat }
      | _, _ => none
    -- ldp xt, xu, [xn, #off], where register 31 is sp
    | some (.ldp t n u off 1 2) =>
      if n = 31 then
        match s.slots.lookup (s.depth - off.toNat), s.slots.lookup (s.depth - off.toNat - 1) with
        | some v, some v' =>
          if t = 31 ∨ u = 31 ∨ t = u ∨ off.msb = true ∨ s.depth % 2 = 1 ∨ s.depth < off.toNat + 2 then none
          else on ((s.set t.toNat v).set u.toNat v')
        | _, _ => none
      else
        match s.load sh (s.regs n.toNat) (8 * off.toNat) 8, s.load sh (s.regs n.toNat) (8 * off.toNat + 8) 8 with
        | some v, some v' =>
          if t = 31 ∨ u = 31 ∨ t = u ∨ off.msb = true then none else on ((s.set t.toNat v).set u.toNat v')
        | _, _ => none
    -- str xt, [sp, #8*imm], and str xzr, [xn, #8*imm]
    | some (.str t n imm 0 3) =>
      if n = 31 then
        if t = 31 ∨ s.depth % 2 = 1 ∨ s.depth ≤ imm.toNat then none
        else on { s with slots := (s.depth - imm.toNat, s.regs t.toNat) :: s.slots }
      else if t = 31 then (s.clean sh (s.regs n.toNat) (8 * imm.toNat) 8).bind on
      else none
    -- str wzr, [xn, #4*imm]
    | some (.str 31 n imm 0 2) => if n = 31 then none else (s.clean sh (s.regs n.toNat) (4 * imm.toNat) 4).bind on
    -- ldr xt, [xn, #8*imm], where register 31 is sp
    | some (.ldr t n imm 1 3) =>
      if n = 31 then
        match s.slots.lookup (s.depth - imm.toNat) with
        | some v => if t = 31 ∨ s.depth % 2 = 1 ∨ s.depth ≤ imm.toNat then none else on (s.set t.toNat v)
        | none => none
      else
        match s.load sh (s.regs n.toNat) (8 * imm.toNat) 8 with
        | some v => if t = 31 then none else on (s.set t.toNat v)
        | none => none
    -- ldr xt, [xn], #imm
    | some (.ldrPost t n imm 1 3) =>
      match (s.regs n.toNat).place, s.load sh (s.regs n.toNat) 0 8 with
      | some (b, off), some v =>
        if t = 31 ∨ n = 31 ∨ n = t ∨ imm.msb = true then none
        else on ((s.set t.toNat v).set n.toNat (.ptr b (off + imm.toNat)))
      | _, _ => none
    -- ldrb wt, [xn], #imm
    | some (.ldrbPost t n imm 1 0) =>
      match (s.regs n.toNat).place, s.load sh (s.regs n.toNat) 0 1 with
      | some (b, off), some v =>
        if t = 31 ∨ n = 31 ∨ n = t ∨ imm.msb = true then none
        else on ((s.set t.toNat v).set n.toNat (.ptr b (off + imm.toNat)))
      | _, _ => none
    -- ldrb wt, [xn, #imm]
    | some (.ldrb t n imm 1 0) =>
      match s.load sh (s.regs n.toNat) imm.toNat 1 with
      | some v => if t = 31 ∨ n = 31 then none else on (s.set t.toNat v)
      | none => none
    -- cmp wn, #imm
    | some (.subsImm 31 n imm 0 1 1 0) =>
      match (s.regs n.toNat).flags 32 imm with
      | some f => if n = 31 then none else on { s with flags := some f }
      | none => none
    -- cmp xn, #imm
    | some (.subsImm 31 n imm 0 1 1 1) =>
      match (s.regs n.toNat).flags 64 imm with
      | some f => if n = 31 then none else on { s with flags := some f }
      | none => none
    -- csel xd, xn, xzr, eq
    | some (.csel d n 0 0 31 0 1) =>
      match s.flags.bind (Flags.on 0) with
      | some c =>
        if d = 31 ∨ n = 31 then none
        else some (.go ((s.toTrace.fork c).map fun (z, t) =>
          { s.set d.toNat (if z then s.regs n.toNat else .const 0) with toTrace := t, at' := s.at' + 1 }))
      | none => none
    -- csel xd, xn, xm, cond, where the flags are known
    | some (.csel d n 0 c m 0 1) =>
      match s.flags.bind (Flags.on c) with
      | some (.known z) =>
        if d = 31 ∨ n = 31 ∨ m = 31 then none else on (s.set d.toNat (s.regs (if z then n.toNat else m.toNat)))
      | _ => none
    -- csinc xd, xn, xm, cond, where the flags are known
    | some (.csinc d n 1 c m 0 1) =>
      match s.flags.bind (Flags.on c), (s.regs m.toNat).place with
      | some (.known z), some (b, off) =>
        if d = 31 ∨ n = 31 ∨ m = 31 then none else on (s.set d.toNat (if z then s.regs n.toNat else .ptr b (off + 1)))
      | _, _ => none
    -- cbz wt, #off, where the register's value is known
    | some (.cbz t off 0 0) =>
      match s.regs t.toNat, s.target off with
      | .const n, some to => if t = 31 then none else some (s.fork (.known (n.setWidth 32 == 0)) to (s.at' + 1))
      | _, _ => none
    -- cbz xt, #off
    | some (.cbz t off 0 1) =>
      match (s.regs t.toNat).zero, s.target off with
      | some c, some to => if t = 31 then none else some (s.fork c to (s.at' + 1))
      | _, _ => none
    -- cbnz xt, #off
    | some (.cbnz t off 1 1) =>
      match (s.regs t.toNat).zero, s.target off with
      | some c, some to => if t = 31 then none else some (s.fork c (s.at' + 1) to)
      | _, _ => none
    -- tbz wt, #bit, #off
    | some (.tbz t off bit 0 0) =>
      match (s.regs t.toNat).clear bit.toNat, s.target off with
      | some c, some to => if t = 31 then none else some (s.fork c to (s.at' + 1))
      | _, _ => none
    -- tbnz wt, #bit, #off
    | some (.tbnz t off bit 1 0) =>
      match (s.regs t.toNat).clear bit.toNat, s.target off with
      | some c, some to => if t = 31 then none else some (s.fork c (s.at' + 1) to)
      | _, _ => none
    -- b.cond #off
    | some (.bcond c off) =>
      match s.flags.bind (Flags.on c), s.target off with
      | some q, some to => some (s.fork q to (s.at' + 1))
      | _, _ => none
    -- b #off
    | some (.b off 0) => (s.target off).map fun to => .go [{ s with at' := to }]
    | some (.ret 0 30 0 0 2 0) => s.back sh (s.regs 30)
    | _ => none
  | some (w, some r) =>
    if w = 0x14000000 ∧ r = ⟨4 * s.at', "R_AARCH64_JUMP26", r.sym, 0⟩ then s.to code sh r.sym
    else if w = 0x94000000 ∧ r = ⟨4 * s.at', "R_AARCH64_CALL26", r.sym, 0⟩ then
      (s.set 30 (.link s.fn (s.at' + 1))).to code sh r.sym
    else if s.fn.switches s.at' then
      match s.regs 8 with
      | .const k => (s.fn.table[k.toNat]?).map fun t =>
        .go [{ ((s.set 9 .junk).set 10 .junk).set 11 .junk with at' := s.at' + 6 + t, flags := none }]
      | _ => none
    else none
  | none => none

/-! ## Soundness -/

/-- Every function of `code`, and the wipe, linked in the image. -/
structure Loaded (im : Image) (code : List Fun) : Prop where
  funs : ∀ f ∈ code, Linked im f
  zero : LoadedCode im Rind.AArch64.Zero.prog (im.symbols zeroName)

/-- What a drop needs of its caller. Its value owns the blocks `sh` lists,
apart from the `room` bytes of stack that its code uses and `__rust_dealloc`'s
below them, and from the live blocks `rest`. The stack pointer is aligned if
either stack is used. -/
structure Ready (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat) : Prop where
  aligned : 0 < room ∨ sh.blocks ≠ [] → a.sp.toNat % 16 = 0
  owns : sh.Owns env.heap rest (Below a.sp (room + env.room)) a.mem (a.x 0)

/-- The jump tables of `code`, the static data that a drop reads, are where the
image has them, and neither the drop nor the allocator writes them. -/
structure Statics (im : Image) (code : List Fun) (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat) : Prop where
  jumps : ∀ f ∈ code, ∀ i k, f.table[i]? = some k → a.mem (im.symbols f.data + BitVec.ofNat 64 i) = BitVec.ofNat 8 k ∧ k < 256 ∧
    sh.Fixed env.heap rest (Below a.sp (room + env.room)) a.mem (a.x 0) (im.symbols f.data + BitVec.ofNat 64 i)

/-- Most drops read none. -/
theorem Statics.none {im : Image} {code : List Fun} {a : Machine} {sh : Shape} {env : Env} {rest : Cell → Prop} {room : Nat}
    (jumps : ∀ f ∈ code, f.table = []) : Statics im code a sh env rest room where
  jumps f hf _ _ h := by rw [jumps f hf] at h; cases h

/-- Code that uses no stack and frees nothing needs nothing of its caller but the value. -/
theorem Ready.leaf {a : Machine} {e : Enum} (h : e.size < 2 ^ 64) (valid : e.Valid a.mem (a.x 0)) :
    Ready a e.any .none (fun _ => False) 0 where
  aligned h := by simp [Enum.any] at h
  owns.size := h
  owns.live := by
    rintro c (h | ⟨_, h, _⟩)
    · exact h
    · exact nomatch h.mem
  owns.alone _ h := nomatch h.mem
  owns.small _ h := nomatch h.mem
  owns.apart _ _ h := nomatch h.mem
  owns.clear _ h := nomatch h.mem
  owns.value _ _ := Nat.not_lt_zero _
  owns.spared _ _ := nofun
  owns.tags := valid

/-- What `x` is if `v` says what it holds, on a path from `a`. -/
def Val.Holds (im : Image) (code : List Fun) (a : Machine) : Val → BitVec 64 → Prop
  | .init r, x => x = a.x r
  | .const n, x => x = n
  | .byte off, x => x = (a.mem (a.x 0 + BitVec.ofNat 64 off)).setWidth 64
  | .ptr b off, x => x = start a.mem (a.x 0) b + BitVec.ofNat 64 off
  | .shl b s, x => x = start a.mem (a.x 0) b <<< s
  | .link f i, x => f ∈ code ∧ x = wordPc (im.symbols f.name) i
  | .junk, _ => True

variable {im : Image} {code : List Fun} {a b : Machine} {sh : Shape} {env : Env} {rest : Cell → Prop} {room : Nat} {s : Sym}

theorem Val.Holds.place {x : BitVec 64} {c : Base} {off : Nat} : ∀ {v : Val}, v.Holds im code a x → v.place = some (c, off) →
    x = start a.mem (a.x 0) c + BitVec.ofNat 64 off
  | .init r, h, e => by
    simp only [Val.place] at e
    split at e <;> cases e
    next z => subst z; exact h.trans (BitVec.add_zero _).symm
  | .ptr .., h, e => by cases e; exact h

theorem Val.Holds.len {x : BitVec 64} {l : Len} : ∀ {v : Val}, v.Holds im code a x → v.len = some l →
    l.of a.mem (a.x 0) < 2 ^ 64 → x.toNat = l.of a.mem (a.x 0)
  | .const _, h, e, _ => by cases e; exact congrArg _ h
  | .ptr b 0, h, e, lt => by
    rw [← Base.len_of e lt, show x = _ from h, BitVec.shiftLeft_zero]
    exact congrArg _ (BitVec.add_zero _)
  | .shl .., h, e, lt => by rw [← Base.len_of e lt, show x = _ from h]

theorem Val.Holds.zero {x : BitVec 64} {c : Cond} : ∀ {v : Val}, v.Holds im code a x → v.zero = some c →
    c.Is a.mem (a.x 0) (x == 0)
  | .const _, h, e => by cases e; exact congrArg (· == _) (Eq.symm h)
  | .ptr _ 0, h, e => by cases e; exact congrArg (· == _) ((BitVec.add_zero _).symm.trans (Eq.symm h))

theorem Val.Holds.clear {x : BitVec 64} {c : Cond} {bit : Nat} : ∀ {v : Val}, v.Holds im code a x → v.clear bit = some c →
    c.Is a.mem (a.x 0) ((x.setWidth 32).extractLsb' bit 1 == 0)
  | .const _, h, e => by cases e; exact congrArg (fun y : BitVec 64 => (y.setWidth 32).extractLsb' bit 1 == 0) (Eq.symm h)
  | .byte off, h, e => by
    simp only [Val.clear] at e
    split at e <;> cases e
    next lt =>
    have bits : ∀ (y : BitVec 8) (i : Fin 8), ((y &&& 1 <<< i.val == 0) == true) =
        (((y.setWidth 64).setWidth 32).extractLsb' i.val 1 == 0) := by decide +kernel
    rw [show x = _ from h]
    exact bits _ ⟨bit, lt⟩

theorem Val.Holds.is {x : BitVec 64} {c : Cond} {w : Nat} (word : 32 ≤ w) {imm : BitVec 12} :
    ∀ {v : Val}, v.Holds im code a x → v.is w imm = some c → c.Is a.mem (a.x 0) (x.setWidth w == imm.setWidth w)
  | .const _, h, e => by cases e; exact congrArg (fun y : BitVec 64 => y.setWidth w == imm.setWidth w) (Eq.symm h)
  | .byte off, h, e => by
    simp only [Val.is] at e
    split at e <;> cases e
    next lt =>
    rw [show x = _ from h, byte_eq word _ _ lt]
    exact (Fact.on_byte ..).trans (beq_true _)

/-- What the flags are if `f` says so. -/
def Flags.Holds (a : Machine) (nzcv : BitVec 4) : Flags → Prop
  | .zero c => c.Is a.mem (a.x 0) (holds 0 nzcv)
  | .known f => nzcv = f

theorem Val.Holds.flags {x : BitVec 64} {f : Flags} {w : Nat} (word : 32 ≤ w) {imm : BitVec 12} {v : Val}
    (h : v.Holds im code a x) (e : v.flags w imm = some f) : f.Holds a (compared (x.setWidth w) (imm.setWidth w)) := by
  unfold Val.flags at e
  split at e
  · cases e; exact congrArg (fun y : BitVec 64 => compared (y.setWidth w) (imm.setWidth w)) h
  · obtain ⟨c, is, rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [Flags.Holds, compared_zero]
    exact h.is word is

theorem Flags.Holds.on {nzcv c : BitVec 4} {f : Flags} {q : Cond} (h : f.Holds a nzcv) (e : f.on c = some q) :
    q.Is a.mem (a.x 0) (holds c nzcv) := by
  cases f with
  | known k => cases e; exact congrArg (AArch64.holds c) h.symm
  | zero r =>
    simp only [Flags.on] at e
    split at e <;> cases e
    next z => rw [z]; exact h

theorem Val.Holds.ret {x : BitVec 64} : ∀ {v : Val}, v.Holds im code a x → v.ret.Holds (a.x 0) x
  | .const n, h => by
    change (if n = 0 then Ret.null else Ret.any).Holds _ x
    split
    · next z => exact h.trans z
    · trivial
  | .ptr [] _, h => h
  | .init _, _ | .byte _, _ | .ptr (_ :: _) _, _ | .shl .., _ | .link .., _ | .junk, _ => trivial

/-- The `n`th quadword below the entry's stack pointer. -/
def slot (a : Machine) (n : Nat) : Addr := a.sp - BitVec.ofNat 64 (8 * n)

theorem slot_down (a : Machine) (n k : Nat) : slot a n + -BitVec.ofNat 64 (8 * k) = slot a (n + k) := by
  rw [slot, slot, ← BitVec.sub_eq_add_neg, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.mul_add]

theorem slot_up (a : Machine) {n k : Nat} (h : k ≤ n) : slot a n + BitVec.ofNat 64 (8 * k) = slot a (n - k) := by
  have := slot_down a (n - k) k
  rw [Nat.sub_add_cancel h] at this
  rw [← this, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

theorem slot_below {room : Nat} (fits : room < 2 ^ 64) {n : Nat} (lo : 1 ≤ n) (hi : 8 * n ≤ room) {x : Addr}
    (h : (x - slot a n).toNat < 8) : Below a.sp room x := by
  have := a.sp.isLt
  have := x.isLt
  simp only [Below, slot, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

theorem slot_sep {room : Nat} (fits : room < 2 ^ 64) {n k : Nat} (hn : 1 ≤ n ∧ 8 * n ≤ room) (hk : 1 ≤ k ∧ 8 * k ≤ room)
    (ne : n ≠ k) : Mem.Sep (slot a n) 8 (slot a k) 8 := by
  intro x h h'
  have := a.sp.isLt
  have := x.isLt
  simp only [slot, BitVec.toNat_sub, BitVec.toNat_ofNat] at h h'
  omega

/-- A callee's stack is below the slots its caller still has, and within the drop's own. -/
theorem slot_callee {under : Nat} (fits : room + under < 2 ^ 64) {d : Nat} (deep : 8 * d ≤ room) {x : Addr}
    (h : Below (slot a d) under x) : Below a.sp (room + under) x ∧ ∀ n, 1 ≤ n → n ≤ d → ¬ (x - slot a n).toNat < 8 := by
  have past (k : BitVec 64) : x - (a.sp - k) = x - a.sp + k := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
  simp only [Below, slot, BitVec.sub_sub, past] at h ⊢
  generalize x - a.sp = q at h ⊢
  have := q.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  constructor <;> omega

/-- The machine `b` holds what `s` says, having run from `a`. -/
structure Rel (im : Image) (code : List Fun) (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat)
    (s : Sym) (b : Machine) : Prop where
  x : ∀ r, (s.regs r).Holds im code a (b.x r)
  sp : b.sp = slot a s.depth
  depth : 8 * s.depth ≤ room
  z : ∀ r, 8 ≤ r → r < 16 → (b.z r).setWidth 64 = (a.z r).setWidth 64
  slots : ∀ n v, s.slots.lookup n = some v →
    (1 ≤ n ∧ 8 * n ≤ room) ∧ v.Holds im code a (Mem.read b.mem (slot a n) 8)
  trace : s.toTrace.Holds sh env.heap rest (Below a.sp (room + env.room)) a.mem (a.x 0) b.mem
  flags : ∀ f, s.flags = some f → f.Holds a b.nzcv

/-- And it is at the point `s`. -/
structure Describes (im : Image) (code : List Fun) (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat)
    (s : Sym) (b : Machine) : Prop extends Rel im code a sh env rest room s b where
  fn : s.fn ∈ code
  pc : b.pc = wordPc (im.symbols s.fn.name) s.at'

/-- A path returned as it says, what it found of the value holds, its effects
are all it did to memory but for its stack and the allocator's own, and it left
no block of the value's. -/
structure Ends (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat) (e : End) (b : Machine) : Prop where
  returned : Returned a b
  trace : e.toTrace.Holds sh env.heap rest (Below a.sp (room + env.room)) a.mem (a.x 0) b.mem
  done : sh.done e.toTrace = true
  ret : e.ret.Holds (a.x 0) (b.x 0)

/-- Writing a register. -/
theorem Rel.set (r : Rel im code a sh env rest room s b) (d : Nat) {v : Val} {n : BitVec 64} (h : v.Holds im code a n) (q : Nat) :
    ((s.set d v).regs q).Holds im code a ((b.writeX d n).x q) := by
  simp only [Machine.writeX, Sym.set]
  split
  · exact h
  · exact r.x q

/-- Storing a quadword below the entry's stack pointer. -/
theorem Rel.store (r : Rel im code a sh env rest room s b) (ready : Ready a sh env rest room) (fits : room + env.room < 2 ^ 64)
    {n : Nat} (at' : 1 ≤ n ∧ 8 * n ≤ room) {v : Val} {x : BitVec 64} (h : v.Holds im code a x) :
    Rel im code a sh env rest room { s with slots := (n, v) :: s.slots } { b with mem := Mem.write b.mem (slot a n) 8 x } :=
  { r with
    slots := fun k u e => by
      simp only [List.lookup_cons] at e
      split at e
      · next same =>
        cases e
        obtain rfl := eq_of_beq same
        refine ⟨at', ?_⟩
        have back : Mem.read (Mem.write b.mem (slot a k) 8 x) (slot a k) 8 = x := Mem.readW_writeW_self64 ..
        rwa [back]
      · next ne =>
        obtain ⟨le, holds⟩ := r.slots k u e
        refine ⟨le, ?_⟩
        rw [Mem.read_write_sep (slot_sep (room := room) (by omega) le at' (ne_of_beq_false ne)) (by decide)]
        exact holds
    trace := r.trace.write ready.owns fun x hx =>
      Mem.write_apply fun h => hx (slot_below fits at'.1 (by omega) h) }

/-- A byte of the value. -/
theorem Rel.tagged (ready : Ready a sh env rest room) {off : Nat} {x : BitVec 64}
    (is : x = (a.mem (a.x 0 + BitVec.ofNat 64 off)).setWidth 64) : (Val.tagged sh off).Holds im code a x := by
  unfold Val.tagged
  cases tag : sh.tags.lookup off with
  | none => exact is
  | some k => exact is.trans (congrArg (BitVec.setWidth 64) (ready.owns.tags _ _ (lookup_mem tag)))

/-- What the value or a block of it holds where `v` points. -/
theorem Rel.load (r : Rel im code a sh env rest room s b) (ready : Ready a sh env rest room) {v u : Val} {x : BitVec 64}
    {off n : Nat} (hv : v.Holds im code a x) (h : s.load sh v off n = some u) :
    (n = 8 → u.Holds im code a (Mem.read b.mem (x + BitVec.ofNat 64 off) 8)) ∧
      (n = 1 → u.Holds im code a ((b.mem (x + BitVec.ofNat 64 off)).setWidth 64)) := by
  simp only [Sym.load, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, o, place, z, read, h⟩ := h
  rw [hv.place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  constructor
  · rintro rfl
    have quad := r.trace.quad ready.owns read
    split at h
    · cases h; exact quad
    · cases h
      split
      · next is =>
        obtain ⟨rfl, low⟩ := is
        refine Rel.tagged ready (quad.trans (BitVec.eq_of_toNat_eq ?_))
        rw [start_append, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        exact ready.owns.low low (by decide) (by decide)
      · exact quad.trans (BitVec.add_zero _).symm
    · contradiction
    · cases h
  · rintro rfl
    have byte := (r.trace.read ready.owns read (i := 0) (by decide)).2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at byte
    split at h
    · cases h; rw [byte]; rfl
    · contradiction
    · cases h; exact Rel.tagged ready (congrArg _ byte)
    · cases h

/-- Storing zeros there. -/
theorem Rel.clean (r : Rel im code a sh env rest room s b) (ready : Ready a sh env rest room) (fits : room + env.room < 2 ^ 64)
    {t : Sym} {v : Val} {x : BitVec 64} {off n : Nat} (hv : v.Holds im code a x) (h : s.clean sh v off n = some t) :
    t.fn = s.fn ∧ t.at' = s.at' ∧
      Rel im code a sh env rest room t { b with mem := Rind.Zero.wipe b.mem (x + BitVec.ofNat 64 off) n } := by
  simp only [Sym.clean, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, o, place, t, wipe, rfl⟩ := h
  rw [hv.place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨inside, trace⟩ := r.trace.wipe ready.owns wipe
  refine ⟨rfl, rfl, { r with trace, slots := fun k v e => ?_ }⟩
  obtain ⟨le, holds⟩ := r.slots k v e
  refine ⟨le, ?_⟩
  rw [show Mem.read _ (slot a k) 8 = Mem.read b.mem (slot a k) 8 from Mem.read_congr fun i hi => ite_eq_right fun hit =>
    ready.owns.in_clear (inside _ hit) (slot_below fits le.1 (by omega) (by rw [at_offset (by omega)]; exact hi))]
  exact holds

/-- What a routine that returned leaves, if it kept its caller's stack. -/
theorem Rel.called (r : Rel im code a sh env rest room s b) {z : Machine} (ret : Returned b z) {t : Trace}
    (trace : t.Holds sh env.heap rest (Below a.sp (room + env.room)) a.mem (a.x 0) z.mem)
    (kept : ∀ n, 1 ≤ n ∧ n ≤ s.depth → ∀ x, (x - slot a n).toNat < 8 → z.mem x = b.mem x) :
    Rel im code a sh env rest room (s.called t) z where
  x q := by
    simp only [Sym.called]
    split
    · next h => rw [ret.saved q h.1 h.2]; exact r.x q
    · trivial
  sp := ret.sp.trans r.sp
  depth := r.depth
  z q lo hi := (ret.savedV q lo hi).trans (r.z q lo hi)
  slots k v e := by
    have found : ∀ {l : List (Nat × Val)}, (l.filter (·.1 ≤ s.depth)).lookup k = some v → k ≤ s.depth ∧ l.lookup k = some v := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        obtain ⟨n, u⟩ := e
        intro h
        by_cases le : n ≤ s.depth
        · simp only [List.filter_cons, le, decide_true, ↓reduceIte, List.lookup_cons] at h ⊢
          split at h
          · next same => exact ⟨(eq_of_beq same) ▸ le, h⟩
          · exact ih h
        · simp only [List.filter_cons, le, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨deep, h⟩ := ih h
          refine ⟨deep, ?_⟩
          rw [List.lookup_cons, show (k == n) = false from beq_eq_false_iff_ne.mpr (by omega)]
          exact h
    obtain ⟨deep, e⟩ := found e
    obtain ⟨le, holds⟩ := r.slots k v e
    refine ⟨le, ?_⟩
    rw [show Mem.read z.mem (slot a k) 8 = Mem.read b.mem (slot a k) 8 from Mem.read_congr fun i hi =>
      kept k ⟨le.1, deep⟩ _ (by rw [at_offset (by omega)]; exact hi)]
    exact holds
  trace := trace
  flags := nofun

/-- Returning from the wipe leaves what `Sym.wipe` says. -/
theorem Rel.wipe (r : Rel im code a sh env rest room s b) (ready : Ready a sh env rest room) (fits : room + env.room < 2 ^ 64)
    {t : Sym} (h : s.wipe sh = some t) {z : Machine} (ret : Returned b z)
    (mem : z.mem = Rind.Zero.wipe b.mem (b.x 0) (b.x 1).toNat) :
    Rel im code a sh env rest room t z := by
  simp only [Sym.wipe, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, off, place, l, len, t, wipe, rfl⟩ := h
  rw [(r.x 0).place place, (r.x 1).len len (r.trace.small ready.owns (Shape.wipe_reaches wipe))] at mem
  obtain ⟨inside, trace⟩ := r.trace.wipe ready.owns wipe
  have deep := r.depth
  refine r.called ret (mem ▸ trace) fun n hn x hx => ?_
  rw [mem]
  exact ite_eq_right fun hit => ready.owns.in_clear (inside _ hit) (slot_below fits hn.1 (by omega) hx)

/-- And returning from `__rust_dealloc` what `Sym.free` says. -/
theorem Rel.free (r : Rel im code a sh env rest room s b) (ready : Ready a sh env rest room) (frees : Frees im env)
    (fits : room + env.room < 2 ^ 64) (pc : b.pc = im.symbols deallocName) {t : Sym} (h : s.free sh = some t) :
    ∃ pcs z, im.Runs b pcs z ∧ Returned b z ∧ Rel im code a sh env rest room t z := by
  simp only [Sym.free, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, off, place, l, len, align, is, h⟩ := h
  split at h <;> try contradiction
  next ok =>
  obtain ⟨rfl, even⟩ := ok
  simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨t, free, rfl⟩ := h
  have two : (b.x 2).toNat = align := by
    have := r.x 2
    unfold Val.num at is
    split at is <;> cases is
    next k held => rw [held] at this; exact congrArg _ this
  have some : sh.blocks ≠ [] := by
    rintro none
    simp [Shape.free, Shape.block, none] at free
  obtain ⟨e, start, size, al, live, pos, ⟨d, has, eq⟩, zero, others, next⟩ := r.trace.free ready.owns free
  have sizeOf : l.of a.mem (a.x 0) < 2 ^ 64 := by
    rw [← size, eq]
    exact ready.owns.small d has
  have deep := r.depth
  have aligned : b.sp.toNat % 16 = 0 := by
    have := ready.aligned (.inr some)
    have := a.sp.isLt
    rw [r.sp, slot, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have under {x : Addr} (h : Below b.sp env.room x) : Below a.sp (room + env.room) x :=
    (slot_callee fits deep (r.sp ▸ h)).1
  have spared {x : Addr} (h : Below a.sp (room + env.room) x) :
      env.heap.Spares (fun d => sh.live rest a.mem (a.x 0) s.toTrace d ∧ d ≠ e) x :=
    (ready.owns.spared x (.inr h)).mono others
  obtain ⟨pcs, z, run, ret, live', same⟩ := frees b _ e pc r.trace.live live
    (((r.x 0).place place).trans ((BitVec.add_zero _).trans start.symm)) (((r.x 1).len len sizeOf).trans size.symm)
    (two.trans al.symm) pos zero aligned fun x h => spared (under h)
  refine ⟨pcs, z, run, ret, r.called ret (next _ live' fun x hx => same x fun h => hx (under h)) fun n hn x hx => ?_⟩
  exact same x (fun h => (slot_callee fits deep (r.sp ▸ h)).2 n hn.1 hn.2 hx) (spared (slot_below fits hn.1 (by omega) hx))

theorem Rel.back (r : Rel im code a sh env rest room s b) {link : Val} (to : link.Holds im code a b.pc) {next : Next Sym}
    (h : s.back sh link = some next) : next.Covers (Describes im code a sh env rest room) (Ends a sh env rest room) b := by
  unfold Sym.back at h
  split at h
  · cases h
    exact ⟨_, .head _, { r with fn := to.1, pc := to.2 }⟩
  · split at h <;> cases h
    next ok =>
    have keeps (q : Nat) (lo : 19 ≤ q) (hi : q ≤ 29) : s.regs q = .init q :=
      of_decide_eq_true (List.all_eq_true.mp ok.2.1 q (List.mem_range'_1.mpr ⟨lo, by omega⟩))
    refine ⟨⟨?_, ?_, fun q lo hi => ?_, r.z⟩, r.trace, ok.2.2.2, (r.x 0).ret⟩
    · rwa [ok.1] at to
    · rw [r.sp, ok.2.2.1]; exact BitVec.sub_zero _
    · have := r.x q
      rwa [keeps q lo hi] at this

/-- Entering a symbol. -/
theorem Rel.to (r : Rel im code a sh env rest room s b) (load : Loaded im code) (frees : Frees im env)
    (ready : Ready a sh env rest room) (fits : room + env.room < 2 ^ 64) {name : String} (pc : b.pc = im.symbols name)
    {next : Next Sym} (h : s.to code sh name = some next) :
    Eventually (trans im) (next.Covers (Describes im code a sh env rest room) (Ends a sh env rest room)) b := by
  unfold Sym.to at h
  split at h
  · next zero =>
    obtain ⟨t, wipe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pcs, z, run, ret, mem⟩ := zero_bytes (im := im) (a := b) (by rw [pc, zero]; exact load.zero)
    exact eventually run ((r.wipe ready fits wipe ret mem).back (ret.pc ▸ r.x 30) h)
  split at h
  · next dealloc =>
    obtain ⟨t, free, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pcs, z, run, ret, r'⟩ := r.free ready frees fits (pc.trans (congrArg _ dealloc)) free
    exact eventually run (r'.back (ret.pc ▸ r.x 30) h)
  · obtain ⟨f, found, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have name' : f.name = name := by simpa using List.find?_some found
    exact .done _ ⟨_, .head _, { r with fn := List.mem_of_find?_eq_some found, pc := by rw [pc, ← name']; rfl }⟩

/-- One word that goes on to the next. -/
private theorem next {w : BitVec 32} {t : Sym} {c : Machine} (fetch : im.fetch b.pc = some w)
    (run : ArmPilot.step execute w b = some c) (d : Describes im code a sh env rest room t c) :
    Eventually (trans im) ((Next.go [t]).Covers (Describes im code a sh env rest room) (Ends a sh env rest room)) b :=
  .step _ (· = c) ⟨w, c, fetch, run, rfl⟩ fun _ e => .done _ ⟨t, .head _, e ▸ d⟩

/-- One that goes on as a test says. -/
private theorem forked {w : BitVec 32} (d : Describes im code a sh env rest room s b) (fetch : im.fetch b.pc = some w)
    {c : Cond} {z : Bool} (is : c.Is a.mem (a.x 0) z) {yes no : Nat}
    (run : ArmPilot.step execute w b = some { b with pc := wordPc (im.symbols s.fn.name) (if z then yes else no) }) :
    Eventually (trans im) ((s.fork c yes no).Covers (Describes im code a sh env rest room) (Ends a sh env rest room)) b := by
  obtain ⟨t, mem, trace⟩ := d.trace.fork is
  exact .step _ (· = _) ⟨w, _, fetch, run, rfl⟩ fun _ e => .done _ ⟨_, List.mem_map_of_mem mem, e ▸ { d with trace, pc := rfl }⟩

private theorem back7 : ∀ off : BitVec 7, off.msb = true → off.signExtend 64 <<< 3 = -BitVec.ofNat 64 (8 * (128 - off.toNat)) := by
  decide +kernel

private theorem up7 : ∀ off : BitVec 7, off.msb = false → off.signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * off.toNat) := by
  decide +kernel

private theorem up12 (imm : BitVec 12) (k : Nat) (h : k ≤ 3) : imm.setWidth 64 <<< k = BitVec.ofNat 64 (2 ^ k * imm.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := imm.isLt
  have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) h
  have : imm.toNat * 2 ^ k < 2 ^ 12 * 2 ^ 3 := Nat.mul_lt_mul_of_lt_of_le ‹_› this (by decide)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega), Nat.mul_comm]

private theorem offsets {n : Nat} (p : Addr) (off : Nat) (imm : BitVec n) :
    p + BitVec.ofNat 64 off + imm.setWidth 64 = p + BitVec.ofNat 64 (off + imm.toNat) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]

theorem wordPc_add (p : Addr) (i : Nat) : ∀ k, wordPc p i + BitVec.ofNat 64 (4 * k) = wordPc p (i + k)
  | 0 => BitVec.add_zero _
  | k + 1 => by
    change _ = wordPc p (i + k) + 4
    rw [← wordPc_add p i k, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

/-- A branch forward by `off` words. -/
private theorem forward {n : Nat} (off : BitVec n) (pos : off.msb = false) (p : Addr) (i : Nat) :
    wordPc p i + (off ++ 0#2).signExtend 64 = wordPc p (i + off.toNat) := by
  have pos : (off ++ 0#2).msb = false := by simp [BitVec.msb_append, pos]
  have field : (off ++ 0#2).setWidth 64 = BitVec.ofNat 64 (4 * off.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false pos, field, wordPc_add]

/-- One backward, by as many as `off` is below zero. -/
private theorem backward {n : Nat} (small : n ≤ 62) (off : BitVec n) (neg : off.msb = true) (p : Addr) (i : Nat)
    (le : 2 ^ n ≤ i + off.toNat) : wordPc p i + (off ++ 0#2).signExtend 64 = wordPc p (i + off.toNat - 2 ^ n) := by
  have pos : n ≠ 0 := by
    rintro rfl
    rw [BitVec.eq_nil off] at neg
    cases neg
  have neg : (off ++ 0#2).msb = true := by simp [BitVec.msb_append, neg, pos]
  have lt := off.isLt
  have bound : 2 ^ (n + 2) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have four : 2 ^ (n + 2) = 2 ^ n * 4 := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have field : BitVec.ofNat 64 (4 * (2 ^ n - off.toNat)) + (off ++ 0#2).signExtend 64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have val : (off ++ 0#2).toNat = off.toNat * 4 := by simp [BitVec.toNat_append, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_add, BitVec.toNat_signExtend, neg, BitVec.toNat_setWidth, val, BitVec.toNat_ofNat, ↓reduceIte]
    omega
  rw [← show i + off.toNat - 2 ^ n + (2 ^ n - off.toNat) = i by omega, ← wordPc_add, BitVec.add_assoc,
    show i + off.toNat - 2 ^ n + (2 ^ n - off.toNat) + off.toNat - 2 ^ n = i + off.toNat - 2 ^ n by omega, field, BitVec.add_zero]

theorem sound (load : Loaded im code) (frees : Frees im env) (ready : Ready a sh env rest room)
    (statics : Statics im code a sh env rest room) (fits : room + env.room < 2 ^ 64) :
    Sound (trans im) (step code sh room) (Describes im code a sh env rest room) (Ends a sh env rest room) := by
  intro s b nx d e
  have link := load.funs _ d.fn
  have r := d.toRel
  have deep (even : s.depth % 2 ≠ 1) (some : 1 ≤ s.depth ∨ 0 < room) : b.sp.toNat % 16 = 0 := by
    have := ready.aligned (.inl (by have := r.depth; omega))
    have := a.sp.isLt
    rw [r.sp, slot, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have pc4 : b.pc + 4 = wordPc (im.symbols s.fn.name) (s.at' + 1) := by rw [d.pc]; rfl
  have branch {n : Nat} {off : BitVec n} {to : Nat} (small : n ≤ 62) (h : s.target off = some to) :
      b.pc + (off ++ 0#2).signExtend 64 = wordPc (im.symbols s.fn.name) to := by
    rw [d.pc]
    unfold Sym.target at h
    split at h
    · next pos => cases h; exact forward _ pos _ _
    split at h
    · cases h
    · next pos le => cases h; exact backward small _ (Bool.not_eq_false _ ▸ pos) _ _ (Nat.not_lt.mp le)
  unfold step at e
  dsimp only at e
  split at e <;> try contradiction
  · next w here =>
    have fetch : im.fetch b.pc = some (.ofNat 32 w) := by rw [d.pc]; exact link.plain _ _ here
    split at e <;> try contradiction
    · -- movz
      next dd imm dec =>
      split at e <;> cases e
      next nz => exact next fetch (step_movz dec nz b) { r with fn := d.fn, pc := pc4, x := r.set _ rfl }
    · -- mov
      next dd m dec =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      exact next fetch (step_mov dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ (r.x _) }
    · -- add
      next dd n imm dec =>
      split at e <;> cases e
      next nz =>
      refine next fetch (step_add dec nz b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      split
      · next c off place =>
        split at place <;> try contradiction
        next ne =>
        rw [ite_eq_right ne, (r.x _).place place]
        exact offsets _ _ _
      · trivial
    · -- add, of a shifted immediate
      next dd n imm dec =>
      split at e <;> try contradiction
      next c off place =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      refine next fetch (step_addHigh dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      rw [(r.x _).place place]
      exact offsets _ _ _
    · -- add, of registers
      next dd n m dec =>
      split at e <;> try contradiction
      next c off k place held =>
      split at e <;> cases e
      next ok =>
      simp only [not_or] at ok
      have is := r.x m.toNat
      rw [held] at is
      refine next fetch (step_addReg dec ok.1 ok.2.1 ok.2.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      rw [(r.x _).place place, show b.x m.toNat = k from is]
      refine Eq.trans ?_ (offsets _ _ k)
      rw [BitVec.setWidth_eq]
    · -- lsl
      next dd n dec =>
      split at e <;> try contradiction
      next c held =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      have is := r.x n.toNat
      rw [held] at is
      refine next fetch (step_lsl dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      exact congrArg (fun y : BitVec 64 => y <<< 10) ((show b.x n.toNat = _ from is).trans (BitVec.add_zero _))
    · -- stp, before indexing
      next t u off dec =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_false, Nat.not_lt] at ok
      obtain ⟨nt, nu, neg, two, even, deep'⟩ := ok
      have al := deep even (.inr (by omega))
      have at' : b.sp + off.signExtend 64 <<< 3 = slot a (s.depth + (128 - off.toNat)) := by
        rw [back7 _ neg, r.sp, slot_down]
      have up : slot a (s.depth + (128 - off.toNat)) + 8 = slot a (s.depth + (128 - off.toNat) - 1) :=
        slot_up a (k := 1) (by omega)
      have store := (r.store ready fits (n := s.depth + (128 - off.toNat)) ⟨by omega, deep'⟩ (r.x t.toNat)).store ready fits
        (n := s.depth + (128 - off.toNat) - 1) ⟨by omega, by omega⟩ (r.x u.toNat)
      refine next fetch (step_stp dec nt nu al at') ?_
      rw [up]
      exact { store with fn := d.fn, pc := pc4, sp := rfl, depth := deep' }
    · -- stp
      next t u off dec =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true, Nat.not_lt] at ok
      obtain ⟨nt, nu, pos, even, le⟩ := ok
      have dep := r.depth
      have at' : b.sp + off.signExtend 64 <<< 3 = slot a (s.depth - off.toNat) := by
        rw [up7 _ pos, r.sp, slot_up a (by omega)]
      have up : slot a (s.depth - off.toNat) + 8 = slot a (s.depth - off.toNat - 1) := slot_up a (k := 1) (by omega)
      have store := (r.store ready fits (n := s.depth - off.toNat) ⟨by omega, by omega⟩ (r.x t.toNat)).store ready fits
        (n := s.depth - off.toNat - 1) ⟨by omega, by omega⟩ (r.x u.toNat)
      refine next fetch (step_stpOff dec nt nu (deep even (.inl (by omega))) at') ?_
      rw [up]
      exact { store with fn := d.fn, pc := pc4 }
    · -- ldp, after indexing
      next t u off dec =>
      split at e <;> try contradiction
      next v v' hv hv' =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true, Nat.not_lt] at ok
      obtain ⟨nt, nu, ne, pos, even, two, le⟩ := ok
      have up : b.sp + 8 = slot a (s.depth - 1) := by rw [r.sp]; exact slot_up a (k := 1) (by omega)
      refine next fetch (step_ldp dec nt nu ne (deep even (.inl (by omega)))) ?_
      have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat (Mem.read b.mem b.sp 8))
        { r with x := r.set _ (by rw [r.sp]; exact (r.slots _ _ hv).2) } u.toNat (n := Mem.read b.mem (b.sp + 8) 8) (v := v')
        (by rw [up]; exact (r.slots _ _ hv').2)
      exact { r with
        fn := d.fn, pc := pc4, x
        sp := by change b.sp + _ = _; rw [up7 _ pos, r.sp, slot_up a le]
        depth := by have := r.depth; dsimp only; omega }
    · -- ldp
      next t n u off dec =>
      split at e
      · next sp =>
        subst sp
        split at e <;> try contradiction
        next v v' hv hv' =>
        split at e <;> cases e
        next ok =>
        simp only [not_or, Bool.not_eq_true, Nat.not_lt] at ok
        obtain ⟨nt, nu, ne, pos, even, le⟩ := ok
        have at' : b.sp + off.signExtend 64 <<< 3 = slot a (s.depth - off.toNat) := by
          rw [up7 _ pos, r.sp, slot_up a (by omega)]
        have up : slot a (s.depth - off.toNat) + 8 = slot a (s.depth - off.toNat - 1) := slot_up a (k := 1) (by omega)
        refine next fetch (step_ldpOff dec nt nu ne (deep even (.inl (by omega))) at') ?_
        have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat (Mem.read b.mem (slot a (s.depth - off.toNat)) 8))
          { r with x := r.set _ (r.slots _ _ hv).2 } u.toNat (n := Mem.read b.mem (slot a (s.depth - off.toNat) + 8) 8) (v := v')
          (by rw [up]; exact (r.slots _ _ hv').2)
        exact { r with fn := d.fn, pc := pc4, x }
      · next nn =>
        split at e <;> try contradiction
        next v v' hv hv' =>
        split at e <;> cases e
        next ok =>
        simp only [not_or, Bool.not_eq_true] at ok
        obtain ⟨nt, nu, ne, pos⟩ := ok
        have up : b.x n.toNat + BitVec.ofNat 64 (8 * off.toNat) + 8 = b.x n.toNat + BitVec.ofNat 64 (8 * off.toNat + 8) := by
          rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
        refine next fetch (step_ldpReg dec nt nu nn ne (congrArg _ (up7 _ pos))) ?_
        have x := Rel.set (s := s.set t.toNat v)
          (b := b.writeX t.toNat (Mem.read b.mem (b.x n.toNat + BitVec.ofNat 64 (8 * off.toNat)) 8))
          { r with x := r.set _ ((r.load ready (r.x _) hv).1 rfl) } u.toNat
          (n := Mem.read b.mem (b.x n.toNat + BitVec.ofNat 64 (8 * off.toNat) + 8) 8) (v := v')
          (by rw [up]; exact (r.load ready (r.x _) hv').1 rfl)
        exact { r with fn := d.fn, pc := pc4, x }
    · -- str
      next t n imm dec =>
      split at e
      · next sp =>
        subst sp
        split at e <;> cases e
        next ok =>
        simp only [not_or, Nat.not_le] at ok
        have at' : b.sp + imm.setWidth 64 <<< 3 = slot a (s.depth - imm.toNat) := by
          rw [up12 _ 3 (by decide), r.sp]; exact slot_up a (by omega)
        have dep := r.depth
        have store := r.store ready fits (n := s.depth - imm.toNat) ⟨by omega, by omega⟩ (r.x t.toNat)
        exact next fetch (step_str dec ok.1 (deep ok.2.1 (.inl (by omega))) at') { store with fn := d.fn, pc := pc4 }
      · next nn =>
        split at e <;> try contradiction
        next z =>
        subst z
        obtain ⟨t, clean, e⟩ := Option.bind_eq_some_iff.mp e
        cases e
        obtain ⟨fn, at', r'⟩ := r.clean ready fits (r.x _) clean
        refine next fetch (step_strz dec nn b) ?_
        rw [up12 _ 3 (by decide)]
        exact { r' with fn := fn ▸ d.fn, pc := by rw [fn, at']; exact pc4 }
    · -- str, of a word
      next n imm dec =>
      split at e <;> try contradiction
      next nn =>
      obtain ⟨t, clean, e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      obtain ⟨fn, at', r'⟩ := r.clean ready fits (r.x _) clean
      refine next fetch (step_strzW dec nn b) ?_
      rw [up12 _ 2 (by decide)]
      exact { r' with fn := fn ▸ d.fn, pc := by rw [fn, at']; exact pc4 }
    · -- ldr
      next t n imm dec =>
      split at e
      · next sp =>
        subst sp
        split at e <;> try contradiction
        next v hv =>
        split at e <;> cases e
        next ok =>
        simp only [not_or, Nat.not_le] at ok
        have at' : b.sp + imm.setWidth 64 <<< 3 = slot a (s.depth - imm.toNat) := by
          rw [up12 _ 3 (by decide), r.sp]; exact slot_up a (by omega)
        exact next fetch (step_ldr dec ok.1 (deep ok.2.1 (.inl (by omega))) at')
          { r with fn := d.fn, pc := pc4, x := r.set _ (r.slots _ _ hv).2 }
      · next nn =>
        split at e <;> try contradiction
        next v hv =>
        split at e <;> cases e
        next nt =>
        refine next fetch (step_ldrOff dec nt nn b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
        rw [up12 _ 3 (by decide)]
        exact (r.load ready (r.x _) hv).1 rfl
    · -- ldr, then add
      next t n imm dec =>
      split at e <;> try contradiction
      next c off v place held =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true] at ok
      obtain ⟨nt, nn, ne, pos⟩ := ok
      have quad := (r.load ready (r.x _) held).1 rfl
      refine next fetch (step_ldrPost dec nt nn ne b) ?_
      have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat (Mem.read b.mem (b.x n.toNat) 8))
        { r with x := r.set _ (by rwa [show b.x n.toNat + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at quad) }
        n.toNat (n := b.x n.toNat + imm.signExtend 64) (v := .ptr c (off + imm.toNat)) (by
          rw [(r.x _).place place, BitVec.signExtend_eq_setWidth_of_msb_false pos]
          exact offsets _ _ _)
      exact { r with fn := d.fn, pc := pc4, x }
    · -- ldrb, then add
      next t n imm dec =>
      split at e <;> try contradiction
      next c off v place held =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true] at ok
      obtain ⟨nt, nn, ne, pos⟩ := ok
      have byte := (r.load ready (r.x _) held).2 rfl
      refine next fetch (step_ldrb dec nt nn ne b) ?_
      have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat ((b.mem (b.x n.toNat)).setWidth 64))
        { r with x := r.set _ (by rwa [show b.x n.toNat + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at byte) }
        n.toNat (n := b.x n.toNat + imm.signExtend 64) (v := .ptr c (off + imm.toNat)) (by
          rw [(r.x _).place place, BitVec.signExtend_eq_setWidth_of_msb_false pos]
          exact offsets _ _ _)
      exact { r with fn := d.fn, pc := pc4, x }
    · -- ldrb
      next t n imm dec =>
      split at e <;> try contradiction
      next v held =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      have byte := (r.load ready (r.x _) held).2 rfl
      refine next fetch (step_ldrbOff dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      rwa [show BitVec.ofNat 64 imm.toNat = imm.setWidth 64 from BitVec.eq_of_toNat_eq (by simp)] at byte
    · -- cmp
      next n imm dec =>
      split at e <;> try contradiction
      next c held =>
      split at e <;> cases e
      next nn =>
      refine next fetch (step_cmp dec nn b) { r with fn := d.fn, pc := pc4, flags := ?_ }
      rintro _ ⟨⟩
      exact (r.x n.toNat).flags (by decide) held
    · -- cmp, of a quadword
      next n imm dec =>
      split at e <;> try contradiction
      next c held =>
      split at e <;> cases e
      next nn =>
      refine next fetch (step_cmpX dec nn b) { r with fn := d.fn, pc := pc4, flags := ?_ }
      rintro _ ⟨⟩
      have is := (r.x n.toNat).flags (by decide) held
      rwa [BitVec.setWidth_eq] at is
    · -- csel
      next dd n dec =>
      split at e <;> try contradiction
      next c flags =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      obtain ⟨f, known, on⟩ := Option.bind_eq_some_iff.mp flags
      obtain ⟨t, mem, trace⟩ := r.trace.fork ((r.flags _ known).on on)
      refine .step _ _ ⟨_, _, fetch, step_csel dec ok.1 ok.2 b, rfl⟩ ?_
      rintro _ rfl
      refine .done _ ⟨_, List.mem_map_of_mem mem, { r with fn := d.fn, pc := pc4, trace, x := r.set _ ?_ }⟩
      dsimp only
      split
      · exact r.x _
      · rfl
    · -- csel, of known flags
      next dd n c m _ dec =>
      split at e <;> try contradiction
      next z flags =>
      split at e <;> cases e
      next ok =>
      simp only [not_or] at ok
      obtain ⟨f, known, on⟩ := Option.bind_eq_some_iff.mp flags
      have is : z = holds c b.nzcv := (r.flags _ known).on on
      subst is
      refine next fetch (step_cselReg dec ok.1 ok.2.1 ok.2.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      split <;> exact r.x _
    · -- csinc, of known flags
      next dd n c m dec =>
      split at e <;> try contradiction
      next z base off flags place =>
      split at e <;> cases e
      next ok =>
      simp only [not_or] at ok
      obtain ⟨f, known, on⟩ := Option.bind_eq_some_iff.mp flags
      have is : z = holds c b.nzcv := (r.flags _ known).on on
      subst is
      refine next fetch (step_csinc dec ok.1 ok.2.1 ok.2.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      split
      · exact r.x _
      · rw [(r.x _).place place]
        exact offsets _ _ (1 : BitVec 12)
    · -- cbz, of a word
      next t off dec =>
      split at e <;> try contradiction
      next n to held at' =>
      split at e <;> cases e
      next ok =>
      have is := r.x t.toNat
      rw [held] at is
      refine forked d fetch (c := .known (n.setWidth 32 == 0)) rfl ((step_cbz dec ok b).trans ?_)
      rw [show b.x t.toNat = n from is]
      by_cases z : n.setWidth 32 = 0
      · simp only [z, beq_self_eq_true, ↓reduceIte, branch (by decide) at']
      · simp only [z, beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, pc4]
    · -- cbz
      next t off dec =>
      split at e <;> try contradiction
      next c to held at' =>
      split at e <;> cases e
      next ok =>
      refine forked d fetch ((r.x _).zero held) ((step_cbzX dec ok b).trans ?_)
      by_cases z : b.x t.toNat = 0
      · simp only [z, beq_self_eq_true, ↓reduceIte, branch (by decide) at']
      · simp only [z, beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, pc4]
    · -- cbnz
      next t off dec =>
      split at e <;> try contradiction
      next c to held at' =>
      split at e <;> cases e
      next ok =>
      refine forked d fetch ((r.x _).zero held) ((step_cbnzX dec ok b).trans ?_)
      by_cases z : b.x t.toNat = 0
      · simp only [z, beq_self_eq_true, ↓reduceIte, pc4]
      · simp only [z, beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, branch (by decide) at']
    · -- tbz
      next t off bit dec =>
      split at e <;> try contradiction
      next c to held at' =>
      split at e <;> cases e
      next ok =>
      refine forked d fetch ((r.x _).clear held) ((step_tbz dec ok b).trans ?_)
      by_cases z : ((b.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0
      · simp only [z, beq_self_eq_true, ↓reduceIte, branch (by decide) at']
      · simp only [z, beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, pc4]
    · -- tbnz
      next t off bit dec =>
      split at e <;> try contradiction
      next c to held at' =>
      split at e <;> cases e
      next ok =>
      refine forked d fetch ((r.x _).clear held) ((step_tbnz dec ok b).trans ?_)
      by_cases z : ((b.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0
      · simp only [z, beq_self_eq_true, ↓reduceIte, pc4]
      · simp only [z, beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, branch (by decide) at']
    · -- b.cond
      next c off dec =>
      split at e <;> try contradiction
      next q to flags at' =>
      cases e
      obtain ⟨f, known, on⟩ := Option.bind_eq_some_iff.mp flags
      have is := (r.flags _ known).on on
      refine forked d fetch is ((step_bcond dec b).trans ?_)
      cases z : holds c b.nzcv with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, pc4]
      | true => simp only [↓reduceIte, branch (by decide) at']
    · -- b
      next off dec =>
      obtain ⟨to, at', e⟩ := Option.map_eq_some_iff.mp e
      cases e
      exact next fetch (step_jump dec b) { r with fn := d.fn, pc := branch (by decide) at' }
    · -- ret
      next dec =>
      refine .step _ _ ⟨_, _, fetch, step_ret dec b, rfl⟩ ?_
      rintro _ rfl
      exact .done _ (Rel.back (b := { b with pc := b.x 30 }) { r with } (r.x 30) e)
  · next w rel here =>
    split at e
    · next h =>
      obtain ⟨rfl, eq⟩ := h
      obtain ⟨off, fetch, dest⟩ := link.jump _ _ (eq ▸ here)
      refine .step _ _ ⟨_, _, by rw [d.pc]; exact fetch, step_b off b, rfl⟩ ?_
      rintro _ rfl
      exact Rel.to (b := { b with pc := b.pc + (off ++ 0#2).signExtend 64 }) { r with } load frees ready fits
        (by rw [← dest, ← d.pc]) e
    split at e
    · next h =>
      obtain ⟨rfl, eq⟩ := h
      obtain ⟨off, fetch, dest⟩ := link.call _ _ (eq ▸ here)
      refine .step _ _ ⟨_, _, by rw [d.pc]; exact fetch, step_bl off b, rfl⟩ ?_
      rintro _ rfl
      exact Rel.to (b := { b.writeX 30 (b.pc + 4) with pc := b.pc + (off ++ 0#2).signExtend 64 })
        { r with x := r.set 30 (v := .link s.fn (s.at' + 1)) ⟨d.fn, pc4⟩ } load frees ready fits (by rw [← dest, ← d.pc]) e
    split at e <;> try contradiction
    next jumps =>
    split at e <;> try contradiction
    next k held =>
    obtain ⟨t, entry, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    simp only [Fun.switches, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.zipIdx_cons, List.zipIdx_nil,
      List.all_cons, List.all_nil, Bool.and_true, Nat.zero_add, Nat.add_zero] at jumps
    obtain ⟨address, w2, w3, w4, w5⟩ := jumps
    obtain ⟨w, w', words, hi, lo⟩ := link.address _ _ _ address
    have at' (k : Nat) : b.pc + BitVec.ofNat 64 (4 * k) = wordPc (im.symbols s.fn.name) (s.at' + k) := by
      rw [d.pc, wordPc_add]
    have fetch (k : Nat) (w : Nat) (h : site s.fn.object (s.at' + k) = some (w, none)) :
        im.fetch (b.pc + BitVec.ofNat 64 (4 * k)) = some (.ofNat 32 w) := by rw [at']; exact link.plain _ _ h
    have index := r.x 8
    rw [held] at index
    obtain ⟨byte, small, fixed⟩ := statics.jumps _ d.fn _ _ entry
    refine eventually_weaken _ _ _ _ ?_ (switch (by rw [d.pc]; exact words) (by rw [d.pc]; exact hi) (by rw [pc4]; exact lo)
      (fetch 2 _ w2) (fetch 3 _ w3) (fetch 4 _ w4) (fetch 5 _ w5))
    rintro z ⟨pc, x, sp, v, mem⟩
    refine ⟨_, .head _, {
      fn := d.fn
      pc := ?_
      x := fun q => ?_
      sp := sp.trans r.sp
      depth := r.depth
      z := fun q lo hi => v ▸ r.z q lo hi
      slots := mem ▸ r.slots
      trace := mem ▸ r.trace
      flags := nofun }⟩
    · simp only [Sym.set]
      split
      · trivial
      split
      · trivial
      split
      · trivial
      next h11 h10 h9 => rw [x q h9 h10 h11]; exact r.x q
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at byte fixed
      rw [pc, show b.x 8 = k from index, r.trace.fixed fixed, byte, ← wordPc_add]
      refine congr (congrArg HAdd.hAdd (at' 6)) (BitVec.eq_of_toNat_eq ?_)
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega

/-- A function's entry is where its first path starts. -/
theorem Describes.start (ready : Ready a sh env rest room) {f : Fun} (hf : f ∈ code) (pc : a.pc = im.symbols f.name) :
    Describes im code a sh env rest room { fn := f } a where
  fn := hf
  pc := pc
  x _ := rfl
  sp := (BitVec.sub_zero _).symm
  depth := Nat.zero_le _
  z _ _ _ := rfl
  slots := nofun
  trace := .entry ready.owns
  flags := nofun

/-- What a drop leaves at `z`, called at `a` on the value that `x0` points to:
it returned to its caller as the AAPCS64 says, no block the value owned is
still live, and all memory but those blocks, the drop's stack and the
allocator's own is unchanged but for the `n` bytes at `q`, which are zero. -/
structure Dropped (a : Machine) (sh : Shape) (env : Env) (rest : Cell → Prop) (room : Nat) (q : Addr) (n : Nat) (z : Machine) : Prop where
  returned : Returned a z
  freed : env.heap.live z.mem rest
  mem : ∀ x, ¬ Below a.sp (room + env.room) x → env.heap.Spares rest x →
    (∀ b, sh.Has a.mem (a.x 0) b → ¬ (b.cell a.mem (a.x 0)).Has x) → z.mem x = Rind.Zero.wipe a.mem q n x

/-- From its entry in a loaded image, a function drops its value if its paths
are a certificate's, each of whose writes to the value come to that wipe. -/
theorem wipes (load : Loaded im code) (frees : Frees im env) {f : Fun} (hf : f ∈ code) {fuel : Nat} {paths : List (List Effect)}
    {q : Addr} {n : Nat} (covers : ∀ es ∈ paths, run (fun _ _ => 0) (a.x 0) a.mem es = Rind.Zero.wipe a.mem q n)
    (does : (explore (step code sh room) fuel { fn := f }).any (found paths) = true)
    (fits : room + env.room < 2 ^ 64) (ready : Ready a sh env rest room) (statics : Statics im code a sh env rest room)
    (pc : a.pc = im.symbols f.name) : ∃ pcs z, im.Runs a pcs z ∧ Dropped a sh env rest room q n z := by
  obtain ⟨pcs, z, path, e, mem, ends⟩ := runs ((sound load frees ready statics fits).wipes does (.start ready hf pc))
  obtain ⟨freed, mem⟩ := ends.trace.covered ends.done (covers _ mem)
  exact ⟨pcs, z, path, ends.returned, freed, mem⟩

/-- From its entry in a loaded image, an accessor whose paths find the variant
`v` returns to its caller with the address of `v`'s payload if the value is of
that variant, or null if not, and all memory unchanged. -/
theorem finds_at (load : Loaded im code) (plain : ∀ f ∈ code, f.table = []) {f : Fun} (hf : f ∈ code) {fuel : Nat} {e : Enum} {v : Variant} (size : e.size < 2 ^ 64)
    (valid : e.Valid a.mem (a.x 0)) (found : (explore (step code e.any 0) fuel { fn := f }).any (v.found e) = true) (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  have ready := Ready.leaf size valid
  obtain ⟨pcs, z, path, all, ok, d, mem, ends⟩ :=
    runs ((sound load .none ready (.none plain) (by decide)).finds found (.start ready hf pc))
  obtain ⟨none, is⟩ := Variant.found_payload ok mem valid ends.trace.facts ends.ret
  refine ⟨pcs, z, path, ends.returned, funext fun x => (ends.trace.mem x (Nat.not_lt_zero _) nofun).trans ?_, is⟩
  rw [none]
  rfl

end Rind.Drop.AArch64
