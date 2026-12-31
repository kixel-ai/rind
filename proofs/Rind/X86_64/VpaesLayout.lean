module
public import Rind.X86_64.VpaesScheduleLayout
@[expose] public section

namespace Rind.X86_64.Vpaes
open VG rind.vale

/-- The caller's claimed stack and non-stack write permissions. -/
structure Stack where
  sp : Addr
  size : Nat
  wr : List Region

def Stack.slot (p : Stack) : Region := ⟨p.sp - 8, 8⟩
def Stack.down (p : Stack) : Stack := ⟨p.sp - 8, p.size + 8, p.wr⟩
def Stack.writes (p : Stack) : List Region := ⟨p.sp, p.size⟩ :: p.wr

structure Stack.At (p : Stack) (s : State) : Prop where
  sp : s.vg.gpr .rsp = p.sp
  wr : s.vg.wr = p.writes

structure Stack.Ready (p : Stack) (s : State) : Prop extends p.At s where
  room : s.lo.toNat + 8 ≤ p.sp.toNat

/-- A word whose read permission is independent of a call's stack depth. -/
def Read (s : State) (a : Addr) (v : Quad32) : Prop :=
  InRegions s.vg.rd a 16 ∧ s.vg.mem.readW a 128 = v

/-- Aligned, read-only VPAES_CONSTS in the caller's memory. -/
def Tables (s : State) : Prop :=
  ∀ i < 52, let a := s.vg.syms constsName + shiftIndex i
            a.toNat % 16 = 0 ∧ Read s a (row i)

def Apart (base : Addr) (r : Region) : Prop :=
  ∀ i < 52, Region.Disjoint ⟨base + shiftIndex i, 16⟩ r

/-- State that a System V caller can rely on across any vpaes routine.
The stack pointer and write permissions are tracked separately by Stack.At. -/
def saved (s : State) : State :=
  { s with vg := { s.vg with
    gpr := fun r => match r with
      | .rbx => s.vg.gpr .rbx
      | .rbp => s.vg.gpr .rbp
      | .r12 => s.vg.gpr .r12
      | .r13 => s.vg.gpr .r13
      | .r14 => s.vg.gpr .r14
      | .r15 => s.vg.gpr .r15
      | _ => 0
    cf := none, zf := none, of := none, sf := none, xmm := fun _ => 0
    wr := [], mem := fun _ => 0, unknowns := fun _ => 0 } }

def bits (a : Algorithm) := BitVec.ofNat 32 (32 * nk a)

def Source (s : State) (dest : List Region) (addr : Addr) (v : Quad32) :=
  Read s addr v ∧ ∀ r ∈ dest, Region.Disjoint ⟨addr, 16⟩ r

structure Cipher where
  start : State
  stack : Stack
  alg : Algorithm
  key : List (BitVec 32)
  ptr : Addr

def Cipher.changes (c : Cipher) := c.stack.slot :: c.stack.wr
def Cipher.atKey (c : Cipher) (i : Nat) := c.ptr + shiftIndex i
def Cipher.keys (c : Cipher) (dec : Bool) := if dec then decKey c.alg c.key else encKey c.alg c.key

/-- The Rust caller lends a read-only schedule and the object containing VPAES_CONSTS. -/
structure Cipher.Valid (c : Cipher) (dec : Bool) : Prop where
  stack : c.stack.Ready c.start
  tables : Tables c.start
  apart : ∀ r ∈ c.changes, Apart (c.start.vg.syms constsName) r
  staticFits : (c.start.vg.syms constsName).toNat + 832 ≤ 2 ^ 64
  keyFits : c.ptr.toNat + 244 ≤ 2 ^ 64
  count : InRegions c.start.vg.rd (c.ptr + 240) 4
  rounds : c.start.vg.mem.readW (c.ptr + 240) 32 = BitVec.ofNat 32 (nr c.alg - 1)
  separate : ∀ r ∈ c.changes, Region.Disjoint ⟨c.ptr + 240, 4⟩ r
  keysAt : ∀ i ≤ nr c.alg, Source c.start c.changes (c.atKey i) (c.keys dec i)

structure Cipher.Block (c : Cipher) (dec : Bool) (v : Quad32) : Prop extends c.Valid dec where
  ptr : c.start.vg.gpr .rdx = c.ptr
  src : c.start.vg.load128 (c.start.vg.gpr .rdi) = some v
  dst : InRegions c.stack.wr (c.start.vg.gpr .rsi) 16

structure Mode extends Cipher where
  n : Nat
  input : Nat → Quad32
  iv : Quad32

def Mode.buf (m : Mode) (i : Nat) := m.start.vg.gpr .rdi + shiftIndex i
def Mode.ivPtr (m : Mode) := m.start.vg.gpr .r8

structure Mode.Valid (m : Mode) (dec : Bool) : Prop extends m.toCipher.Valid dec where
  inplace : m.start.vg.gpr .rsi = m.start.vg.gpr .rdi
  keyPtr : m.start.vg.gpr .rcx = m.ptr
  bound : 16 * m.n < 2 ^ 63
  read : ∀ i < m.n, m.start.vg.mem.readW (m.buf i) 128 = m.input i
  write : ∀ i < m.n, InRegions m.stack.wr (m.buf i) 16
  sep : ∀ i < m.n, Region.Disjoint ⟨m.buf i, 16⟩ m.stack.slot
  ivRead : m.start.vg.load128 m.ivPtr = some m.iv

structure Mode.CbcCall (b : Mode) (dec : Bool) : Prop extends mode : b.Valid dec where
  len : b.start.vg.gpr .rdx = BitVec.ofNat 64 (16*b.n)
  dir : (b.start.vg.gpr .r9).setWidth 32 = if dec then 0 else 1
  writeIV : InRegions b.stack.wr b.ivPtr 16
  apartIV : ∀ j < b.n, Region.Disjoint ⟨b.buf j, 16⟩ ⟨b.ivPtr, 16⟩

structure KeyCall where
  start : State
  stack : Stack
  alg : Algorithm
  key : List (BitVec 32)

def KeyCall.out (c : KeyCall) := c.start.vg.gpr .rdx
def KeyCall.array (c : KeyCall) : Region := ⟨c.out, 240⟩
def KeyCall.count (c : KeyCall) : Region := ⟨c.out + 240, 4⟩
def KeyCall.changes (c : KeyCall) := [c.count, c.stack.slot, c.stack.down.slot, c.array]

structure KeyCall.Layout (c : KeyCall) : Prop where
  stack : c.stack.At c.start
  room : c.start.lo.toNat + 16 ≤ c.stack.sp.toNat
  size : (c.start.vg.gpr .rsi).setWidth 32 = bits c.alg
  array : ∃ n, 240 ≤ n ∧ (⟨c.out, n⟩ : Region) ∈ c.stack.wr
  count : InRegions c.stack.wr (c.out + 240) 4
  sep : ∀ r ∈ [c.count, c.array], ∀ slot ∈ [c.stack.slot, c.stack.down.slot], r.Disjoint slot
  tables : Tables c.start
  apart : ∀ r ∈ c.changes, Apart (c.start.vg.syms constsName) r

end Rind.X86_64.Vpaes
