module
@[expose] public section

/-!
The EL0 interface to the Sail slice. Instruction fetch and data accesses
succeed in ordinary, flat, little-endian memory. No asynchronous events,
translation, tag checks, debug or profiling. FP, AdvSIMD, AES, PMULL, SHA1, SHA256, SHA512, SHA3 and SVE2
are enabled, SM = A = E0E = 0, SA0 = 1. No VG definitions enter this module.
-/

namespace ArmPilot

/-- The five widths of sail-arm's `is_VL` (DDI 0487J.a A1.4). -/
inductive VL | b128 | b256 | b512 | b1024 | b2048
  deriving DecidableEq

def VL.bits : VL → Nat
  | .b128 => 128
  | .b256 => 256
  | .b512 => 512
  | .b1024 => 1024
  | .b2048 => 2048

/-- Architectural state in the projection, with an ordered log of data accesses. -/
structure Machine where
  x : Nat → BitVec 64
  sp : BitVec 64
  pc : BitVec 64
  nzcv : BitVec 4
  dit : Bool
  vl : VL
  z : Nat → BitVec 2048
  mem : BitVec 64 → BitVec 8
  trace : List (BitVec 64) := []

def Machine.writeX (s : Machine) (d : Nat) (v : BitVec 64) : Machine :=
  { s with x := fun i => if i = d then v else s.x i }

def Machine.writeZ (s : Machine) (d : Nat) (v : BitVec 2048) : Machine :=
  { s with z := fun i => if i = d then v else s.z i }

/-- Little-endian bytes in ascending address order. -/
def readLE (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : (n : Nat) → BitVec (8*n)
  | 0 => 0#0
  | n+1 => readLE mem (a+1) n ++ mem a

/-- EL0 implementations of the external hooks in the snapshot. A failed
guard (including unsupported paths outside the slice) stops execution. -/
abbrev SailM := StateT Machine Option

def reject {α} : SailM α := fun _ => none
-- Index 31 is XZR at these hooks. SP uses separate accessors.
def X_read (r n : Nat) : SailM (BitVec n) :=
  if r == 31 then pure 0 else fun s => some ((s.x r).setWidth n, s)
def X_set (r n : Nat) (v : BitVec n) : SailM Unit :=
  if r == 31 then pure () else fun s => some ((), s.writeX r (v.setWidth 64))
def CheckSPAlignment (_ : Unit) : SailM Unit := fun s =>
  if s.sp.toNat % 16 = 0 then some ((), s) else none
def SP_read (_ : Unit) : SailM (BitVec 64) := fun s => some (s.sp, s)
def SP_set (sp : BitVec 64) : SailM Unit := fun s => some ((), { s with sp })
def setFlags (nzcv : BitVec 4) : SailM Unit := fun s => some ((), { s with nzcv })
def V_read (r n : Nat) : SailM (BitVec n) := fun s => some ((s.z r).setWidth n, s)
def V_set (r n : Nat) (v : BitVec n) : SailM Unit := fun s => some ((), s.writeZ r (v.setWidth 2048))
def CurrentVL_read (_ : Unit) : SailM Nat := fun s => some (s.vl.bits, s)
def Mem_read (a : BitVec 64) (n : Nat) : SailM (BitVec (8*n)) := fun s =>
  some (readLE s.mem a n, { s with trace := s.trace ++ [a] })
def Mem_set (a : BitVec 64) (n : Nat) (v : BitVec (8*n)) : SailM Unit := fun s =>
  some ((), { s with trace := s.trace ++ [a], mem := fun p =>
    let i := (p - a).toNat
    if i < n then v.extractLsb' (8*i) 8 else s.mem p })

inductive BranchType | BranchType_DIR | BranchType_DIRCALL | BranchType_INDIR | BranchType_INDCALL
  | BranchType_RET deriving BEq

def PC_read (_ : Unit) : SailM (BitVec 64) := fun s => some (s.pc, s)
def BranchTo (pc : BitVec 64) (_ : BranchType) (_ : Bool) : SailM Unit := fun s =>
  some ((), { s with pc })
def BranchNotTaken (_ : BranchType) (_ : Bool) : SailM Unit := fun s =>
  some ((), { s with pc := s.pc + 4 })

/-- Pack the inclusive range [0, last] of a Sail loop writing disjoint lanes. -/
def lanes {w : Nat} (f : Nat → BitVec w) : (last : Nat) → BitVec (w * (last+1))
  | 0 => (f 0).cast (by simp)
  | n+1 => (f (n+1) ++ lanes f n).cast (by rw [Nat.mul_succ w (n+1), Nat.add_comm])

end ArmPilot
