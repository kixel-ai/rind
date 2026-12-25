module
public import Trial.Uncalled
public import ArmPilot.EL0
public import Std.Data.HashMap
@[expose] public section

/-! Runnable external functions for the random comparisons. They keep the bytes written over a fixed
pseudo-random background, and a log of data addresses. Each does what `ArmPilot/EL0.lean` says of it,
and also Sail's own asserts on sizes, which `EL0.lean` leaves out. -/

namespace Trial
open Armv9 Sail

structure Kept where
  mem : Std.HashMap Nat (BitVec 8) := ∅
  log : Array (BitVec 64) := #[]
instance : Sail.Outside where State := Kept
abbrev Whole := Sail.SequentialState RegisterType Sail.anyChoices

def background (a : BitVec 64) : BitVec 8 := (a * 0x9E3779B97F4A7C15#64 >>> 56).setWidth 8
def byte (σ : Whole) (a : BitVec 64) : BitVec 8 :=
  (σ.outside.mem.get? a.toNat).getD (background a)

def check (p : Bool) (s : String) : SailM Unit := PreSail.sail_assert p s

def readBytes (a : BitVec 64) : (n : Nat) → SailM (BitVec (n * 8))
  | 0 => pure 0
  | n + 1 => do
    let lo : BitVec 8 := byte (← MonadState.get) a
    let hi ← readBytes (a + 1) n
    pure ((hi ++ lo).cast (by omega))
def writeBytes (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : SailM Unit :=
  modify fun σ => { σ with outside.mem := (List.range n).foldl (fun m i =>
    m.insert (a + BitVec.ofNat 64 i).toNat (v.extractLsb' (8 * i) 8)) σ.outside.mem }
def log (a : BitVec 64) : SailM Unit := modify fun σ => { σ with outside.log := σ.outside.log.push a }

def readMem (a : BitVec 64) (n : Nat) : SailM (BitVec (n * 8)) := do
  check (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) "Mem_read size"
  log a; readBytes a n
def writeMem (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : SailM Unit := do
  check (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) "Mem_set size"
  log a; writeBytes a n v

@[instance_reducible] def hooks : Hooks where
  toUncalled := refused
  Mem_read a n _ := readMem a n
  Mem_set a n _ v := writeMem a n v
  Mem_read__1 a n _ pair := do
    if pair then
      check (n == 8 || n == 16) "pair size"
      let lo ← readMem a (n / 2)
      let hi ← readMem (a + BitVec.ofNat 64 (n / 2)) (n / 2)
      pure ((hi ++ lo).setWidth (n * 8))
    else readMem a n
  Mem_set__1 a n _ pair v := do
    if pair then
      check (n == 8 || n == 16) "pair size"
      writeMem a (n / 2) (v.setWidth _)
      writeMem (a + BitVec.ofNat 64 (n / 2)) (n / 2) ((v >>> (n / 2 * 8)).setWidth _)
    else writeMem a n v
  NewAccDesc t := pure { (default : AccessDescriptor) with acctype := t }
  BRBEBranch _ _ _ := pure ()
  SPEBranch _ _ _ _ := pure ()

end Trial
