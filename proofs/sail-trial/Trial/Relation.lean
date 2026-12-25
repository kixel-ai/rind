module
public import Armv9.Decode
public import ArmPilot.Generated.Execute
@[expose] public section

/-! The claim, `OnSail`, and all it is made of: the relation between Sail's state and
`ArmPilot.Machine`, and what is assumed of the functions Sail's output leaves external. A reader needs
only this file and `ArmPilot/EL0.lean`. -/

set_option autoImplicit false

namespace Trial
open Armv9
variable {α β : Type}

abbrev State [Hooks] := Sail.SequentialState RegisterType Sail.anyChoices

/-- Asked in `σ`, `p` answers `a`. -/
def Answers [Hooks] (σ : State) (p : Armv9.SailM α) (a : α) : Prop := ∃ σ', p σ = .ok a σ'

/-- What whoever uses the theorems chooses. -/
class Cpu [Hooks] where
  /-- Addresses the process may load from, and store to, and where nobody else writes meanwhile. No two
  name the same byte, as two of the 2^64 may where the CPU ignores an address's top byte: one of them is
  left out. -/
  loads : BitVec 64 → Prop
  stores : BitVec 64 → Prop
  /-- `Holds s mem trace`: what the external functions keep, `s`, holds the bytes `mem` at those
  addresses, and they have been asked for data at the addresses `trace`, in this order. -/
  Holds : Sail.Outside.State → (BitVec 64 → BitVec 8) → List (BitVec 64) → Prop
  /-- The extensions that are there and that EL0 may use. -/
  has : Feature → Bool

/-- How much of a vector register instructions can see: the vector length, or 128 bits without SVE. -/
def seen [Hooks] [Cpu] (m : ArmPilot.Machine) : Nat := if Cpu.has .FEAT_SVE2 then m.vl.bits else 128

/-- Sail's state and the slice's agree. `taken` is whether this instruction has branched. -/
structure Related [Hooks] [Cpu] (σ : State) (m : ArmPilot.Machine) (taken : Bool := false) : Prop where
  memory : Cpu.Holds σ.outside m.mem m.trace
  x : ∀ i ≤ 30, Answers σ (Functions.get_R i) (m.x i)
  sp : σ.regs.get? .SP_EL0 = some m.sp
  pc : σ.regs.get? ._PC = some m.pc
  taken : σ.regs.get? .__BranchTaken = some taken
  /-- No instruction can read the bits past those `seen`. -/
  z : ∃ z, σ.regs.get? ._Z = some z ∧ ∀ i : Fin 32, z[i].setWidth (seen m) = (m.z i).setWidth (seen m)
  vl : Answers σ (Functions.CurrentVL_read ()) m.vl.bits
  /-- The flags and DIT. We run at EL0, in AArch64, and not in SME's streaming mode. -/
  pstate : ∃ p, σ.regs.get? .PSTATE = some p ∧ p.N ++ p.Z ++ p.C ++ p.V = m.nzcv ∧ p.DIT = .ofBool m.dit ∧
    p.EL = 0b00#2 ∧ p.nRW = 0#1 ∧ p.SM = 0#1
  /-- EL0 may use FP and AdvSIMD, its data is little-endian, and it uses no guarded control stack. -/
  fp : Answers σ (Functions.AArch64_IsFPEnabled 0b00#2) true
  little : Answers σ (Functions.BigEndian .AccessType_GPR) false
  unguarded : Answers σ (Functions.GCSPCREnabled 0b00#2) false
  extensions : ∀ f, Cpu.has f → Answers σ (Functions.IsFeatureImplemented f) true
  sve : Cpu.has .FEAT_SVE2 → Answers σ (Functions.IsSVEEnabled 0b00#2) true
  /-- Every register has a value, any at all where nothing above names it. -/
  full : ∀ r, ∃ v, σ.regs.get? r = some v

/-- Whenever the slice's `q` succeeds, Sail's `p` succeeds from every related state, with a
result related by `R` and a related final state. -/
def Refines [Hooks] [Cpu] (R : α → β → Prop) (p : Armv9.SailM α) (q : ArmPilot.SailM β) : Prop :=
  ∀ σ m b m', Related σ m → q m = some (b, m') → ∃ a σ', p σ = .ok a σ' ∧ R a b ∧ Related σ' m'

/-- `p` succeeds with a result that has `P`, and changes nothing `Related` can tell. -/
abbrev Reports [Hooks] [Cpu] (p : Armv9.SailM α) (P : α → Prop) : Prop := Refines (fun a _ => P a) p (pure ())

/-- The `n` bytes from `a` are in `S`. -/
def Within (S : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, S (a + .ofNat 64 i)

/-- The functions Sail's output leaves external. Where the process may load or store, that does not
fault, and does what `ArmPilot/EL0.lean` says, for the sizes Sail allows. Nothing is said of the rest. -/
class El0 [Hooks] extends Cpu where
  Mem_read {a d} {n : Nat} : n ∈ [1, 2, 4, 8, 16] → Within Cpu.loads a n → Refines (fun x y => x.setWidth (8 * n) = y)
    (Hooks.Mem_read a n d) (ArmPilot.Mem_read a n)
  Mem_set {a d} {n : Nat} {v} : n ∈ [1, 2, 4, 8, 16] → Within Cpu.stores a n →
    Refines Eq (Hooks.Mem_set a n d v) (ArmPilot.Mem_set a n (v.setWidth _))
  /-- A pair access is its low half, then its high half (no atomicity claim). -/
  Mem_read_pair {a d} {n : Nat} : n ∈ [4, 8] → Within Cpu.loads a (2 * n) → Refines
    (fun (x : BitVec (2 * n * 8)) y => x.setWidth (8 * n) = y.1 ∧ (x >>> (8 * n)).setWidth (8 * n) = y.2)
    (Hooks.Mem_read__1 a (2 * n) d true)
    (do pure (← ArmPilot.Mem_read a n, ← ArmPilot.Mem_read (a + .ofNat 64 n) n))
  Mem_set_pair {a d} {n : Nat} {v} : n ∈ [4, 8] → Within Cpu.stores a (2 * n) → Refines Eq (Hooks.Mem_set__1 a (2 * n) d true v)
    (do ArmPilot.Mem_set a n (v.setWidth _); ArmPilot.Mem_set (a + .ofNat 64 n) n ((v >>> (8 * n)).setWidth _))
  /-- What Arm's text notes of an access names its kind. The memory functions above ignore it. -/
  NewAccDesc {t} : Reports (Hooks.NewAccDesc t) (·.acctype = t)
  /-- Two records of branches, for a debugger and a profiler. -/
  BRBEBranch {b c t} : Reports (Hooks.BRBEBranch b c t) fun _ => True
  SPEBranch {n b c k} {t : BitVec n} : Reports (Hooks.SPEBranch t b c k) fun _ => True

/-- One instruction, as Sail's `fetch.sail` (`__InstructionExecute`) and `elfmain.sail` run it once
it is fetched, without their debug, exception and AArch32 parts. -/
def sailStep [Hooks] (pc : Int) (w : BitVec 32) : Armv9.SailM Unit := do
  writeReg .__BranchTaken false
  writeReg .SEE (-1)
  Functions.__DecodeA64 pc w
  if ← readReg .__BranchTaken then pure () else writeReg ._PC ((← readReg ._PC) + 4)

/-- `n` instructions, each the word `fetch` gives at the PC. The result is their addresses. -/
def sailRuns [Hooks] (fetch : BitVec 64 → Option (BitVec 32)) : Nat → Armv9.SailM (List (BitVec 64))
  | 0 => pure []
  | n + 1 => do
    let pc ← Functions.PC_read ()
    match fetch pc with
    | none => sailThrow (.Error_Undefined ())
    | some w => do
      sailStep pc.toNat w
      return pc :: (← sailRuns fetch n)

/-- The words that need an extension of A64 and AdvSIMD: those equal to the second under the first. -/
def extended : List (BitVec 32 × BitVec 32 × Feature) := [
  (0xffffcc00, 0x4e284800, .FEAT_AES),    -- AESE, AESD, AESMC, AESIMC
  (0xbfe0fc00, 0x0ee0e000, .FEAT_PMULL),  -- PMULL and PMULL2 on 64-bit elements
  (0xffe0cc00, 0x5e000000, .FEAT_SHA1),   -- SHA1C, SHA1P, SHA1M, SHA1SU0
  (0xffffec00, 0x5e280800, .FEAT_SHA1),   -- SHA1H, SHA1SU1
  (0xffe0cc00, 0x5e004000, .FEAT_SHA256), -- SHA256H, SHA256H2, SHA256SU1
  (0xfffffc00, 0x5e282800, .FEAT_SHA256), -- SHA256SU0
  (0xffe0f800, 0xce608000, .FEAT_SHA512), -- SHA512H, SHA512H2
  (0xffe0fc00, 0xce608800, .FEAT_SHA512), -- SHA512SU1
  (0xfffffc00, 0xcec08000, .FEAT_SHA512), -- SHA512SU0
  (0xffc08000, 0xce000000, .FEAT_SHA3),   -- EOR3, BCAX
  (0xffe0fc00, 0xce608c00, .FEAT_SHA3),   -- RAX1
  (0xffe00000, 0xce800000, .FEAT_SHA3),   -- XAR
  (0xff20fc00, 0x04203400, .FEAT_SVE2)]   -- XAR (SVE)

/-- The CPU has the extension this word needs, if any. -/
def Supported [Hooks] [Cpu] (w : BitVec 32) : Prop := ∀ e ∈ extended, w &&& e.1 = e.2.1 → Cpu.has e.2.2

/-- The claim about a run from `a` to `z` through `pcs` that loads only from `loads` and stores only to
`stores`: if all code and `z`'s PC lie below 2^55, the CPU has the extensions these instructions need,
and the process may use those addresses, Sail runs them from every state related to `a`, to one
related to `z`. Arm's model may drop the top byte of an address it branches to, but never below 2^55.

A proof chooses `pcs` and `z`, and must not be able to make a premise false by that:
`Trial/Model.lean`'s `pinned`. Whoever uses the claim must fix `loads` and `stores`, since a proof could
name addresses that no process may use. Some process may use these and no others, so a run that leaves
them has no proof: `stays`. -/
def OnSail (fetch : BitVec 64 → Option (BitVec 32)) (loads stores : BitVec 64 → Prop)
    (a : ArmPilot.Machine) (pcs : List (BitVec 64)) (z : ArmPilot.Machine) : Prop :=
  ∀ [Hooks] [El0], (∀ p w, fetch p = some w → p.toNat < 2 ^ 55) → z.pc.toNat < 2 ^ 55 →
    (∀ p ∈ pcs, ∀ w, fetch p = some w → Supported w) →
    (∀ p, loads p → Cpu.loads p) → (∀ p, stores p → Cpu.stores p) → ∀ (σ : State) t, Related σ a t →
      ∃ σ' t', sailRuns fetch pcs.length σ = .ok pcs σ' ∧ Related σ' z t'

end Trial
