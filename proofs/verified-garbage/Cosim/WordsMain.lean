import Cosim.VgLayout
import Cosim.ProgsAArch64
import RindIsa.Hex
import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.Readonly

/-! `vg-words` prints each registration and attached body once in
rind-asm's word/relocation format, plus the read-only table bytes. -/

open ArmPilot.Routine.Linked.Emission

open VG VG.AArch64 in
/-- Names reached by BLR, including the alternatives the printer omits. -/
def indirect : Prog isa → List String
  | .block _ => []
  | .seq a b | .ite _ a b => indirect a ++ indirect b
  | .loop b _ | .frame _ b _ | .call _ b => indirect b
  | .icall _ name body rest => name :: indirect body ++ indirect rest

open VG.Impl VG.Impl.MlKem.AArch64 in
/-- Constants supplied by the curve and ML-KEM contracts. Other table
loads carry their words in the instruction itself (printer.codeTables). -/
def vgConstants : List (String × List (BitVec 64)) :=
  Ecdsa.AArch64.p256.combConsts ++ Ecdsa.AArch64.p384.combConsts ++
  Ecdsa.Verify.AArch64.P256Joint.p256v.combConsts ++ Ecdsa.Verify.AArch64.P384Joint.consts ++
  [("VG_MLKEM_REJ_SHUFFLE", Rej8.tableWords),
   ("VG_MLKEM_GAMMA", Ntt16.Readonly.words 32 gammaTable),
   (Ntt16.Inverse.name, Ntt16.Inverse.words), (Ntt16.Forward.name, Ntt16.Forward.words)]

open VG VG.AArch64 in
/-- Check the addresses used to build each registration's dispatch slots
against its BLR alternatives before deduplicating shared bodies. -/
def main : IO UInt32 := do
  let mut bodies : List (String × Listing) := []
  let mut tables := vgConstants
  for (root, code) in Cosim.Progs.aarch64Routines do
    let mut loaded := []
    for (name, body) in (root, code) :: code.calls do
      let some image := listing body | throw (IO.userError s!"cannot encode {name}")
      for r in image.relocs do
        if r.type == "R_AARCH64_ADR_PREL_PG_HI21" && r.sym.startsWith "vg_" then
          loaded := r.sym :: loaded
      for (table, ws) in printer.codeTables body do
        match tables.lookup table with
        | some prev =>
          unless prev == ws do throw (IO.userError s!"conflicting VG table {table}")
        | none => tables := (table, ws) :: tables
      match bodies.lookup name with
      | some prev =>
        unless prev == image do throw (IO.userError s!"conflicting VG body {name}")
      | none =>
        bodies := (name, image) :: bodies
        IO.println s!"function {name}"
        for w in image.words do IO.println s!"insn {hex 8 w}"
        for r in image.relocs do
          unless r.addend == 0 do throw (IO.userError s!"nonzero addend in {name}")
          IO.println s!"reloc {r.off} {r.type} {r.sym}"
    let targets := (indirect code).eraseDups
    unless loaded.all targets.contains && targets.all loaded.contains do
      throw (IO.userError s!"{root}: address loads {loaded.eraseDups}, BLR targets {targets}")
    IO.println s!"root {root}"
  for (table, ws) in tables do IO.println s!"table {table} {leHex 8 ws}"
  return 0
