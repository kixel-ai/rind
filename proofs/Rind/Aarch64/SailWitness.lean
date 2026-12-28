module
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.RindPlacement
@[expose] public section

/-! `SailRun` holds vacuously of a state that no loaded machine represents, so
a call rule over it needs one: an image of the code, and a machine in the state. -/

open VG ArmPilot ArmPilot.Routine rind.aarch64.asm

namespace ArmPilot.Routine

/-- The word a linker leaves at `q`. -/
def resolve (symbols : String → Addr) (q : Addr) : Nat × Option Rind.AArch64.Reloc → BitVec 32
  | (w, none) => .ofNat 32 w
  | (w, some r) =>
    let target := symbols r.sym + BitVec.ofNat 64 r.addend
    if r.type = "R_AARCH64_CALL26" then 0b100101#6 ++ ((target - q) >>> 2).setWidth 26
    else if r.type = "R_AARCH64_ADR_PREL_PG_HI21" then
      let field := (delta q target).setWidth 21
      .ofNat 32 w ||| (field.setWidth 32 <<< 29) ||| ((field.setWidth 32 >>> 2) <<< 5)
    else .ofNat 32 w ||| ((target.setWidth 12).setWidth 32 <<< 10)

theorem extend_eq {x : BitVec 64} {m : Nat} {y : BitVec m} (h : y.toInt = x.toInt) : y.signExtend 64 = x := by
  rw [BitVec.signExtend, h, BitVec.ofInt_toInt]

/-- ADRP reaches the whole 4 GiB at address 0 from its low half. -/
theorem delta_reach {pc p : Addr} (hpc : pc.toNat < 2 ^ 31) (hp : p.toNat < 2 ^ 32) :
    ((delta pc p).setWidth 21).signExtend 64 = delta pc p := by
  apply extend_eq
  generalize e : delta pc p = z
  have hz : z.toNat < 2 ^ 20 ∨ 2 ^ 64 - 2 ^ 20 ≤ z.toNat := by
    rw [← e, delta]
    bv_omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> omega

end ArmPilot.Routine

namespace rind.aarch64

/-- A machine at address 0 in the state `s`. -/
def machineOf (s : S) : Machine where
  x i := if i = 29 then s.x29 else
    ((AArch64.preserved ++ AArch64.argRegs ++ [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] :
      List AArch64.Reg).find? (·.index == i)).elim 0 s.vg.gpr
  sp := s.vg.sp
  pc := 0
  nzcv := flags s.vg
  dit := s.vg.dit
  vl := .b128
  z i := (([.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15,
    .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] :
      List AArch64.VReg).find? (·.index == i)).elim 0 fun r => (s.vg.v r).setWidth 2048
  mem := s.vg.mem

theorem machineOf_related (s : S) : RindRelated s (machineOf s) where
  gpr r := by cases r <;> rfl
  sp := rfl
  nzcv := rfl
  dit := rfl
  low r := by cases r <;> exact BitVec.setWidth_setWidth_of_le (s.vg.v _) (show 128 ≤ 2048 by decide)
  mem := rfl
  fp := rfl

end rind.aarch64
