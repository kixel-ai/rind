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

/-- An image holding `c` at address 0, linked to `symbols`. -/
def imageOf (symbols : String → Addr) (c : Object) : Image where
  symbols := symbols
  fetch p := (site c (p.toNat / 4)).map (resolve symbols p)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem imageOf_loaded {symbols : String → Addr} {c : Object} {ws rs} (code : c.emitted = some (ws, rs))
    (fit : ws.length < 2 ^ 28) (near : ∀ r ∈ rs, r.addend < 2 ^ 28 ∧ (symbols r.sym).toNat ≤ 2 ^ 31) :
    LoadedCode (imageOf symbols c) c 0 := by
  have inside {i x} (h : site c i = some x) : i < 2 ^ 28 ∧ x.2 = rs.find? (·.off == 4 * i) := by
    simp only [site, code, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨_, at', eq⟩ := h
    obtain rfl := Option.some.inj eq
    exact ⟨Nat.lt_trans (List.getElem?_eq_some_iff.mp at').1 fit, rfl⟩
  have pc {i} (h : i < 2 ^ 28) : (wordPc 0 i).toNat = 4 * i := by
    rw [pc_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0 + 4 * i % 2 ^ 64) % 2 ^ 64 = 4 * i
    omega
  have fetch {i x} (h : site c i = some x) :
      (imageOf symbols c).fetch (wordPc 0 i) = some (resolve symbols (wordPc 0 i) x) := by
    change (site c ((wordPc 0 i).toNat / 4)).map _ = _
    rw [pc (inside h).1, Nat.mul_div_cancel_left _ (by decide), h]; rfl
  refine ⟨fun i w h => fetch h, fun i d f off h => ⟨_, _, .relocated ?_, fetch h.1, fetch h.2⟩⟩
  have := pc (inside h.1).1
  have := (inside h.1).1
  obtain ⟨small, low⟩ := near _ (List.mem_of_find?_eq_some (inside h.1).2.symm)
  dsimp only at small low
  exact delta_reach (by omega) (by change (symbols f + _).toNat < _; bv_omega)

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
