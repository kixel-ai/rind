module
public import ArmPilot.Encode
public import ArmPilot.EL0

@[expose] public section
namespace ArmPilot
open VG.AArch64

def flags (s : State) : BitVec 4 :=
  BitVec.ofBool s.nf ++ BitVec.ofBool s.zf ++ BitVec.ofBool s.c ++ BitVec.ofBool s.vf

/-- VG has no x18, x29 or upper Z bits. Its region lists restrict successful
loads, while the EL0 memory assumption covers the bytes of all those regions. -/
structure Related (s : State) (a : Machine) : Prop where
  gpr : ∀ r : Reg, a.x r.index = s.gpr r
  sp : a.sp = s.sp
  nzcv : a.nzcv = flags s
  dit : a.dit = s.dit
  low : ∀ r : VReg, (a.z r.index).setWidth 128 = s.v r
  mem : a.mem = s.mem

/-- Observable effects with a specified next PC. -/
structure Effects (a b : Machine) (addresses : List VG.Addr) (nextPC : BitVec 64) : Prop where
  x18 : b.x 18 = a.x 18
  vl : b.vl = a.vl
  pc : b.pc = nextPC
  trace : b.trace = a.trace ++ addresses

/-- Only VG omits the frame pointer. RindIsa can change it. -/
structure VGEffects (s : State) (a b : Machine) (addresses : List VG.Addr) (nextPC : BitVec 64) : Prop
    extends Related s b, Effects a b addresses nextPC where
  x29 : b.x 29 = a.x 29

structure RindRelated (s : Rind.AArch64.State) (a : Machine) : Prop extends Related s.vg a where
  fp : a.x 29 = s.x29

abbrev Result (s : State) (a b : Machine) (addresses : List VG.Addr) :=
  VGEffects s a b addresses a.pc

set_option maxHeartbeats 1000000 in
private theorem gpr_inj (d r : Reg) : r.index = d.index ↔ r = d := by
  cases d <;> cases r <;> decide

set_option maxHeartbeats 1000000 in
private theorem vec_inj (d r : VReg) : r.index = d.index ↔ r = d := by
  cases d <;> cases r <;> decide

theorem Related.write {s a} (h : Related s a) (sz : Size) (d : Reg) (v : BitVec sz.bits) :
    Result (s.write sz d v) a (a.writeX d.index (v.setWidth 64)) [] where
  gpr r := by simp [Machine.writeX, State.write, gpr_inj, h.gpr]
  sp := h.sp
  nzcv := h.nzcv
  dit := h.dit
  low := h.low
  mem := h.mem
  x18 := by have ne : 18 ≠ d.index := by cases d <;> decide
            simp [Machine.writeX, ne]
  x29 := by have ne : 29 ≠ d.index := by cases d <;> decide
            simp [Machine.writeX, ne]
  vl := rfl
  pc := rfl
  trace := by simp [Machine.writeX]

theorem Related.setV {s a} (h : Related s a) (d : VReg) (z : BitVec 2048) :
    Result (s.setV d (z.setWidth 128)) a (a.writeZ d.index z) [] where
  gpr := h.gpr
  sp := h.sp
  nzcv := h.nzcv
  dit := h.dit
  low r := by by_cases e : r = d <;> simp [Machine.writeZ, State.setV, vec_inj, e, h.low]
  mem := h.mem
  x18 := rfl
  x29 := rfl
  vl := rfl
  pc := rfl
  trace := by simp [Machine.writeZ]

end ArmPilot
