module
public import Rind.Aarch64.StackPair
public import Rind.Aarch64.VpaesKeyInit
@[expose] public section

/-! VPAES saves the low halves of the callee-saved vector registers
in adjacent stack pairs. Key setup saves one pair and the modes save four. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open Rind.AArch64 (dreg)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem getFrame (s : S) : hasPair (save s) (frame s) s.x29 (s.vg.gpr .x30) :=
  getPair _ _ _ _

theorem read_away {m m' : Mem} {a p : Addr} {n len : Nat}
    (h : ∀ i, ¬(i-p).toNat < len → m' i = m i) (sep : Mem.Sep a n p len) (hn : n < 2^64) :
    m'.read a n = m.read a n := by
  apply Mem.read_congr
  intro j hj
  exact h _ (sep _ (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hj))

def pushD (s : S) (a b : VReg) : S :=
  {s with vg := {s.vg with sp := frame s, mem := putPair s.vg.mem (frame s) (dreg s.vg a) (dreg s.vg b)}}

def popD (s : S) (a b : VReg) (x y : BitVec 64) : S :=
  {s with vg := {(s.vg.setV a (x.setWidth 128)).setV b (y.setWidth 128) with sp := s.vg.sp + 16}}

theorem push_d (s : S) (a b : VReg) (al : s.vg.sp.toNat % 16 = 0) (w : InRegions s.vg.wr (frame s) 16) :
    execBlock I [.stpDPre a b 16] s = some (pushD s a b, [.addr (frame s), .addr (frame s+8)]) := by
  obtain ⟨r,t⟩ := halves w
  unfold frame at r t
  rw [execBlock_acc]
  change InRegions _ (s.vg.sp - 16#64) 8 at r
  change InRegions _ (s.vg.sp - 16#64 + 8) 8 at t
  a64_run [al, r, t, Nat.reduceLeDiff, Rind.AArch64.stD, VG.AArch64.State.store, pushD, putPair, frame, dreg]
  rfl

theorem pop_d (s : S) (a b : VReg) (ne : a ≠ b) (al : s.vg.sp.toNat % 16 = 0)
    (r : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 16) {x y : BitVec 64} (m : hasPair s.vg.mem s.vg.sp x y) :
    execBlock I [.ldpDPost a b 16] s = some (popD s a b x y, [.addr s.vg.sp, .addr (s.vg.sp + 8)]) := by
  obtain ⟨r0,r8⟩ := halves r
  rw [execBlock_acc]
  a64_run [al, ne, r0, r8, Rind.AArch64.ldD, VG.AArch64.State.load, m.1, m.2, popD]
  rfl

theorem lowered {rs : List Region} {sp : Addr} {n : Nat}
    (h : InRegions rs (sp - BitVec.ofNat 64 n) n) (i : Nat) (hi : 16 ≤ i) (hn : i ≤ n) :
    InRegions rs (sp - BitVec.ofNat 64 i) 16 := by
  have eq : sp - BitVec.ofNat 64 i = sp - BitVec.ofNat 64 n + BitVec.ofNat 64 (n-i) := by bv_omega
  rw [eq]
  exact InRegions.sub h _ _ (by omega)

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.push_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.push_d

/-- info: 'rind.aarch64.vpaes.pop_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.pop_d
