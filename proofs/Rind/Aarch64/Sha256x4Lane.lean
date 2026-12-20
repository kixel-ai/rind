module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.Sha256HwAsm
public import Rind.Aarch64.VpaesStack
public import RindIsa.AArch64.Sha256x4
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Sha256x4
open Rind.AArch64.Sha256Hw (vop)
open rind.spec rind.aarch64.asm
namespace rind.aarch64.sha256x4
open sha256hw (abcd efgh words8 msgOf quad)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev Vec := BitVec 128
abbrev Words := List (BitVec 32)
abbrev plus := VArr.s4.map2 (fun _ a b => a + b)

theorem map2_add_comm (x y : Vec) : plus x y = plus y x := by
  rw [plus, sha256hw.map2_add, sha256hw.map2_add]
  simp only [BitVec.add_comm]

theorem laneGroup_ok (s : S) (sched : Bool) (a e t m n p q k z : VReg)
    (hd : [a,e,t,m,n,p,q,k,z].Nodup) :
    ∃ u, execBlock I (laneGroup sched a e t m n p q k z) s = some (u, []) ∧
      u.vg.v a = sha256Hash (s.vg.v a) (s.vg.v e) (plus (s.vg.v m) (s.vg.v k)) true ∧
      u.vg.v e = sha256Hash (s.vg.v a) (s.vg.v e) (plus (s.vg.v m) (s.vg.v k)) false ∧
      (sched → u.vg.v m = sha256Su1 (sha256Su0 (s.vg.v m) (s.vg.v n)) (s.vg.v p) (s.vg.v q)) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [a,e,t,m,z] [] := by
  have hr := List.nodup_reverse.mpr hd
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hr
  cases sched <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [laneGroup, vop, hd, hr, Bool.false_eq_true]
      rfl
    · rfl
    simp only [Bool.false_eq_true, false_implies, true_and]
    a64_out)
  trivial

theorem ldrK_ok (s : S) (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x16) 16) :
    ∃ u, execBlock I [.ldrQPost .v28 .x16 16] s = some (u, [.addr (s.vg.gpr .x16)]) ∧
      u.vg.v .v28 = s.vg.mem.read (s.vg.gpr .x16) 16 ∧
      u.vg.gpr .x16 = s.vg.gpr .x16 + 16 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v28] [.x16] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [h]
    rfl
  · rfl
  a64_out

def loadTrace (a p : Addr) : List Leak :=
  [.addr p, .addr (p+16), .addr (p+32), .addr (p+48), .addr a, .addr (a+16)]

def regs (r : Lane) := [r.a, r.e, r.temp, r.w 0, r.w 1, r.w 2, r.w 3]

theorem loadLane_ok (s : S) (r : Lane) (off : Nat) (hd : (regs r).Nodup)
    (hx : Reg.x0 ≠ r.ptr) (ho : off % 16 = 0) (hl : off ≤ 96)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r.ptr) 64)
    (ha : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0 + BitVec.ofNat 64 off) 32) :
    let a := s.vg.gpr .x0 + BitVec.ofNat 64 off
    let p := s.vg.gpr r.ptr
    ∃ u, execBlock I (loadLane r off) s = some (u, loadTrace a p) ∧
      u.vg.v r.a = s.vg.mem.read a 16 ∧ u.vg.v r.e = s.vg.mem.read (a+16) 16 ∧
      (∀ j : Fin 4, u.vg.v (r.w j) =
        VRevOp.eval .rev32b (s.vg.mem.read (p + BitVec.ofNat 64 (16*j.val)) 16)) ∧
      u.vg.gpr r.ptr = p + 64 ∧ u.vg.mem = s.vg.mem ∧ Frame s u (regs r) [r.ptr] := by
  dsimp only
  have p0 := InRegions.sub hp 0 16 (by decide)
  have p1 := InRegions.sub hp 16 16 (by decide)
  have p2 := InRegions.sub hp 32 16 (by decide)
  have p3 := InRegions.sub hp 48 16 (by decide)
  have h0 := InRegions.sub ha 0 16 (by decide)
  have h1 := InRegions.sub ha 16 16 (by decide)
  simp only [BitVec.add_zero] at p0 p1 p2 p3 h0 h1
  have hoff := sha256hw.add_ofNat (s.vg.gpr .x0) off 16
  rw [hoff] at h1
  have hr := List.nodup_reverse.mpr hd
  simp only [regs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hr
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [loadLane, vop, VG.AArch64.addr, ho, show (off + 16) % 16 = 0 by omega,
      show off < 65536 by omega, show off+16 < 65536 by omega, hd, hr, hx,
      BitVec.reduceSetWidth, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  · simp only [loadTrace, ← hoff]; rfl
  unfold regs
  refine ⟨?_, ?_, ?_, ?_⟩
  · a64_out
  · rw [← show (16 : Addr) = BitVec.ofNat 64 16 from rfl] at hoff
    rw [hoff]
    a64_out
  · intro j
    fin_cases j <;> simp [hd,hr]
  · a64_out

def feedTrace (a : Addr) : List Leak := [.addr a, .addr (a+16), .addr a, .addr (a+16)]

theorem feedLane_ok (s : S) (r : Lane) (off : Nat) (hd : (regs r).Nodup)
    (ho : off % 16 = 0) (hl : off ≤ 96)
    (ha : InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 off) 32) :
    let a := s.vg.gpr .x0 + BitVec.ofNat 64 off
    ∃ u, execBlock I (feedLane r off) s = some (u, feedTrace a) ∧
      u.vg.mem = (s.vg.mem.write a 16 (plus (s.vg.v r.a) (s.vg.mem.read a 16))).write
        (a+16) 16 (plus (s.vg.v r.e) (s.vg.mem.read (a+16) 16)) ∧
      Frame s u (regs r) [] := by
  dsimp only
  have w0 := InRegions.sub ha 0 16 (by decide)
  have w1 := InRegions.sub ha 16 16 (by decide)
  simp only [BitVec.add_zero] at w0 w1
  have h0 := vpaes.readable_of_write (rs := s.vg.rd) w0
  have h1 := vpaes.readable_of_write (rs := s.vg.rd) w1
  have hoff := sha256hw.add_ofNat (s.vg.gpr .x0) off 16
  have hr := List.nodup_reverse.mpr hd
  simp only [regs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hr
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [feedLane, vop, VG.AArch64.addr, ho, show (off + 16) % 16 = 0 by omega,
      show off < 65536 by omega, show off+16 < 65536 by omega, hd, hr, ← hoff, BitVec.ofNat_eq_ofNat]
    rfl
  · rfl
  clear hoff
  unfold regs
  a64_out

end rind.aarch64.sha256x4
