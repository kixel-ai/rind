module
public import Rind.Aarch64.AesGcm8x192Loop
public import Rind.Aarch64.ChaCha20Poly1305Load
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm
open rind.aarch64.chacha20poly1305asm (saved saved_read saved_other read_write8_far read_write8' inr Restored frameRegs)

namespace rind.aarch64.gcm8x192

/-!
# The 80-byte stack frame of both AES-192-GCM kernels

The bottom 64 bytes save the low halves of v8–v15 exactly as the
ChaCha20-Poly1305 kernels do. The final pair holds the reduction constant
and a zero. Only the low halves are callee-saved under AAPCS64.
-/

def stack (m : Mem) (a : Addr) (v : VReg → BitVec 128) : Mem :=
  ((saved m a v).write (a + 64#64) 8 0xc200000000000000#64).write (a + 64#64 + 8) 8 0

theorem stack_other (m : Mem) (a : Addr) (v : VReg → BitVec 128) (y : Addr)
    (h : 80 ≤ (y - a).toNat) : stack m a v y = m y := by
  simp (disch := bv_omega) only [stack, write_other, saved_other]

theorem stack_read (m : Mem) (a : Addr) (v : VReg → BitVec 128) (j : Nat) (hj : j < 8) :
    (stack m a v).read (a + BitVec.ofNat 64 (8 * j)) 8 = (v frameRegs[j]!).setWidth 64 := by
  rw [stack, read_write8_far _ _ _ _ (by bv_omega) (by bv_omega),
    read_write8_far _ _ _ _ (by bv_omega) (by bv_omega), saved_read _ _ _ _ hj]

theorem stack_mod (m : Mem) (a : Addr) (v : VReg → BitVec 128) :
    (stack m a v).read (a + 64#64) 8 = 0xc200000000000000#64 := by
  rw [stack, read_write8_far _ _ _ _ (by bv_omega) (by bv_omega), read_write8']

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Set up the frame, byte count and pointers to the counter, keys and reduction constant. -/
theorem enter_ok (s : S) (hsp : s.vg.sp.toNat % 16 = 0)
    (hfr : InRegions s.vg.wr (s.vg.sp - 80#64) 80) :
    ∃ s' t, execBlock I AesGcm8x192.enter s = some (s', t) ∧
      s'.vg.mem = stack s.vg.mem (s.vg.sp - 80#64) s.vg.v ∧
      s'.vg.sp = s.vg.sp - 80#64 ∧ s'.vg.gpr .x9 = s.vg.gpr .x1 >>> 3 ∧
      s'.vg.gpr .x16 = s.vg.gpr .x4 ∧ s'.vg.gpr .x11 = s.vg.gpr .x5 ∧
      s'.vg.gpr .x10 = s.vg.sp - 80#64 + 64#64 ∧
      (∀ r, r ∉ [.x5, .x9, .x10, .x11, .x16] → s'.vg.gpr r = s.vg.gpr r) ∧
      others s'.vg = others s.vg ∧ s'.x29 = s.x29 := by
  have hsp' : (s.vg.sp - 80#64).toNat % 16 = 0 := by bv_omega
  have h0 : InRegions s.vg.wr (s.vg.sp - 80#64) 8 := inr hfr _ 0 8 (by simp) (by norm_num)
  have h1 : InRegions s.vg.wr (s.vg.sp - 80#64 + 8) 8 := inr hfr _ 8 8 rfl (by norm_num)
  have h2 : InRegions s.vg.wr (s.vg.sp - 80#64 + 16#64) 8 := inr hfr _ 16 8 rfl (by norm_num)
  have h3 : InRegions s.vg.wr (s.vg.sp - 80#64 + 16#64 + 8) 8 := inr hfr _ 24 8 (by bv_omega) (by norm_num)
  have h4 : InRegions s.vg.wr (s.vg.sp - 80#64 + 32#64) 8 := inr hfr _ 32 8 rfl (by norm_num)
  have h5 : InRegions s.vg.wr (s.vg.sp - 80#64 + 32#64 + 8) 8 := inr hfr _ 40 8 (by bv_omega) (by norm_num)
  have h6 : InRegions s.vg.wr (s.vg.sp - 80#64 + 48#64) 8 := inr hfr _ 48 8 rfl (by norm_num)
  have h7 : InRegions s.vg.wr (s.vg.sp - 80#64 + 48#64 + 8) 8 := inr hfr _ 56 8 (by bv_omega) (by norm_num)
  have h8 : InRegions s.vg.wr (s.vg.sp - 80#64 + 64#64) 8 := inr hfr _ 64 8 rfl (by norm_num)
  have h9 : InRegions s.vg.wr (s.vg.sp - 80#64 + 64#64 + 8) 8 := inr hfr _ 72 8 (by bv_omega) (by norm_num)
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.enter, Rind.AArch64.stD, Rind.AArch64.dreg, hsp, hsp', h0, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, Nat.reduceLeDiff]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [gpr_write, gpr_setMem, hr, ↓reduceIte]

/-- Return the saved byte count, reload d8–d15 and release the frame. -/
theorem leave_ok (s : S) (hsp : s.vg.sp.toNat % 16 = 0)
    (hfr : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 64) :
    ∃ s' t, execBlock I AesGcm8x192.leave s = some (s', t) ∧
      s'.vg.mem = s.vg.mem ∧ Restored s.vg.mem s.vg.sp s'.vg ∧ s'.vg.sp = s.vg.sp + 80#64 ∧
      s'.vg.gpr .x0 = s.vg.gpr .x9 ∧ (∀ r, r ≠ .x0 → s'.vg.gpr r = s.vg.gpr r) ∧
      others s'.vg = others s.vg ∧ s'.x29 = s.x29 := by
  have fr : ∀ j < 8, ∀ b : Addr, b = s.vg.sp + BitVec.ofNat 64 (8 * j) →
      InRegions (s.vg.rd ++ s.vg.wr) b 8 := by
    intro j hj b hb; rw [hb]; exact InRegions.sub hfr _ 8 (by omega)
  have hf0 : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 8 := fr 0 (by omega) _ (by simp)
  have hf1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 8) 8 := fr 1 (by omega) _ rfl
  have hf2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16#64) 8 := fr 2 (by omega) _ rfl
  have hf3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16#64 + 8) 8 := fr 3 (by omega) _ (by bv_omega)
  have hf4 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 32#64) 8 := fr 4 (by omega) _ rfl
  have hf5 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 32#64 + 8) 8 := fr 5 (by omega) _ (by bv_omega)
  have hf6 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 48#64) 8 := fr 6 (by omega) _ rfl
  have hf7 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 48#64 + 8) 8 := fr 7 (by omega) _ (by bv_omega)
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.leave, Rind.AArch64.ldD, hsp, Nat.reduceLeDiff]
    rfl
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · intro j hj
    interval_cases j <;>
      simp only [frameRegs, List.getElem!_cons_succ, List.getElem!_cons_zero, v_setV, reduceCtorEq,
        ↓reduceIte, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  · intro r hr
    simp only [gpr_write, hr, ↓reduceIte]

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.enter_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.enter_ok

/-- info: 'rind.aarch64.gcm8x192.leave_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.leave_ok
