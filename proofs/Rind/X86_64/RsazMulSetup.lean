module
public import Rind.X86_64.RsazMulCopy
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

theorem sxFFC0 : BitVec.signExtend 64 (0xFFFFFFC0 : BitVec 32) = BitVec.allOnes 64 <<< 6 := by decide

/-- The loop's frame: `rsp` rounded down to 64 bytes. -/
def frame64 (sp : Addr) : Addr := sp &&& BitVec.allOnes 64 <<< 6

theorem frame64_eq (sp : Addr) : (sp &&& BitVec.allOnes 64 <<< 6) = frame64 sp := rfl

theorem frame64_toNat (sp : Addr) : (frame64 sp).toNat = sp.toNat / 64 * 64 := and_align sp 6 (by omega)

/-- The limb mask in each of four lanes. -/
def maskV : BitVec 256 := (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64)

theorem static_mask : Rind.X86_64.static256 Rind.X86_64.RsazMul.andMask = some maskV := rfl

/-- The setup's trace: `b`'s first limb, twice, the frame's store, the mask, and `r`'s last row. -/
def setupTrace (B F R : Addr) : List Leak := [.addr B, .addr B, .addr F, .addr 0, .addr (R + 288#64)]

set_option hygiene false in
macro "setup_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, List.cons_ne_nil,
      ne_eq, not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte]) <;>
     first
      | assumption
      | (refine inR (mem_wr rB) ?_; simp only; bv_omega)
      | (refine inR (List.mem_cons_of_mem _ rR) ?_; simp only; bv_omega)
      | (refine inR List.mem_cons_self ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "setup_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := setup_disch) only [hrsp,
      hwr, hr13, hrdi, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, VG.X86_64.State.setReg32, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.RsazMul.m,
      Rind.X86_64.RsazMul.vop, VOp.exec, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow,
      ofNat_zero, add_zero', off_off, BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, load64_of,
      store256W_of, BitVec.xor_self, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setV, mem_setV, rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, xmm_setReg, ymmHi_setReg,
      xmm_setWr, ymmHi_setWr, xmm_arithFlags, ymmHi_arithFlags, xmm_setFlags', ymmHi_setFlags, gpr_storeW,
      mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, VG.X86_64.State.ymm, hx0, hh0, hx9, hh9, zero_app, static_mask,
      false_or, or_false, true_or, or_true, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

/-- The setup's result: the frame at `rsp` rounded down to 64 bytes and cleared, as is `r`'s last row; `b`'s first
limb in `rbx` and `ymm10`'s lanes; the mask in `ymm15`'s; the other vector registers, and `r9` to `r12`, clear;
and 9 rounds to count. -/
structure Setup (s s' : S) (B R : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s'.vg.gpr .rsp = frame64 (s.vg.gpr .rsp)
  wr : s'.vg.wr = ⟨frame64 (s.vg.gpr .rsp), n + ((s.vg.gpr .rsp).toNat - (frame64 (s.vg.gpr .rsp)).toNat)⟩ :: rest
  mem : s'.vg.mem = (s.vg.mem.writeW (frame64 (s.vg.gpr .rsp)) 0#256).writeW (R + 288#64) 0#256
  rbx : s'.vg.gpr .rbx = s.vg.mem.readW B 64
  x10 : s'.vg.xmm .xmm10 = s.vg.mem.readW B 64 ++ s.vg.mem.readW B 64
  h10 : s'.vg.ymmHi .xmm10 = s.vg.mem.readW B 64 ++ s.vg.mem.readW B 64
  x15 : s'.vg.xmm .xmm15 = maskV.extractLsb' 0 128
  h15 : s'.vg.ymmHi .xmm15 = maskV.extractLsb' 128 128
  xz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → s'.vg.xmm x = 0
  hz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → s'.vg.ymmHi x = 0
  r9 : s'.vg.gpr .r9 = 0
  r10 : s'.vg.gpr .r10 = 0
  r11 : s'.vg.gpr .r11 = 0
  r12 : s'.vg.gpr .r12 = 0
  r14 : s'.vg.gpr .r14 = 9#64
  rd : s'.vg.rd = s.vg.rd
  lo : s'.lo = s.lo
  gpr : ∀ g, g ∉ [.rsp, .rbx, .r9, .r10, .r11, .r12, .r14] → s'.vg.gpr g = s.vg.gpr g

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (sp2 B R : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp2) (hwr : s.vg.wr = ⟨sp2, n⟩ :: rest) (hlo : s.lo.toNat + 63 ≤ sp2.toNat)
    (hn : 32 ≤ n) (hr13 : s.vg.gpr .r13 = B) (hrdi : s.vg.gpr .rdi = R + 128#64)
    (hx : ∀ x, s.vg.xmm x = 0) (hh : ∀ x, s.vg.ymmHi x = 0)
    (rB : ⟨B, 320⟩ ∈ s.vg.rd ++ rest) (hB : B.toNat + 320 ≤ 2 ^ 64)
    (rR : ⟨R, 320⟩ ∈ rest) (hR : R.toNat + 320 ≤ 2 ^ 64) :
    ∃ s', execBlock I Rind.X86_64.RsazMul.setup s = some (s', setupTrace B (frame64 sp2) R) ∧
      Setup s s' B R n rest := by
  have hF := frame64_toNat sp2
  have hx0 := hx .xmm0
  have hh0 := hh .xmm0
  have hx9 := hx .xmm9
  have hh9 := hh .xmm9
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazMul.setup]
    setup_run
    rw [moveSp_dn]
    setup_run
    rfl
    all_goals setup_disch
  · rfl
  · constructor
    all_goals simp only [gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, gpr_setV, mem_setV,
      rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, xmm_setReg,
      ymmHi_setReg, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, xmm_setFlags', ymmHi_setFlags, gpr_arithFlags, mem_arithFlags, rd_arithFlags,
      wr_arithFlags, xmm_arithFlags, ymmHi_arithFlags, VG.X86_64.State.setReg32, reduceCtorEq, ↓reduceIte, hrsp]
    all_goals first
      | rfl
      | (intro x h1 h2; simp [h1, h2, hx, hh])
      | (intro g hg
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
         obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg
         simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte])

end rind.x86_64.rsaz_mul
