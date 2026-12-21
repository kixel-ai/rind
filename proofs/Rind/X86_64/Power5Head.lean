module
public import RindIsa.X86_64.Power5
public import Rind.X86_64.Powerx5Head
@[expose] public section

/-! # bn_power5's prologue and stack walk

`bn_powerx5`'s (`Powerx5Head`) but for the prologue's 32-bit `lea` of `24k`, which is `24k` for `k < 2^27`, so
the frame, its bottom, and the walk are `bn_powerx5`'s. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.powerx5
open rind.x86_64.sqrx8xmont hiding spIte offOf fpOf off_eq

set_option linter.unusedSimpArgs false

namespace rind.x86_64.power5

/-- `lea r10d, [r9 + 2 r9]` of `8k`, for `24k` below `2^32`. -/
theorem lea32_24 (k : Nat) (hk : k < 2 ^ 27) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (24 * k))) = BitVec.ofNat 64 (24 * k) := by
  have h : 24 * k < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

set_option maxHeartbeats 4000000 in
theorem prologue_ok (s : S) (k : Nat) (sp0 rp n0p n0' : Addr) (rest : List Region)
    (hk : k < 2 ^ 27) (hlo : s.lo.toNat + 48 ≤ sp0.toNat) (hsp : sp0.toNat + 8 ≤ 2 ^ 64)
    (hrsp : s.vg.gpr .rsp = sp0) (hr9 : (s.vg.gpr .r9).toNat % 2 ^ 32 = k) (hr8 : s.vg.gpr .r8 = n0p)
    (hrdi : s.vg.gpr .rdi = rp)
    (hwr : s.vg.wr = ⟨sp0, 8⟩ :: rest) (rN0 : ⟨n0p, 8⟩ ∈ s.vg.rd) (hn0p : n0p.toNat + 8 ≤ 2 ^ 64)
    (sepN0 : n0p.toNat + 8 ≤ sp0.toNat - 48 ∨ sp0.toNat + 8 ≤ n0p.toNat)
    (hn0 : s.vg.mem.readW n0p 64 = n0') :
    ProOk Rind.X86_64.Power5.prologue s k sp0 rp n0p n0' rest := by
  have hk : k < 2 ^ 29 := by omega
  have hk27 : k < 2 ^ 27 := by omega
  unfold ProOk
  apply ex_of_eq
  · rw [execBlock_acc]
    phead_run [Rind.X86_64.Power5.prologue, lea3 k, lea32_24 k hk27]
    iterate 6 (rw [moveSp_down]; phead_run [lea3 k, lea32_24 k hk27]; all_goals try phead_disch)
    rfl
  · rfl
  · simp only [gpr_setReg, gpr_setWr, gpr_setMem, gpr_arithFlags, gpr_setFlags, wr_setReg, wr_setWr, wr_setMem,
      wr_arithFlags, wr_setFlags, mem_setReg, mem_setWr, mem_setMem, mem_arithFlags, mem_setFlags, others_setReg,
      others_setWr, others_setMem, others_arithFlags, others_setFlags, cf_arithFlags, reduceCtorEq, ↓reduceIte, hrsp]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (unfold pushes; rfl)
      | exact off_eq sp0 rp k
      | (rw [off_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; done)
      | (simp only [List.cons.injEq, Region.mk.injEq, true_and, and_true]; bv_omega)
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
         simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte])
      | (simp only [xmm_setReg, xmm_setMem, xmm_arithFlags, xmm_setFlags, xmm_setWr])
      | (apply others_mxcsr
         simp only [others_setReg, others_setWr, others_setMem, others_arithFlags, others_setFlags])

theorem head_ok (s : S) (k : Nat) (sp0 rp n0p n0' : Addr) (rest : List Region)
    (hk8 : 8 ≤ k) (hk : k < 2 ^ 27) (hlo : s.lo.toNat + 40 * k + 760 ≤ sp0.toNat) (hsp : sp0.toNat + 8 ≤ 2 ^ 64)
    (hrsp : s.vg.gpr .rsp = sp0) (hr9 : (s.vg.gpr .r9).toNat % 2 ^ 32 = k) (hr8 : s.vg.gpr .r8 = n0p)
    (hrdi : s.vg.gpr .rdi = rp)
    (hwr : s.vg.wr = ⟨sp0, 8⟩ :: rest) (rN0 : ⟨n0p, 8⟩ ∈ s.vg.rd) (hn0p : n0p.toNat + 8 ≤ 2 ^ 64)
    (sepN0 : n0p.toNat + 8 ≤ sp0.toNat - 48 ∨ sp0.toNat + 8 ≤ n0p.toNat)
    (hn0 : s.vg.mem.readW n0p 64 = n0') :
    ∃ s₁ s₂ s₃ s', Exec I (.block Rind.X86_64.Power5.prologue) s (mulx4x.prologueATrace sp0 n0p) s₁ ∧
      Exec I spIte s₁ [.branch (decide (24 * k < (offOf sp0 rp k).toNat))] s₂ ∧
      Exec I (.block Rind.X86_64.Powerx5.frame) s₂
        [.addr (pagesOf sp0 (fpOf sp0 rp k) + fpOf sp0 rp k)] s₃ ∧
      Exec I (.ite Rind.X86_64.Cond.a (.loop walkBody Rind.X86_64.Cond.a) (.block [])) s₃
        (mulx4x.walkTrace (fpOf sp0 rp k) ((pagesOf sp0 (fpOf sp0 rp k)).toNat / 4096)) s' ∧
      s'.vg.gpr .rsp = fpOf sp0 rp k ∧ s'.vg.gpr .rax = sp0 ∧ s'.vg.gpr .r8 = n0' ∧
      s'.vg.gpr .r9 = 0 - BitVec.ofNat 64 (8 * k) ∧
      s'.vg.wr = ⟨fpOf sp0 rp k, sp0.toNat + 8 - (fpOf sp0 rp k).toNat⟩ :: rest ∧
      s'.vg.mem = pushes s.vg.mem sp0 s.vg.gpr ∧
      (∀ r, r ∉ [Reg.rsp, .rax, .rbp, .r8, .r9, .r10, .r11] → s'.vg.gpr r = s.vg.gpr r) ∧
      others s'.vg = others s.vg ∧ s'.vg.mxcsr = s.vg.mxcsr ∧ s'.vg.xmm = s.vg.xmm ∧ s'.lo = s.lo :=
  head_ok_of _ s k sp0 rp n0p n0' rest hk8 (by omega) hlo hsp
    (prologue_ok s k sp0 rp n0p n0' rest hk (by omega) hsp hrsp hr9 hr8 hrdi hwr rN0 hn0p sepN0 hn0)

end rind.x86_64.power5
