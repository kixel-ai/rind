module
public import Rind.X86_64.RsazMulSpec
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

set_option exponentiation.threshold 1044 in
set_option maxHeartbeats 2000000 in
/-- The setup clears all accumulator lanes, including the low four words kept on the stack. -/
theorem start_inv (s₂ s₃ : S) (A N Bp F R : Addr) (n : Nat) (rest : List Region)
    (St : Setup s₂ s₃ Bp R n rest) (hF : frame64 (s₂.vg.gpr .rsp) = F)
    (hR : R.toNat + 320 ≤ 2 ^ 64) (f : F.toNat + 32 ≤ 2 ^ 64)
    (sep : R.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ R.toNat)
    (hrsi : s₂.vg.gpr .rsi = A + 128#64) (hrcx : s₂.vg.gpr .rcx = N + 128#64) (hr13 : s₂.vg.gpr .r13 = Bp)
    (hb0 : s₂.vg.mem.readW Bp 64 = word320 s₃.vg.mem Bp 0) :
    Inv s₃ s₃ A N Bp F 0 := by
  have S_mem := St.mem
  rw [hF] at S_mem
  have lz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → ∀ i, lanes s₃.vg x i = 0 := by
    intro x h1 h2 i
    simp only [lanes, VG.X86_64.State.ymm, St.xz x h1 h2, St.hz x h1 h2, zero_app]
    simp [qword256]
  have fz : ∀ k, k < 4 → fwOf s₃ F (8 * k) = 0 := by
    intro k hk
    have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    simp only [fwOf, S_mem]
    rw [readW_writeW_disj _ _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega), readW_writeW256 _ _ _ k hk]
    simp [qword256]
  have fz0 : fwOf s₃ F 0 = 0 := by simpa using fz 0 (by norm_num)
  have fz8 : fwOf s₃ F 8 = 0 := by simpa using fz 1 (by norm_num)
  have fz16 : fwOf s₃ F 16 = 0 := by simpa using fz 2 (by norm_num)
  have fz24 : fwOf s₃ F 24 = 0 := by simpa using fz 3 (by norm_num)
  have bnd0 : Bnd0 (lanes s₃.vg) s₃.vg.gpr (fwOf s₃ F) := by
    constructor <;> first
      | (rw [St.r9]; decide)
      | (rw [fz8]; decide)
      | (rw [fz16]; decide)
      | (rw [fz24]; decide)
      | (rw [lz _ (by decide) (by decide)]; decide)
  have hV0 : V0 (lanes s₃.vg) s₃.vg.gpr (fwOf s₃ F) = 0 := by
    simp only [V0, St.r9, fz8, fz16, fz24, lz .xmm1 (by decide) (by decide), lz .xmm2 (by decide) (by decide),
      lz .xmm3 (by decide) (by decide), lz .xmm4 (by decide) (by decide), lz .xmm5 (by decide) (by decide),
      lz .xmm6 (by decide) (by decide), lz .xmm7 (by decide) (by decide), lz .xmm8 (by decide) (by decide)]
    rfl
  exact {
    rsi := (St.gpr .rsi (by decide)).trans hrsi
    rcx := (St.gpr .rcx (by decide)).trans hrcx
    r13 := by rw [St.gpr .r13 (by decide), hr13]; simp
    rsp := St.rsp.trans hF
    r14 := St.r14
    gpr := fun _ _ => rfl
    mem := fun _ _ => rfl
    l14 := fun i _ => lz .xmm14 (by decide) (by decide) i
    l15 := fun i hi => by
      simp only [lanes, VG.X86_64.State.ymm, St.x15, St.h15, extract_append_lanes]
      interval_cases i <;> decide
    l10 := fun i hi => by
      rw [Nat.mul_zero, ← hb0]
      simp only [lanes, VG.X86_64.State.ymm, St.x10, St.h10]
      interval_cases i; exacts [q256_0 _ _ _ _, q256_1 _ _ _ _, q256_2 _ _ _ _, q256_3 _ _ _ _]
    rbx := by rw [St.rbx, Nat.mul_zero]; exact hb0
    bnd := bnd0
    r9 := by rw [St.r9, fz0, lz .xmm12 (by decide) (by decide)]; rfl
    l12 := fun i _ _ => lz .xmm12 (by decide) (by decide) i
    val := ⟨0, by norm_num, by rw [hV0, Nat.mul_zero 4]; show 0 * _ = _ * 0 + _ * 0; simp⟩
    rd := rfl
    wr := rfl
    lo := rfl }

end rind.x86_64.rsaz_mul
