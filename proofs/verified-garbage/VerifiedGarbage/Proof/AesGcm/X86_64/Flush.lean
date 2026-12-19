module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.Gcm.Be64
import VerifiedGarbage.Proof.Cmac.Frame
public import VerifiedGarbage.Proof.Gcm.Compose
public import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.AesGcm.X86_64.Ghash1
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-GCM on x86-64: padding the buffer (`flush`) and the lengths block (`lens`)

Untrusted: everything here is checked by Lean. `flush yo` pads the `rbx`
buffered bytes with zeros in `T` and absorbs them (`flush_ok`); `lens yo`
stores the lengths block of `rbx` and `rbp` bytes in `T` and absorbs it
(`lens_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ghash blocks zeros padLen)
open VG.Proof.Gcm (Absorbed lensBlock)

/-- The regions `flush` and `lens` write. -/
abbrev tFrame (St W SP : Addr) (yo : Nat) (gs : Nat := 256) : List Region :=
  [⟨St + BitVec.ofNat 64 yo, 16⟩, ⟨W + BitVec.ofNat 64 96, 16⟩, ⟨W + BitVec.ofNat 64 512, gs⟩, below SP 8]

theorem gh_tFrame {St W SP : Addr} {yo gs : Nat} {m m' : Mem}
    (h : Frame [⟨St + BitVec.ofNat 64 yo, 16⟩, ⟨W + BitVec.ofNat 64 512, gs⟩, below SP 8] m m') :
    Frame (tFrame St W SP yo gs) m m' :=
  h.mono fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp

/-- The 16 bytes after zeroing. -/
theorem zeroT_bytes (m : Mem) (p : Addr) :
    bytesAt ((m.writeW p (0 : BitVec 64)).writeW (p + BitVec.ofNat 64 8) (0 : BitVec 64)) p 16 = zeros 16 := by
  rw [Cmac.bytesAt_store2, Cmac.le8_zero]; rfl

theorem zeroT_frame (m : Mem) (p : Addr) :
    Frame [⟨p, 16⟩] m ((m.writeW p (0 : BitVec 64)).writeW (p + BitVec.ofNat 64 8) (0 : BitVec 64)) :=
  Cmac.frame_store2 _ _ _

/-- The bytes at `p` after writing `xs` there: `xs`, then what was there. -/
theorem bytesAt_writeBytes_prefix (m : Mem) (p : Addr) (xs : List Byte) {n : Nat} (hn : xs.length ≤ n)
    (h : n < 2 ^ 64) :
    bytesAt (writeBytes m p xs) p n = xs ++ bytesAt m (p + BitVec.ofNat 64 xs.length) (n - xs.length) := by
  rw [show n = xs.length + (n - xs.length) by omega_arith, bytesAt_add, bytesAt_writeBytes_self _ _ _ (by omega_arith),
    Nat.add_sub_cancel_left]
  congr 1
  simp only [bytesAt]
  refine List.map_congr_left fun i hi => ?_
  obtain hi := List.mem_range.mp hi
  simp only [writeBytes, BitVec.add_assoc, Offset.add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := xs.length) (by omega_arith), Nat.mod_eq_of_lt (a := i) (by omega_arith),
    Nat.mod_eq_of_lt (by omega_arith)]
  simp [show ¬xs.length + i < xs.length by omega_arith]

/-- Before `flush yo` (or `lens yo`): GHASH has absorbed `x`. -/
structure FlIn (Ctx St W SP : Addr) (yo : Nat) (H : Block) (x : List Byte) (s : State) (N : Nat := 2560) : Prop where
  env : Env Ctx St W SP s N
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H

/-- After `flush yo`: GHASH has absorbed `x`, from `m₀`. -/
structure FlOut (Ctx St W SP : Addr) (yo : Nat) (H : Block) (x₀ x : List Byte) (m₀ : Mem) (s : State) (N : Nat := 2560)
    (gs : Nat := 256) : Prop where
  env : Env Ctx St W SP s N
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H
  abs : Absorbed m₀ (St + BitVec.ofNat 64 yo) (St + BitVec.ofNat 64 32) H x₀ →
    Absorbed s.mem (St + BitVec.ofNat 64 yo) (St + BitVec.ofNat 64 32) H x
  frame : Frame (tFrame St W SP yo gs) m₀ s.mem

/-- After `absorbPad yo`: GHASH has absorbed `x`, from `x₀` in `m₀`. It
writes what `absorb` and then `flush` would. -/
structure PadOut (Ctx St W SP : Addr) (yo : Nat) (H : Block) (x₀ x : List Byte) (m₀ : Mem) (s : State) (N : Nat := 2560)
    (gs : Nat := 256) : Prop where
  env : Env Ctx St W SP s N
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H
  abs : Absorbed m₀ (St + BitVec.ofNat 64 yo) (St + BitVec.ofNat 64 32) H x₀ →
    Absorbed s.mem (St + BitVec.ofNat 64 yo) (St + BitVec.ofNat 64 32) H x
  frame : ∃ m, Frame (absFrame St W SP yo gs) m₀ m ∧ Frame (tFrame St W SP yo gs) m s.mem

section
variable (v : GcmImpl) {Ctx St W SP : Addr} {N gs : Nat} [G : GhFits v N gs] (L : Lay Ctx St W SP N) {yo : Nat}
  (hyo : yo = 0 ∨ yo = 16)
include G L hyo

/-- `flush yo`. -/
theorem flush_ok {H : Block} {x : List Byte} {s : State} (h : FlIn Ctx St W SP yo H x s N)
    (hbx : s.gpr .rbx = BitVec.ofNat 64 (x.length % 16)) :
    WP isa (flush v.callees yo) s (FlOut Ctx St W SP yo H x (x ++ zeros (padLen x.length)) s.mem · N gs) := by
  have he := h.env
  obtain hlt := Nat.mod_lt x.length (show 16 > 0 by decide)
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbx hbx (by omega_arith)
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ N := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (x.length % 16 = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : x.length % 16 = 0 := by simpa using ht
    rw [Proof.Gcm.padLen_of_mod h0]
    exact WP.block_nil ⟨he₁, by rw [hm₁]; exact h.hH, fun ha => by rw [hm₁]; simpa [zeros] using ha,
      by rw [hm₁]; exact Frame.refl _ _⟩
  · have h0 : x.length % 16 ≠ 0 := by simpa using hf
    obtain h13 := he₁.r13; have h14 := he₁.r14; have h15 := he₁.r15
    obtain ⟨s₂, run₂, hm₂, hdi, hsi, hcx, hg₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
        ([.alu32 .xor .rax (.reg .rax), .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax] ++
          ptr .rdi .r15 tO ++ ptr .rsi .r14 32 ++ [.mov .rcx (.reg .rbx)]) s₁ = some s₂ ∧
        s₂.mem = (s.mem.writeW (W + BitVec.ofNat 64 96) (0 : BitVec 64)).writeW
          (W + BitVec.ofNat 64 96 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
        s₂.gpr .rdi = W + BitVec.ofNat 64 96 ∧ s₂.gpr .rsi = St + BitVec.ofNat 64 32 ∧
        s₂.gpr .rcx = BitVec.ofNat 64 (x.length % 16) ∧
        (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₂.gpr r = s.gpr r) ∧ s₂.rd = s.rd ∧
        s₂.wr = s.wr := by
      obtain w₁ := in_off he₁.perm.w (show 96 + 8 ≤ N from L.le) L.nlt
      obtain w₂ := in_off he₁.perm.w (show 104 + 8 ≤ N from L.le) L.nlt
      refine ⟨_, by xrun [h15, w₁, w₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc, hm₁]; rfl
      · simp [gpr_setReg, gpr_arithFlags, h15]
      · simp [gpr_setReg, gpr_arithFlags, h14]
      · simp [gpr_setReg, gpr_arithFlags, hg₁, hbx]
      · intro r a b c d; simp [gpr_setReg, gpr_arithFlags, a, b, c, d, hg₁]
      · simp [rd_setReg, rd_arithFlags, hrd₁]
      · simp [wr_setReg, wr_arithFlags, hwr₁]
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ N := he.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide) (by decide))
      hrd₂ hwr₂
    obtain lp : LoopPre s₂ (St + BitVec.ofNat 64 32) (W + BitVec.ofNat 64 96) (x.length % 16) :=
      ⟨hsi, hdi, hcx, by omega_arith, by omega_arith, covers_left (he₂.perm.stC (by omega_arith)), he₂.perm.wC (by have := L.big; omega_arith) L.nlt,
        L.st_w (by omega_arith) (.inr ⟨by decide, by have := L.big; omega_arith⟩)⟩
    refine WP.seq (WP.mono (copyLoop_ok s₂ lp) fun s₃ ⟨hm₃, hg₃, hrd₃, hwr₃⟩ => ?_)
    obtain he₃ : Env Ctx St W SP s₃ N := he₂.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₃ _ (by decide) (by decide)) hrd₃ hwr₃
    -- The memory so far.
    obtain fz : Frame [⟨W + BitVec.ofNat 64 96, 16⟩] s.mem s₂.mem := by rw [hm₂]; exact zeroT_frame _ _
    obtain hB₂ : bytesAt s₂.mem (St + BitVec.ofNat 64 32) (x.length % 16) =
        bytesAt s.mem (St + BitVec.ofNat 64 32) (x.length % 16) :=
      bytesAt_frame fz (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩))
        (by omega_arith)
    obtain hlen := length_bytesAt s₂.mem (St + BitVec.ofNat 64 32) (x.length % 16)
    obtain fc : Frame [⟨W + BitVec.ofNat 64 96, x.length % 16⟩] s₂.mem s₃.mem := by
      rw [hm₃]; exact writeBytes_frame' _ hlen
    obtain f₃ : Frame [⟨W + BitVec.ofNat 64 96, 16⟩] s.mem s₃.mem :=
      fz.trans (fc.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_arith)⟩)
    obtain hT : bytesAt s₃.mem (W + BitVec.ofNat 64 96) 16 =
        bytesAt s.mem (St + BitVec.ofNat 64 32) (x.length % 16) ++ zeros (16 - x.length % 16) := by
      rw [hm₃, bytesAt_writeBytes_prefix _ _ _ (by rw [hlen]; omega_arith) (by decide), hlen, hB₂]
      refine congrArg (_ ++ ·) ?_
      have := zeroT_bytes s.mem (W + BitVec.ofNat 64 96)
      rw [← hm₂, show (16 : Nat) = x.length % 16 + (16 - x.length % 16) by omega_arith, bytesAt_add] at this
      obtain e := congrArg (List.drop (x.length % 16)) this
      rw [List.drop_left' (length_bytesAt _ _ _)] at e
      rw [e, show x.length % 16 + (16 - x.length % 16) = 16 by omega_arith, Spec.Gcm.zeros, List.drop_replicate]
      rfl
    obtain hY₃ : blockAt s₃.mem (St + BitVec.ofNat 64 yo) = blockAt s.mem (St + BitVec.ofNat 64 yo) :=
      blockAt_frame f₃ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)
    obtain hH₃ : blockAt s₃.mem (Ctx + BitVec.ofNat 64 240) = H := by
      rw [blockAt_frame f₃ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.ctx_w (by decide) L.le, h.hH]
    refine WP.mono (ghash1_ok v L hyo he₃ .r15 96 (.inr rfl) (P := W + BitVec.ofNat 64 96) (by rw [he₃.r15])
      (by decide) (L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)) (L.w_gh G.fit (by decide) L.le)
      (L.stk_w L.le) (covers_left (he₃.perm.wC L.le L.nlt))) fun s₄ g => ?_
    refine ⟨g.env he₃, ?_, ?_, ?_⟩
    · rw [blockAt_frame g.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact L.ctx_st (by decide) (by omega_arith)
        · exact L.ctx_gh G.fit (by decide)
        · exact (L.stk_ctx (by decide)).symm), hH₃]
    · intro ha
      refine Proof.Gcm.absorb_pad ha h0 (B := bytesAt s₃.mem (W + BitVec.ofNat 64 96) 16) hT ?_
      rw [g.out, hY₃, hH₃]; rfl
    · refine (f₃.sub fun r hr => ?_).trans (gh_tFrame g.frame)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩

/-- The last `n - j` bytes of the data, padded with zeros in `T` and absorbed. -/
theorem padTail_ok {H : Block} {x : List Byte} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : AbsMid Ctx St W SP yo H x D n m₀ j s N gs) (hj : n - j < 16) (hw : (x.length + j) % 16 = 0)
    (hm₀ : bytesAt s.mem D n = bytesAt m₀ D n) :
    WP isa (padTail v.callees yo) s (PadOut Ctx St W SP yo H x
      ((x ++ bytesAt m₀ D n) ++ zeros (padLen (x ++ bytesAt m₀ D n).length)) m₀ · N gs) := by
  have hn' := h.data.lt
  have he := h.env
  obtain ⟨s₁, run₁, hcx, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa
      [.mov .rcx (.reg .rbp), .alu .test .rcx (.reg .rcx)] s = some s₁ ∧
      s₁.gpr .rcx = BitVec.ofNat 64 (n - j) ∧ s₁.zf = some (decide (n - j = 0)) ∧
      (∀ r, r ≠ .rcx → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, h.rbp]
    · simp only [zf_arithFlags, gpr_setReg, gpr_arithFlags, ite_true, h.rbp]; rw [and_self_beq (by omega_arith)]
    · intro r h₁; simp [gpr_setReg, gpr_arithFlags, h₁]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ N := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide)) hrd₁ hwr₁
  obtain hlen₀ : (x ++ bytesAt m₀ D n).length = x.length + n := by simp [length_bytesAt]
  refine WP.ite (decide (n - j = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : j = n := by have := h.le; simp at ht; omega_arith
    subst h0
    obtain hp : padLen (x ++ bytesAt m₀ D j).length = 0 := Proof.Gcm.padLen_of_mod (by rw [hlen₀]; exact hw)
    rw [hp, show zeros 0 = [] from rfl, List.append_nil]
    exact WP.block_nil ⟨he₁, by rw [hm₁]; exact h.hH, fun ha => by rw [hm₁]; exact h.abs ha,
      ⟨s₁.mem, by rw [hm₁]; exact h.frame, Frame.refl _ _⟩⟩
  · have h0 : n - j ≠ 0 := by simpa using hf
    obtain hdj := h.data.drop h.le
    obtain h13 := he₁.r13; have h15 := he₁.r15
    obtain ⟨s₂, run₂, hm₂, hdi, hsi, hcx₂, hg₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
        (([.alu32 .xor .rax (.reg .rax), .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax] : List Instr) ++
          ptr .rdi .r15 tO ++ ([.mov .rsi (.reg .r12)] : List Instr)) s₁ = some s₂ ∧
        s₂.mem = (s.mem.writeW (W + BitVec.ofNat 64 96) (0 : BitVec 64)).writeW
          (W + BitVec.ofNat 64 96 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
        s₂.gpr .rdi = W + BitVec.ofNat 64 96 ∧ s₂.gpr .rsi = D + BitVec.ofNat 64 j ∧
        s₂.gpr .rcx = BitVec.ofNat 64 (n - j) ∧
        (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₂.gpr r = s.gpr r) ∧ s₂.rd = s.rd ∧ s₂.wr = s.wr := by
      obtain w₁ := in_off he₁.perm.w (show 96 + 8 ≤ N from L.le) L.nlt
      obtain w₂ := in_off he₁.perm.w (show 104 + 8 ≤ N from L.le) L.nlt
      refine ⟨_, by xrun [h15, w₁, w₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc, hm₁]; rfl
      · simp [gpr_setReg, gpr_arithFlags, h15]
      · simp [gpr_setReg, gpr_arithFlags, hg₁ _ (by decide : Reg.r12 ≠ .rcx), h.r12]
      · simp [gpr_setReg, gpr_arithFlags, hcx]
      · intro r a b c d; simp [gpr_setReg, gpr_arithFlags, a, b, c, hg₁ r d]
      · simp [rd_setReg, rd_arithFlags, hrd₁]
      · simp [wr_setReg, wr_arithFlags, hwr₁]
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ N := he.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide) (by decide))
      hrd₂ hwr₂
    obtain lp : LoopPre s₂ (D + BitVec.ofNat 64 j) (W + BitVec.ofNat 64 96) (n - j) := by
      refine ⟨hsi, hdi, hcx₂, by omega_arith, by omega_arith, ?_, ?_, ?_⟩
      · rw [hrd₂, hwr₂]; exact hdj.rd
      · exact he₂.perm.wC (by have := L.big; omega_arith) L.nlt
      · exact hdj.w.sub_right (Lay.wSub (by have := L.big; omega_arith))
    refine WP.seq (WP.mono (copyLoop_ok s₂ lp) fun s₃ ⟨hm₃, hg₃, hrd₃, hwr₃⟩ => ?_)
    obtain he₃ : Env Ctx St W SP s₃ N := he₂.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₃ _ (by decide) (by decide)) hrd₃ hwr₃
    obtain fz : Frame [⟨W + BitVec.ofNat 64 96, 16⟩] s.mem s₂.mem := by rw [hm₂]; exact zeroT_frame _ _
    obtain hT₂ : bytesAt s₂.mem (D + BitVec.ofNat 64 j) (n - j) = bytesAt s.mem (D + BitVec.ofNat 64 j) (n - j) :=
      bytesAt_frame fz (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hdj.w.sub_right (Lay.wSub L.le)) (by omega_arith)
    obtain hlen := length_bytesAt s₂.mem (D + BitVec.ofNat 64 j) (n - j)
    obtain fc : Frame [⟨W + BitVec.ofNat 64 96, n - j⟩] s₂.mem s₃.mem := by
      rw [hm₃]; exact writeBytes_frame' _ hlen
    obtain f₃ : Frame [⟨W + BitVec.ofNat 64 96, 16⟩] s.mem s₃.mem :=
      fz.trans (fc.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_arith)⟩)
    -- The tail of the data, as in `m₀`.
    obtain ed : bytesAt s.mem (D + BitVec.ofNat 64 j) (n - j) = bytesAt m₀ (D + BitVec.ofNat 64 j) (n - j) := by
      obtain e₁ := congrArg (fun l => l.drop j) hm₀
      obtain e₂ : ∀ m : Mem, (bytesAt m D n).drop j = bytesAt m (D + BitVec.ofNat 64 j) (n - j) := fun m => by
        rw [show n = j + (n - j) by omega_arith, bytesAt_add, List.drop_left' (length_bytesAt _ _ _),
          Nat.add_sub_cancel_left]
      simpa only [e₂] using e₁
    obtain hT : bytesAt s₃.mem (W + BitVec.ofNat 64 96) 16 =
        bytesAt m₀ (D + BitVec.ofNat 64 j) (n - j) ++ zeros (16 - (n - j)) := by
      rw [hm₃, bytesAt_writeBytes_prefix _ _ _ (by rw [hlen]; omega_arith) (by decide), hlen, hT₂, ed]
      refine congrArg (_ ++ ·) ?_
      have := zeroT_bytes s.mem (W + BitVec.ofNat 64 96)
      rw [← hm₂, show (16 : Nat) = (n - j) + (16 - (n - j)) by omega_arith, bytesAt_add] at this
      obtain e := congrArg (List.drop (n - j)) this
      rw [List.drop_left' (length_bytesAt _ _ _)] at e
      rw [e, show (n - j) + (16 - (n - j)) = 16 by omega_arith, Spec.Gcm.zeros, List.drop_replicate]
      rfl
    obtain hY₃ : blockAt s₃.mem (St + BitVec.ofNat 64 yo) = blockAt s.mem (St + BitVec.ofNat 64 yo) :=
      blockAt_frame f₃ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)
    obtain hH₃ : blockAt s₃.mem (Ctx + BitVec.ofNat 64 240) = H := by
      rw [blockAt_frame f₃ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.ctx_w (by decide) L.le, h.hH]
    refine WP.mono (ghash1_ok v L hyo he₃ .r15 96 (.inr rfl) (P := W + BitVec.ofNat 64 96) (by rw [he₃.r15])
      (by decide) (L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)) (L.w_gh G.fit (by decide) L.le)
      (L.stk_w L.le) (covers_left (he₃.perm.wC L.le L.nlt))) fun s₄ g => ?_
    refine ⟨g.env he₃, ?_, ?_, ?_⟩
    · rw [blockAt_frame g.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact L.ctx_st (by decide) (by omega_arith)
        · exact L.ctx_gh G.fit (by decide)
        · exact (L.stk_ctx (by decide)).symm), hH₃]
    · intro ha
      obtain hx := h.abs ha
      obtain hl : (x ++ bytesAt m₀ D j).length % 16 = 0 := by simp [length_bytesAt]; omega_arith
      obtain hd : bytesAt m₀ D n = bytesAt m₀ D j ++ bytesAt m₀ (D + BitVec.ofNat 64 j) (n - j) := by
        rw [← bytesAt_add, Nat.add_sub_cancel' h.le]
      obtain hp : padLen (x ++ bytesAt m₀ D n).length = 16 - (n - j) := by
        rw [hlen₀]; simp only [padLen]; omega_arith
      rw [hp, hd, ← List.append_assoc, List.append_assoc]
      refine Proof.Gcm.absorb_complete hx (by rw [hl]; simp [length_bytesAt, Proof.Gcm.length_zeros]; omega_arith)
        (B := bytesAt s₃.mem (W + BitVec.ofNat 64 96) 16) ?_ ?_
      · rw [hT, List.drop_of_length_le (by rw [Proof.Gcm.whole_of_mod hl]), List.nil_append]
      · rw [g.out, hY₃, hH₃]; rfl
    · refine ⟨s.mem, h.frame, (f₃.sub fun r hr => ?_).trans (gh_tFrame g.frame)⟩
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩

/-- `absorbPad yo`: the data absorbed and padded, with nothing buffered. -/
theorem absorbPad_ok {H : Block} {x : List Byte} {D : Addr} {n : Nat} {s : State}
    (h : AbsIn Ctx St W SP yo H x D n s N) (hx : x.length % 16 = 0) :
    WP isa (absorbPad v.callees yo) s (PadOut Ctx St W SP yo H x
      ((x ++ bytesAt s.mem D n) ++ zeros (padLen (x ++ bytesAt s.mem D n).length)) s.mem · N gs) := by
  refine WP.seq (WP.mono (whole_ok v L hyo (h.mid hx) rfl) fun s' hj => ?_)
  exact padTail_ok v L hyo hj (by omega_arith) (by omega_arith) (hj.data_eq hyo G.fit)

omit G L hyo in
theorem bswap64_eq : X86_64.bswap64 = byteRev64 := rfl

omit G L hyo in
/-- `[8 r]₆₄` into `W + o`. -/
theorem be64Store_ok (s : State) (r : Reg) (_hr : r ≠ .rax) (o : Nat) (ho : o + 8 ≤ N) (h15 : s.gpr .r15 = W)
    (hw : Covers [⟨W, N⟩] s.wr) (hN : N < 2 ^ 64 := by decide) :
    ∃ s', runBlock isa (be64Store r o) s = some s' ∧
      s'.mem = s.mem.writeW (W + BitVec.ofNat 64 o) (byteRev64 (BitVec.ofNat 64 (8 * (s.gpr r).toNat))) ∧
      (∀ r', r' ≠ .rax → s'.gpr r' = s.gpr r') ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain w₁ := in_off hw ho hN
  refine ⟨_, by simp only [be64Store]; xrun [h15, w₁], ?_, ?_, ?_, ?_⟩
  · simp only [mem_setReg, mem_arithFlags, gpr_setReg, gpr_arithFlags, ite_true, times8_val, bswap64_eq]
  · intro r' hr'; simp [gpr_setReg, hr']
  all_goals rfl

/-- The lengths block of `rbx` and `rbp` bytes, absorbed, and left in `T`. -/
theorem lens_okL {H : Block} {s : State} (he : Env Ctx St W SP s N)
    (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H) :
    WP isa (lens v.callees yo) s fun s' => (Env Ctx St W SP s' N ∧
      blockAt s'.mem (Ctx + BitVec.ofNat 64 240) = H ∧
      blockAt s'.mem (St + BitVec.ofNat 64 yo) = ghashFrom H (blockAt s.mem (St + BitVec.ofNat 64 yo))
        [Spec.Gcm.ofBytes (lensBlock (s.gpr .rbx).toNat (s.gpr .rbp).toNat)] ∧
      Frame (tFrame St W SP yo gs) s.mem s'.mem) ∧
      s'.mem.readW (W + BitVec.ofNat 64 96) 64 = byteRev64 (BitVec.ofNat 64 (8 * (s.gpr .rbx).toNat)) ∧
      s'.mem.readW (W + BitVec.ofNat 64 104) 64 = byteRev64 (BitVec.ofNat 64 (8 * (s.gpr .rbp).toNat)) := by
  obtain ⟨s₁, run₁, hm₁, hg₁, hrd₁, hwr₁⟩ := be64Store_ok s .rbx (by decide) tO L.le he.r15 he.perm.w L.nlt
  obtain he₁ : Env Ctx St W SP s₁ N := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide)) hrd₁ hwr₁
  obtain ⟨s₂, run₂, hm₂, hg₂, hrd₂, hwr₂⟩ := be64Store_ok s₁ .rbp (by decide) (tO + 8) L.le he₁.r15
    he₁.perm.w L.nlt
  obtain he₂ : Env Ctx St W SP s₂ N := he₁.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide)) hrd₂ hwr₂
  refine WP.seq (WP.block_append (WP.of_runBlock ⟨s₁, run₁, WP.of_runBlock ⟨s₂, run₂, ?_⟩⟩))
  obtain hm : s₂.mem = (s.mem.writeW (W + BitVec.ofNat 64 96) (byteRev64 (BitVec.ofNat 64 (8 * (s.gpr .rbx).toNat)))).writeW
      (W + BitVec.ofNat 64 96 + BitVec.ofNat 64 8) (byteRev64 (BitVec.ofNat 64 (8 * (s.gpr .rbp).toNat))) := by
    rw [hm₂, hm₁, hg₁ _ (by decide), add_ofNat_assoc]; rfl
  obtain fT : Frame [⟨W + BitVec.ofNat 64 96, 16⟩] s.mem s₂.mem := by rw [hm]; exact Cmac.frame_store2 _ _ _
  obtain hT : bytesAt s₂.mem (W + BitVec.ofNat 64 96) 16 = lensBlock (s.gpr .rbx).toNat (s.gpr .rbp).toNat := by
    rw [hm, Cmac.bytesAt_store2, Proof.Gcm.le8_byteRev64, Proof.Gcm.le8_byteRev64, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Proof.Gcm.be64_mod, Proof.Gcm.be64_mod]; rfl
  obtain hY₂ : blockAt s₂.mem (St + BitVec.ofNat 64 yo) = blockAt s.mem (St + BitVec.ofNat 64 yo) :=
    blockAt_frame fT fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)
  obtain hH₂ : blockAt s₂.mem (Ctx + BitVec.ofNat 64 240) = H := by
    rw [blockAt_frame fT fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.ctx_w (by decide) L.le, hH]
  refine WP.mono (ghash1_ok v L hyo he₂ .r15 96 (.inr rfl) (P := W + BitVec.ofNat 64 96) (by rw [he₂.r15])
    (by decide) (L.st_w (by omega_arith) (.inr ⟨by decide, L.le⟩)) (L.w_gh G.fit (by decide) L.le)
    (L.stk_w L.le) (covers_left (he₂.perm.wC L.le L.nlt))) fun s₃ g => ?_
  obtain dT : ∀ d, 96 ≤ d → d + 8 ≤ 112 → ∀ r ∈ [⟨St + BitVec.ofNat 64 yo, 16⟩, ⟨W + BitVec.ofNat 64 512, gs⟩,
      below SP 8], (⟨W + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r := fun d h₁ h₂ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (L.st_w (by omega_arith) (.inr ⟨h₁, L.le (by omega_arith)⟩)).symm
    · exact L.w_gh G.fit (by omega_arith) (L.le (by omega_arith))
    · exact (L.stk_w (L.le (by omega_arith))).symm
  obtain e104 : W + BitVec.ofNat 64 96 + BitVec.ofNat 64 8 = W + BitVec.ofNat 64 104 := add_ofNat_assoc ..
  refine ⟨⟨g.env he₂, ?_, ?_, ?_⟩, ?_, ?_⟩
  rotate_left 3
  · have hsep : Mem.Sep (W + BitVec.ofNat 64 96) (64 / 8) (W + BitVec.ofNat 64 104) (64 / 8) :=
      Offset.sep _ (.inl (by decide)) (by decide) (by decide)
    rw [g.frame.readW (Region.contains_self _ _) (dT 96 (by decide) (by decide)) (by decide), hm, e104,
      Mem.readW_writeW_sep hsep (by decide), Mem.readW_writeW_self64]
  · rw [g.frame.readW (Region.contains_self _ _) (dT 104 (by decide) (by decide)) (by decide), hm, e104,
      Mem.readW_writeW_self64]
  · rw [blockAt_frame g.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact L.ctx_st (by decide) (by omega_arith)
      · exact L.ctx_gh G.fit (by decide)
      · exact (L.stk_ctx (by decide)).symm), hH₂]
  · have hb : blockAt s₂.mem (W + BitVec.ofNat 64 96) =
        Spec.Gcm.ofBytes (lensBlock (s.gpr .rbx).toNat (s.gpr .rbp).toNat) := by rw [blockAt, hT]
    rw [g.out, hY₂, hH₂, hb]
  · refine (fT.sub fun r hr => ?_).trans (gh_tFrame g.frame)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => h⟩

/-- The lengths block of `rbx` and `rbp` bytes, absorbed. -/
theorem lens_ok {H : Block} {s : State} (he : Env Ctx St W SP s N)
    (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H) :
    WP isa (lens v.callees yo) s fun s' => Env Ctx St W SP s' N ∧
      blockAt s'.mem (Ctx + BitVec.ofNat 64 240) = H ∧
      blockAt s'.mem (St + BitVec.ofNat 64 yo) = ghashFrom H (blockAt s.mem (St + BitVec.ofNat 64 yo))
        [Spec.Gcm.ofBytes (lensBlock (s.gpr .rbx).toNat (s.gpr .rbp).toNat)] ∧
      Frame (tFrame St W SP yo gs) s.mem s'.mem :=
  WP.mono (lens_okL v L hyo he hH) fun _ h => h.1

end

end VG.Proof.AesGcm.X86_64
