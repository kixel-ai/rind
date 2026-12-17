module

import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
import VerifiedGarbage.Proof.AesGcm.X86_64.Cmp
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.SealBody
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamVerify
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Facts

/-! ### `AesGcm.X86_64.Undo`, which this module and modules that import it used -/

section

/-!
# AES-GCM on x86-64: `oneUndo`

Untrusted: everything here is checked by Lean. When the tag is wrong, `open`
encrypts again the whole blocks `oneBlocks` decrypted, with `vg_aes_ctr32`
from the counter block at the state's start (`oneUndo_ok`), which `tag` left
there.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctr32)

/-- The blocks of `oneUndo`. -/
abbrev undoB1 : List Instr :=
  [.mov .rax (.mem (at_ .r15 tlenO)), .mov .rcx (.reg .rax), .alu .and .rcx (imm 15),
    .alu .sub .rax (.reg .rcx), .mov .rcx (.mem (at_ .r15 dataO)), .alu .sub .rcx (.reg .rax),
    .shift .shr .rax 4, .mov .r8 (.reg .rax), .alu .test .rax (.reg .rax)]
abbrev undoB2 : List Instr :=
  ([.mov .rdi (.reg .r13), .mov .rsi (.mem (at_ .r15 roundsO)), .mov .rdx (.reg .r14)] : List Instr) ++
    ptr .r9 .r15 scrO

theorem oneUndo_eq (c : Callees) : oneUndo c = .seq (.block undoB1) (.ite .e (.block [])
    (.seq (.block undoB2) (.call c.ctr.name c.ctr.code))) := rfl

/-- What `oneUndo` writes: the counter block, the whole blocks, the working
space and the stack. -/
abbrev undoFrame (W SP D : Addr) (q : Nat) : List Region :=
  [⟨W + BitVec.ofNat 64 16, 16⟩, ⟨D, 16 * q⟩, ⟨W + BitVec.ofNat 64 512, 2048⟩, below SP 8]

section
variable {Ctx W SP : Addr}

/-- The data's start and its number of whole blocks. -/
theorem undo1_ok {D : Addr} {n : Nat} (hn : n < 2 ^ 64) {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s)
    (htl : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 n)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (n / 16))) :
    WP isa (.block undoB1) s fun s₁ => s₁.gpr .rcx = D ∧ s₁.gpr .r8 = BitVec.ofNat 64 (n / 16) ∧
      s₁.zf = some (decide (n / 16 = 0)) ∧ (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r8 → s₁.gpr r = s.gpr r) ∧
      s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  have q₁ := he.perm.wR (show 192 + 8 ≤ 2560 by decide)
  have q₂ := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  have e15 := and15 (BitVec.ofNat 64 n)
  rw [toNat_ofNat_of_lt hn, imm_eq (by decide)] at e15
  have esub : BitVec.ofNat 64 n - BitVec.ofNat 64 (n % 16) = BitVec.ofNat 64 (16 * (n / 16)) := by
    rw [ofNat_sub (Nat.mod_le _ _) hn]; congr 1; omega_using []
  have ed : D + BitVec.ofNat 64 (16 * (n / 16)) - BitVec.ofNat 64 (16 * (n / 16)) = D := BitVec.add_sub_cancel _ _
  have h4 := shr4 (16 * (n / 16)) (by omega_using [hn])
  rw [show 16 * (n / 16) / 16 = n / 16 by omega_using []] at h4
  have hz := and_self_beq (show n / 16 < 2 ^ 64 by omega_using [hn])
  apply WP.of_runBlock
  refine ⟨_, by xrun [he.r15, q₁, q₂, htl, hdat, e15, esub, ed, h4], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg, gpr_arithFlags, gpr_setFlags, ed]
  · simp [gpr_setReg, gpr_arithFlags, gpr_setFlags, h4]
  · simp only [zf_arithFlags, gpr_setReg, gpr_setFlags, gpr_arithFlags, ite_true, h4, hz]
  · intro r a b c; simp [gpr_setReg, gpr_arithFlags, gpr_setFlags, a, b, c]
  all_goals simp [mem_arithFlags, mem_setReg, mem_setFlags, rd_arithFlags, rd_setReg, rd_setFlags, wr_arithFlags,
    wr_setReg, wr_setFlags]

variable (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

/-- The arguments of `oneUndo`'s call of `vg_aes_ctr32`. -/
theorem undo2_ok {R : Nat} {D : Addr} {n : Nat} {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s)
    (hR : RoundsAt s.mem W R) (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n) (hcx : s.gpr .rcx = D)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 (n / 16)) :
    WP isa (.block undoB2) s fun s₂ => CtrCall s₂ Ctx (W + BitVec.ofNat 64 16) D (W + BitVec.ofNat 64 512) R (n / 16) ∧
      Env Ctx (W + BitVec.ofNat 64 16) W SP s₂ ∧ s₂.mem = s.mem ∧ s₂.rd = s.rd ∧ s₂.wr = s.wr := by
  have h13 := he.r13; have h14 := he.r14; have h15 := he.r15
  have r₃ := he.perm.wR (show 176 + 8 ≤ 2560 by decide)
  have hR₁ : s.mem.readW (W + BitVec.ofNat 64 176) 64 = BitVec.ofNat 64 R := hR.1
  obtain ⟨s₂, run₂, hdi, hsi, hdx, h9, hg₂, hm₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa undoB2 s = some s₂ ∧
      s₂.gpr .rdi = Ctx ∧ s₂.gpr .rsi = BitVec.ofNat 64 R ∧ s₂.gpr .rdx = W + BitVec.ofNat 64 16 ∧
      s₂.gpr .r9 = W + BitVec.ofNat 64 512 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r9 → s₂.gpr r = s.gpr r) ∧ s₂.mem = s.mem ∧
      s₂.rd = s.rd ∧ s₂.wr = s.wr := by
    refine ⟨_, by xrun [h13, h14, h15, r₃, hR₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, h13]
    · simp [gpr_setReg, gpr_arithFlags, h15, hR₁]
    · simp [gpr_setReg, gpr_arithFlags, h14]
    · simp [gpr_setReg, gpr_arithFlags, h15, imm_eq, scrO]
    · intro r a b c d; simp [gpr_setReg, gpr_arithFlags, a, b, c, d]
    all_goals simp [mem_arithFlags, mem_setReg, rd_arithFlags, rd_setReg, wr_arithFlags, wr_setReg]
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  have he₂ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₂ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide) (by decide)) hrd₂ hwr₂
  have hk := he₂.rsp
  have hq : 16 * (n / 16) ≤ n := by omega_using []
  have hdq := (hd.of_eq hrd₂ hwr₂).take hq
  have hS : (⟨W + BitVec.ofNat 64 16, 16⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 512, 2048⟩ := by
    simpa using L.st_w (a := 0) (n := 16) (d := 512) (k := 2048) (by decide) (.inr ⟨by decide, by decide⟩)
  have kc : (⟨Ctx, 240⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 16, 16⟩ := by
    simpa using (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (d := 0) (n := 16) (by decide))
  have cd : (⟨W + BitVec.ofNat 64 16, 16⟩ : Region).Disjoint ⟨D, 16 * (n / 16)⟩ := by
    have := hdq.ok.st.sub_right (Lay.stSub (St := W + BitVec.ofNat 64 16) (d := 0) (n := 16) (by decide))
    simpa using this.symm
  have hcall : CtrCall s₂ Ctx (W + BitVec.ofNat 64 16) D (W + BitVec.ofNat 64 512) R (n / 16) := by
    refine ⟨hdi, hsi, hdx, by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide)]; exact hcx,
      by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide)]; exact h8, h9, hR.2,
      by have := hd.ok.wrap; omega_using [this], kc, hdq.ctx.sub_left (Region.sub_prefix (show 240 ≤ 256 by decide)),
      (L.cw'.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.wSub (by decide)),
      cd, hS, hdq.ok.w.sub_right (Lay.wSub (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk]; exact L.kc.sub_right (Region.sub_prefix (by decide))
    · rw [hk]; simpa using L.stk_st (a := 0) (n := 16) (by decide)
    · rw [hk]; exact hdq.ok.stk
    · rw [hk]; exact L.stk_w (by decide)
    · refine covers_cons ?_ (covers_cons ?_ (covers_cons hdq.ok.rd (covers_left (he₂.perm.wC (by decide)))))
      · exact fun a m' ⟨r, hr, hc'⟩ => by
          simp only [List.mem_singleton] at hr; subst hr
          exact he₂.perm.ctx a m' ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc' ⊢; omega_using [hc']⟩
      · simpa using covers_left (he₂.perm.stC (d := 0) (n := 16) (by decide))
    · exact covers_cons (by simpa using he₂.perm.stC (d := 0) (n := 16) (by decide))
        (covers_cons hdq.wr (he₂.perm.wC (by decide)))
  exact ⟨hcall, he₂, hm₂, hrd₂, hwr₂⟩

/-- `oneUndo`: counter mode over the whole blocks of the data, from the
counter block at the state's start. -/
theorem oneUndo_ok (c : Callees) (v : Proof.Aes.X86_64.Ctr32Impl) (hc : c.ctr = ⟨v.callee.name, v.callee.code⟩)
    {R : Nat} {D : Addr} {n : Nat} {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hR : RoundsAt s.mem W R)
    (htl : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 n)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (n / 16)))
    (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n) :
    WP isa (oneUndo c) s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame (undoFrame W SP D (n / 16)) s.mem s'.mem ∧
      blocksAt s'.mem D (n / 16) = ctr32 (ciphOf s.mem Ctx R) (blockAt s.mem (W + BitVec.ofNat 64 16))
        (blocksAt s.mem D (n / 16)) ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16) =
        Nat.repeat Spec.Gcm.inc32 (n / 16) (blockAt s.mem (W + BitVec.ofNat 64 16)) := by
  have hn := hd.ok.lt
  rw [oneUndo_eq]
  refine WP.seq (WP.mono (undo1_ok hn he htl hdat) fun s₁ ⟨hcx, h8, z₁, g₁, m₁, rd₁, wr₁⟩ => ?_)
  have he₁ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact g₁ _ (by decide) (by decide) (by decide)) rd₁ wr₁
  refine WP.ite (decide (n / 16 = 0)) (by simp only [eval, z₁]) (fun hz => ?_) (fun hz => ?_)
  · simp only [decide_eq_true_eq] at hz
    refine WP.block_nil ⟨he₁, rd₁, wr₁, by rw [m₁]; exact Frame.refl _ _, ?_, ?_⟩
    · rw [hz, m₁]; rfl
    · rw [hz, m₁]; rfl
  · simp only [decide_eq_false_iff_not] at hz
    refine WP.seq (WP.mono (undo2_ok L he₁ ⟨by rw [m₁]; exact hR.1, hR.2⟩ (hd.of_eq rd₁ wr₁) hcx h8)
      fun s₂ ⟨hcall, he₂, hm₂, hrd₂, hwr₂⟩ => ?_)
    have hk := he₂.rsp
    rw [hc]
    refine WP.mono (ctr_call v hcall) fun s₃ g => ?_
    refine ⟨he₂.of_saved g.saved g.rd g.wr, g.rd.trans (hrd₂.trans rd₁), g.wr.trans (hwr₂.trans wr₁), ?_, ?_, ?_⟩
    · rw [← m₁, ← hm₂, ← hk]; exact g.frame
    · rw [g.out, hm₂, m₁]
    · rw [g.ctr, hm₂, m₁]
end

theorem undo_B {W D SP : Addr} {n : Nat} {m m' : Mem} (h : Frame (undoFrame W SP D (n / 16)) m m') :
    Frame (oneFrameB W D SP n) m m' :=
  h.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨⟨W, 128⟩, by simp, Offset.sub_base W (by decide)⟩
    · exact ⟨⟨D, n⟩, by simp, Region.sub_prefix (by omega_using [])⟩
    · exact ⟨⟨W + BitVec.ofNat 64 240, 2320⟩, by simp, Offset.sub _ (by decide) (by decide)⟩
    · exact ⟨below SP 24, by simp, below_sub (by decide) (by decide)⟩

end VG.Proof.AesGcm.X86_64

end

end

/-!
# AES-GCM on x86-64: `vg_aes_gcm_open`

Untrusted: everything here is checked by Lean. A tag length `tagLenOk` does
not allow gives 0. Any other: `J₀` and the additional data (`oneAad`), the
whole blocks decrypted and absorbed (`oneBlocks`), the tag of the ciphertext
(`oneTag 112`), the received tag, read from `tag`, padded (`recv`) and
compared (`cmp 112`),
and if they match the rest decrypted (`oneCrypt`), and if not the whole
blocks encrypted again (`oneUndo`): GCM-AD (`open_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen ghashFrom ghash blocks
  ofBytes toBytes)
open VG.Proof.Gcm (Absorbed Ctr xorKs lensBlock padded)

section
variable {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

/-- `OneEntry`, after code that writes only the tag length's slot. -/
theorem OneEntry.keep {s₀ s s' : State} {A D : Addr} {n : Nat} (E : OneEntry s₀ Ctx W SP A D n s)
    (hg : ∀ r ∈ [Reg.r12, .rbp, .r13, .r14, .r15, .rsp], s'.gpr r = s.gpr r) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hf : Frame [⟨W + BitVec.ofNat 64 224, 8⟩] s.mem s'.mem) :
    OneEntry s₀ Ctx W SP A D n s' := by
  obtain kp : ∀ d, d + 8 ≤ 224 ∨ 232 ≤ d → d + 8 ≤ 2560 →
      s'.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 := fun d h h' =>
    hf.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (by omega_arith) h' (by decide)) (by decide)
  refine ⟨E.env.keep (fun r hr => ?_) hrd hwr, ⟨by rw [kp 176 (.inl (by decide)) (by decide)]; exact E.rounds.1,
    E.rounds.2⟩, by rw [kp 232 (.inr (by decide)) (by decide)]; exact E.aad,
    by rw [kp 184 (.inl (by decide)) (by decide)]; exact E.alen, by rw [kp 200 (.inl (by decide)) (by decide)]; exact E.dat,
    by rw [kp 208 (.inl (by decide)) (by decide)]; exact E.len, by rw [hg _ (by simp)]; exact E.r12,
    by rw [hg _ (by simp)]; exact E.rbp, by rw [hg _ (by simp)]; exact E.rsp,
    E.saved.frame hf (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by decide)) (by decide) (by decide)),
    E.frame.trans (hf.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by decide) (by decide)⟩), hrd.trans E.rd, hwr.trans E.wr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact hg _ (by simp)

end

/-- The entry of `open`, and the tag length kept at `W + 224`. -/
theorem openEntry_ok {s : State} {Ctx W SP Np A D : Addr} {nl al n : Nat}
    (C : OneCtx s 5 Ctx W SP Np A D nl al n) (hCtx : s.gpr .rdi = Ctx) (hSP : s.gpr .rsp = SP) (hA : s.gpr .r8 = A)
    (hD : stackArg s 0 = D) (hn : (stackArg s 1).toNat = n) (hW : s.mem.readW (SP + BitVec.ofNat 64 40) 64 = W) :
    WP isa (.block (oneEntry 40 ++ ([.mov .rbx (.mem (at_ .rsp 32)), .store (at_ .r15 tlO) .rbx] : List Instr))) s
      fun s₁ => OneEntry s Ctx W SP A D n s₁ ∧ s₁.gpr .rbx = stackArg s 3 ∧
        s₁.mem.readW (W + BitVec.ofNat 64 224) 64 = stackArg s 3 ∧ Frame [oneR W] s.mem s₁.mem := by
  have L := C.lay
  obtain a₄ := C.args 4 (by decide)
  refine WP.block_append (WP.mono (oneEntry_ok (by decide) C hCtx hSP hA hD hn hW a₄) fun s₁ E => ?_)
  obtain a₃ : InRegions (s₁.rd ++ s₁.wr) (SP + BitVec.ofNat 64 32) 8 := by rw [E.rd, E.wr]; exact C.args 3 (by omega_arith)
  obtain ht : s₁.mem.readW (SP + BitVec.ofNat 64 32) 64 = stackArg s 3 := by
    rw [E.frame.readW (r := ⟨SP + BitVec.ofNat 64 32, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      obtain hs : Region.Sub ⟨SP + BitVec.ofNat 64 32, 8⟩ ⟨SP + BitVec.ofNat 64 8, 8 * 5⟩ := by
        rw [show (32 : Nat) = 8 + 24 by rfl, ← add_ofNat_assoc]; exact Offset.sub_base _ (by decide)
      exact (C.dA.sub_left hs).sub_right (Lay.wSub (by decide))) (by decide), ← hSP]
    rfl
  obtain w₁ := E.env.perm.wW (show 224 + 8 ≤ 2560 by decide)
  obtain ⟨s₂, run₂, hbx₂, hg₂, hm₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa [.mov .rbx (.mem (at_ .rsp 32)),
      .store (at_ .r15 tlO) .rbx] s₁ = some s₂ ∧ s₂.gpr .rbx = stackArg s 3 ∧ (∀ r, r ≠ .rbx → s₂.gpr r = s₁.gpr r) ∧
      s₂.mem = s₁.mem.writeW (W + BitVec.ofNat 64 224) (stackArg s 3) ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [E.rsp, E.env.r15, a₃, w₁], ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, ht]
    · intro r a; simp [gpr_setReg, a]
    · simp [mem_setReg, gpr_setReg, ht]
    all_goals rfl
  obtain f₂ : Frame [⟨W + BitVec.ofNat 64 224, 8⟩] s₁.mem s₂.mem := by
    rw [hm₂]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine WP.of_runBlock ⟨s₂, run₂, E.keep L (fun r hr => hg₂ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hrd₂ hwr₂ f₂, hbx₂,
    by rw [hm₂, Mem.readW_writeW_self64], ?_⟩
  exact E.frame.trans (f₂.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by decide) (by decide)⟩)

/-- The key context at `Ctx` is one of kind `M`, and readable. -/
def CtxOk (M : Gcm.X86_64.Stitch.CtxMode) (Ctx : Addr) (s : State) : Prop :=
  M.ok s.mem Ctx ∧ Covers [⟨Ctx, M.len⟩] (s.rd ++ s.wr)

theorem CtxExt.ctxOk {M : Gcm.X86_64.Stitch.CtxMode} {Ctx St W SP D : Addr} {n : Nat} {s : State}
    (h : CtxExt M Ctx St W SP D n s) : CtxOk M Ctx s := ⟨h.ok, h.cov⟩

/-- What `open` needs of the code `tg` computing the tag of the ciphertext at
`W + 112`, with a key context of kind `M` and fewer than 16 bytes left: what
`oneTag 112` does (`oneTag_ok`). -/
def TagOk (M : Gcm.X86_64.Stitch.CtxMode) (tg : Prog isa) : Prop :=
  ∀ {Ctx W SP : Addr}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    ∀ {R : Nat} {D : Addr} {n N al : Nat} {H : Block} {x : List Byte} {s : State},
    x.length % 16 = 0 → Env Ctx (W + BitVec.ofNat 64 16) W SP s → blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H →
    RoundsAt s.mem W R → s.mem.readW (W + BitVec.ofNat 64 200) 64 = D →
    s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n → n < 16 →
    s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N → N < 2 ^ 64 →
    s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al →
    DataOk (W + BitVec.ofNat 64 16) W SP s D n → (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩ →
    CtxOk M Ctx s →
    WP isa tg s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧
      Frame (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP) s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) = blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 (blockAt s.mem (W + BitVec.ofNat 64 16)) ∧
      (Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H x →
        bytesAt s'.mem (W + BitVec.ofNat 64 112) 16 =
          toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
              zeros (padLen (x ++ bytesAt s.mem D n).length))))
            [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16))))

theorem tagOk_oneTag (v : GcmImpl) {M : Gcm.X86_64.Stitch.CtxMode} : TagOk M (oneTag v.callees uO) :=
  fun L _ _ _ _ _ _ _ _ hx he hH hR hdat hlen _ htl hN hal hd hDW _ =>
    oneTag_ok v L (o := 112) (.inr rfl) hx he hH hR hdat hlen htl hN hal hd hDW

/-- `TagOk`, and `P Ctx W R` of the state `tg` leaves: what the code after the
comparison may use besides (`CrOk`), such as a keystream block `tg` computed. -/
def TagOkP (M : Gcm.X86_64.Stitch.CtxMode) (P : Addr → Addr → Nat → State → Prop) (tg : Prog isa) : Prop :=
  ∀ {Ctx W SP : Addr}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    ∀ {R : Nat} {D : Addr} {n N al : Nat} {H : Block} {x : List Byte} {s : State},
    x.length % 16 = 0 → Env Ctx (W + BitVec.ofNat 64 16) W SP s → blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H →
    RoundsAt s.mem W R → s.mem.readW (W + BitVec.ofNat 64 200) 64 = D →
    s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n → n < 16 →
    s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N → N < 2 ^ 64 →
    s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al →
    DataOk (W + BitVec.ofNat 64 16) W SP s D n → (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩ →
    CtxOk M Ctx s →
    WP isa tg s fun s' => (Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧
      Frame (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP) s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) = blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 (blockAt s.mem (W + BitVec.ofNat 64 16)) ∧
      (Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H x →
        bytesAt s'.mem (W + BitVec.ofNat 64 112) 16 =
          toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
              zeros (padLen (x ++ bytesAt s.mem D n).length))))
            [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16))))) ∧
      P Ctx W R s'

/-- The property that holds of every state. -/
abbrev PTrue : Addr → Addr → Nat → State → Prop := fun _ _ _ _ => True

theorem TagOk.toP {M : Gcm.X86_64.Stitch.CtxMode} {tg : Prog isa} (h : TagOk M tg) : TagOkP M PTrue tg :=
  fun L _ _ _ _ _ _ _ _ hx he hH hR hdat hlen hn htl hN hal hd hDW X =>
    WP.mono (h L hx he hH hR hdat hlen hn htl hN hal hd hDW X) fun _ h => ⟨h, trivial⟩

/-- `P` is kept by the code between the tag and the end of `open` (the received
tag padded at `W + 240`, the computed one at `W + 256`, the result at
`W + 216`), which writes nothing else. -/
def PStable (P : Addr → Addr → Nat → State → Prop) : Prop :=
  ∀ {Ctx W SP : Addr} {R : Nat} {s s' : State}, Lay Ctx (W + BitVec.ofNat 64 16) W SP → (R = 10 ∨ R = 12 ∨ R = 14) →
    Frame [⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 16⟩, ⟨W + BitVec.ofNat 64 256, 16⟩] s.mem s'.mem →
    P Ctx W R s → P Ctx W R s'

theorem pStable_true : PStable PTrue := fun _ _ _ _ => trivial

theorem TagOkP.tagOk {M : Gcm.X86_64.Stitch.CtxMode} {P : Addr → Addr → Nat → State → Prop} {tg : Prog isa}
    (h : TagOkP M P tg) : TagOk M tg :=
  fun L _ _ _ _ _ _ _ _ hx he hH hR hdat hlen hn htl hN hal hd hDW X =>
    WP.mono (h L hx he hH hR hdat hlen hn htl hN hal hd hDW X) fun _ h => h.1

/-- What `open` needs of the code `cr` decrypting the `n` (fewer than 16) bytes
left at `D` when the tags match, from a state with `P`: what `oneCrypt` does
(`oneCrypt_ok`), but for the counter state. -/
def CrOk (P : Addr → Addr → Nat → State → Prop) (cr : Prog isa) : Prop :=
  ∀ {Ctx W SP : Addr}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    ∀ {R : Nat} {icb : Block} {P₀ : Nat} {D : Addr} {n : Nat} {s : State}, P₀ % 16 = 0 → n < 16 →
    Env Ctx (W + BitVec.ofNat 64 16) W SP s → RoundsAt s.mem W R → s.mem.readW (W + BitVec.ofNat 64 200) 64 = D →
    s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n → DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n →
    P Ctx W R s →
    WP isa cr s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧
      Frame (crFrame (W + BitVec.ofNat 64 16) W SP D n) s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (Ctr s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 64)
          (ciphOf s.mem Ctx R) icb P₀ →
        bytesAt s'.mem D n = xorKs (ciphOf s.mem Ctx R) icb P₀ (bytesAt s.mem D n))

theorem crOk_oneCrypt (v : GcmImpl) : CrOk PTrue (oneCrypt v.callees) :=
  fun L _ _ _ _ _ _ hP _ he hR hdat hlen hd _ =>
    WP.mono (oneCrypt_ok v L hP he hR hdat hlen hd) fun _ ⟨co, rd, wr⟩ => ⟨co.env, co.frame, rd, wr, co.out⟩

section
variable (v : GcmImpl) {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
  {M : Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M)
include L

omit L in
theorem ite_ofNat (p : Prop) [Decidable p] :
    (if p then 1 else 0 : BitVec 64) = BitVec.ofNat 64 (if p then 1 else 0) := by split <;> rfl

/-- After the comparison, from `s`: `k` is 1 if the tag of the ciphertext `T`
matches the received one, and 0 if not, in ZF and at `W + 216`; the counter
block kept, and the first one (after `J₀ = J`) at the state's start. -/
structure OpenMid (Ctx W SP : Addr) (J : Block) (k : Nat) (s s' : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s'
  frame : Frame (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP) s.mem s'.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  cb : blockAt s'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) =
    blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)
  zf : s'.zf = some (decide (k = 0))
  aux : s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k
  j : blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 J

/-- After the comparison, from `s` after `oneAad`: `k` is 1 if the tags match
and 0 if not, the whole blocks `X` decrypted from the counter block after
`J₀ = J`, the counter after them, and what `oneEnd` needs. -/
structure OpenFront (Ctx W SP : Addr) (R : Nat) (D : Addr) (n : Nat) (J : Block) (X : List Byte) (k : Nat)
    (s s' : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s'
  frame : Frame (oneFrameB W D SP n) s.mem s'.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  rounds : RoundsAt s'.mem W R
  tlen : s'.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 n
  dat : s'.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (n / 16))
  len : s'.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n - 16 * (n / 16))
  zf : s'.zf = some (decide (k = 0))
  aux : s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k
  j : blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 J
  cb : blockAt s'.mem (cbA W) = Nat.repeat inc32 (n / 16) (inc32 J)
  whole : bytesAt s'.mem D (16 * (n / 16)) = xorKs (ciphOf s'.mem Ctx R) (inc32 J) 0 X
  tail : bytesAt s'.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) =
    bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16))
  ciph : ciphOf s'.mem Ctx R = ciphOf s.mem Ctx R

/-- The tag of the ciphertext (`x`, absorbed, then the `n` bytes at `D`, of `N`
in all), compared with the received one. -/
theorem openCheckA_ok {tg : Prog isa} {P : Addr → Addr → Nat → State → Prop} (htg : TagOkP M P tg)
    (hPs : PStable P) {R t : Nat} {D : Addr} {n N al : Nat} {H J : Block}
    {x : List Byte} (hx16 : x.length % 16 = 0) {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hR : RoundsAt s.mem W R) (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D)
    (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n)
    (hN₁ : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (htl : s.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (h1 : 1 ≤ t) (h16 : t ≤ 16)
    (hd : DataOk (W + BitVec.ofNat 64 16) W SP s D n) (hDW : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩)
    (habs : Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H x)
    (hj : blockAt s.mem (W + BitVec.ofNat 64 16) = J) {Tp : Addr}
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨Tp, t⟩] (s.rd ++ s.wr)) (oT : OutWS W SP ⟨Tp, t⟩)
    (oA : OutWS W SP ⟨SP + BitVec.ofNat 64 24, 8⟩) (X : CtxOk M Ctx s)
    (hn16 : n < 16) :
    WP isa (.seq tg
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv
      (.seq (cmp uO)
        (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)]))))) s
      fun s' => OpenMid Ctx W SP J (if (toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
          zeros (padLen (x ++ bytesAt s.mem D n).length))))
        [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R J)).take t = bytesAt s.mem Tp t then 1 else 0) s s' ∧
        P Ctx W R s' := by
  have hlt := hd.lt
  have hR' := hR.2
  -- The tag.
  refine WP.seq (WP.mono (htg L (al := al) hx16 he hH hR hdat hlen hn16 hN₁ hN hal hd hDW X)
    fun s₃ ⟨⟨he₃, f₃, hrd₃, hwr₃, hcb₃, hj₃, hq⟩, hP₃⟩ => ?_)
  obtain hT₃ := hq habs
  rw [hj] at hT₃
  generalize hT : toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
    zeros (padLen (x ++ bytesAt s.mem D n).length)))) [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R J) = T
    at hT₃ ⊢
  obtain f₃' := wFrame_one (D := D) (n := n) (.inr rfl) f₃
  obtain kp₃ : ∀ d, (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      s₃.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd' => f₃'.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (kept_oneFrame L hDW hd')
      (by decide)
  obtain hTp₃ : bytesAt s₃.mem Tp t = bytesAt s.mem Tp t :=
    bytesAt_frame f₃ (oT.tagFrame (o := 112) (by decide)) (by omega_arith)
  obtain hTa₃ : s₃.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp := by
    rw [f₃.readW (r := ⟨SP + BitVec.ofNat 64 24, 8⟩) (Region.contains_self _ _) (oA.tagFrame (o := 112) (by decide))
      (by decide), hTa]
  obtain htl₃ : s₃.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t := by
    rw [kp₃ 224 (.inr ⟨by decide, by decide⟩)]; exact htl
  obtain q₁ := he₃.perm.wR (show 224 + 8 ≤ 2560 by decide)
  obtain q₂ : InRegions (s₃.rd ++ s₃.wr) (SP + BitVec.ofNat 64 24) 8 := by rw [hrd₃, hwr₃]; exact hTar
  obtain ⟨s₄, run₄, hbx₄, hsi₄, hg₄, hm₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa [.mov .rbx (.mem (at_ .r15 tlO)),
      .mov .rsi (.mem (at_ .rsp 24))] s₃ = some s₄ ∧ s₄.gpr .rbx = BitVec.ofNat 64 t ∧ s₄.gpr .rsi = Tp ∧
      (∀ r, r ≠ .rbx → r ≠ .rsi → s₄.gpr r = s₃.gpr r) ∧ s₄.mem = s₃.mem ∧ s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
    refine ⟨_, by xrun [he₃.r15, he₃.rsp, q₁, q₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, htl₃]
    · simp [gpr_setReg, hTa₃]
    · intro r a b; simp [gpr_setReg, a, b]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₄, run₄, ?_⟩)
  obtain he₄ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₄ := he₃.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₄ _ (by decide) (by decide)) hrd₄ hwr₄
  -- The received tag, padded.
  refine WP.seq (WP.mono (WP.with_rdwr (recv_ok he₄ hbx₄ h1 h16 hsi₄
    (by rw [hrd₄, hrd₃, hwr₄, hwr₃]; exact hTr) (oT _ (.inl (Lay.wSub (by decide))))))
    fun s₅ ⟨⟨he₅, hr₅, f₅, hbx₅⟩, hrd₅, hwr₅⟩ => ?_)
  rw [hbx₄] at hbx₅
  refine WP.seq (WP.mono (WP.with_rdwr (cmp_ok L (by decide) (o := 112) (.inr rfl) he₅ hbx₅ h1 h16 (length_bytesAt _ _ _) hr₅))
    fun s₆ ⟨⟨he₆, hax₆, f₆⟩, hrd₆, hwr₆⟩ => ?_)
  obtain d256 : ∀ r ∈ [(⟨W + BitVec.ofNat 64 256, 16⟩ : Region)], (⟨W + BitVec.ofNat 64 112, 16⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inl (by decide)) (by decide) (by decide)
  obtain hU : bytesAt s₅.mem (W + BitVec.ofNat 64 112) t = T.take t := by
    rw [bytesAt_take _ _ h16, bytesAt_frame f₅ d256 (by decide), hm₄, hT₃]
  rw [hU, hm₄, hTp₃, ite_ofNat] at hax₆
  generalize hk : (if T.take t = bytesAt s.mem Tp t then 1 else 0) = k at hax₆
  obtain hk1 : k < 2 ^ 64 := by rw [← hk]; split <;> decide
  -- The result kept at `W + 216`.
  obtain w₇ := he₆.perm.wW (show 216 + 8 ≤ 2560 by decide)
  obtain ⟨s₇, run₇, hz₇, hg₇, hm₇, hrd₇, hwr₇⟩ : ∃ s₇, runBlock isa [.store (at_ .r15 auxO) .rax,
      .alu .test .rax (.reg .rax)] s₆ = some s₇ ∧ s₇.zf = some (decide (k = 0)) ∧ (∀ r, s₇.gpr r = s₆.gpr r) ∧
      s₇.mem = s₆.mem.writeW (W + BitVec.ofNat 64 216) (BitVec.ofNat 64 k) ∧ s₇.rd = s₆.rd ∧ s₇.wr = s₆.wr := by
    refine ⟨_, by xrun [he₆.r15, w₇], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [zf_arithFlags, gpr_setReg, ite_true, hax₆, mem_setReg]
      exact congrArg some (and_self_beq hk1)
    · intro r; simp [gpr_arithFlags, gpr_setReg]
    · simp [mem_arithFlags, mem_setReg, hax₆]
    all_goals simp [rd_arithFlags, rd_setReg, wr_arithFlags, wr_setReg]
  refine WP.of_runBlock ⟨s₇, run₇, ?_⟩
  obtain he₇ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₇ := he₆.keep (fun r _ => hg₇ r) hrd₇ hwr₇
  obtain g₇ : Frame [⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 16⟩, ⟨W + BitVec.ofNat 64 256, 16⟩]
      s₃.mem s₇.mem := by
    obtain g₅ := f₅.mono (rs' := [⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 16⟩,
      ⟨W + BitVec.ofNat 64 256, 16⟩]) fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp
    obtain g₆ := f₆.mono (rs' := [⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 16⟩,
      ⟨W + BitVec.ofNat 64 256, 16⟩]) fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp
    rw [hm₄] at g₅
    rw [hm₇]
    exact (g₅.trans g₆).writeW (r := ⟨W + BitVec.ofNat 64 216, 8⟩) (by simp) _ (Region.contains_self _ _)
  obtain f₇ : Frame (wFrame W SP) s₃.mem s₇.mem := g₇.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact w_wFrame (.inr (.inl ⟨by decide, by decide⟩))
    · exact w_wFrame (.inr (.inr ⟨by decide, by decide⟩))
    · exact w_wFrame (.inr (.inr ⟨by decide, by decide⟩))
  obtain F₇ : Frame (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP) s.mem s₇.mem := f₃.trans (wFrame_cons f₇)
  obtain hcb₇ : blockAt s₇.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) =
      blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) := by
    rw [blockAt_frame g₇ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [add_ofNat_assoc]
      rcases hr with rfl | rfl | rfl <;> exact L.w_w (.inl (by decide)) (by decide) (by decide)), hcb₃]
  obtain hj₇ : blockAt s₇.mem (W + BitVec.ofNat 64 16) = inc32 J := by
    rw [blockAt_frame g₇ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact L.w_w (.inl (by decide)) (by decide) (by decide)), hj₃, hj]
  obtain hrd₇' : s₇.rd = s.rd := hrd₇.trans (hrd₆.trans (hrd₅.trans (hrd₄.trans hrd₃)))
  obtain hwr₇' : s₇.wr = s.wr := hwr₇.trans (hwr₆.trans (hwr₅.trans (hwr₄.trans hwr₃)))
  obtain hax₇ : s₇.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k := by
    rw [hm₇, Mem.readW_writeW_self64]
  subst hk hT
  exact ⟨⟨he₇, F₇, hrd₇', hwr₇', hcb₇, hz₇, hax₇, hj₇⟩, hPs L hR' g₇ hP₃⟩

omit L in
theorem WP.seq6 {a b c d e f T : Prog isa} {s : State} {P Q : State → Prop}
    (h : WP isa (.seq a (.seq b (.seq c (.seq d (.seq e f))))) s P) (k : ∀ s', P s' → WP isa T s' Q) :
    WP isa (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f T)))))) s Q :=
  WP.seq (WP.mono (WP.seq_iff.mp h) fun _ h => WP.seq5 h k)

omit L in
/-- After the comparison, in any mode: `bad` if the tags differ (`k = 0`),
`good` if they match, each leaving `Fail` or `Good` of the memory and
writing only regions apart from the result at `W + 216`, and the result
loaded. -/
theorem openEndG_ok {bad good : Prog isa} {rsB rsG : List Region} {Fail Good : Mem → Prop} {k : Nat} {s : State}
    (hz : s.zf = some (decide (k = 0))) (hax : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k)
    (hbad : k = 0 → WP isa bad s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ Frame rsB s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Fail s'.mem)
    (hgood : k ≠ 0 → WP isa good s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ Frame rsG s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Good s'.mem)
    (dB : ∀ r ∈ rsB, (⟨W + BitVec.ofNat 64 216, 8⟩ : Region).Disjoint r)
    (dG : ∀ r ∈ rsG, (⟨W + BitVec.ofNat 64 216, 8⟩ : Region).Disjoint r) :
    WP isa (.seq (.ite .e bad good) (.block [.mov .rax (.mem (at_ .r15 auxO))])) s fun s' =>
      Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.gpr .rax = BitVec.ofNat 64 k ∧
      (k = 0 → Frame rsB s.mem s'.mem ∧ Fail s'.mem) ∧ (k ≠ 0 → Frame rsG s.mem s'.mem ∧ Good s'.mem) := by
  refine WP.seq (WP.mono (Q := fun (s₈ : State) => Env Ctx (W + BitVec.ofNat 64 16) W SP s₈ ∧ s₈.rd = s.rd ∧
      s₈.wr = s.wr ∧ s₈.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k ∧
      (k = 0 → Frame rsB s.mem s₈.mem ∧ Fail s₈.mem) ∧ (k ≠ 0 → Frame rsG s.mem s₈.mem ∧ Good s₈.mem))
    (WP.ite (decide (k = 0)) (eval_e hz) (fun ht => ?_) (fun hf => ?_)) fun s₈ h₈ => ?_)
  · have h0 : k = 0 := by simpa using ht
    exact WP.mono (hbad h0) fun s₈ ⟨he₈, f₈, rd₈, wr₈, F₈⟩ => ⟨he₈, rd₈, wr₈,
      by rw [f₈.readW (r := ⟨W + BitVec.ofNat 64 216, 8⟩) (w := 64) (Region.contains_self _ _) dB (by decide), hax],
      fun _ => ⟨f₈, F₈⟩, fun h => absurd h0 h⟩
  · have h0 : k ≠ 0 := by simpa using hf
    exact WP.mono (hgood h0) fun s₈ ⟨he₈, f₈, rd₈, wr₈, G₈⟩ => ⟨he₈, rd₈, wr₈,
      by rw [f₈.readW (r := ⟨W + BitVec.ofNat 64 216, 8⟩) (w := 64) (Region.contains_self _ _) dG (by decide), hax],
      fun h => absurd h h0, fun _ => ⟨f₈, G₈⟩⟩
  obtain ⟨he₈, hrd₈, hwr₈, hax₈, hF₈, hG₈⟩ := h₈
  obtain q₉ := he₈.perm.wR (show 216 + 8 ≤ 2560 by decide)
  refine WP.run (Q := fun s₉ => s₉.gpr .rax = BitVec.ofNat 64 k ∧ (∀ r, r ≠ .rax → s₉.gpr r = s₈.gpr r) ∧
      s₉.mem = s₈.mem ∧ s₉.rd = s₈.rd ∧ s₉.wr = s₈.wr)
    ⟨_, by xrun [he₈.r15, q₉], by simp [gpr_setReg, hax₈], fun r hr => by simp [gpr_setReg, hr], by rfl, by rfl, by rfl⟩
    fun s₉ ⟨hax₉, hg₉, hm₉, hrd₉, hwr₉⟩ => ?_
  exact ⟨he₈.keep (fun r hr => hg₉ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide)) hrd₉ hwr₉, by rw [hrd₉, hrd₈], by rw [hwr₉, hwr₈], hax₉,
    fun h => by rw [hm₉]; exact hF₈ h, fun h => by rw [hm₉]; exact hG₈ h⟩

/-- After the comparison: the rest decrypted if the tags match (`k ≠ 0`), and
the whole blocks (`X` before `oneBlocks`) encrypted again if not, and the
result. -/
theorem openEnd_ok {P : Addr → Addr → Nat → State → Prop} {cr : Prog isa} (hcr : CrOk P cr)
    {R n k : Nat} {D : Addr} {J : Block} {X : List Byte} {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hR : RoundsAt s.mem W R)
    (htl : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 n)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (n / 16)))
    (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n - 16 * (n / 16)))
    (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n)
    (hz : s.zf = some (decide (k = 0))) (hax : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 k)
    (hj : blockAt s.mem (W + BitVec.ofNat 64 16) = inc32 J)
    (hcb : blockAt s.mem (cbA W) = Nat.repeat inc32 (n / 16) (inc32 J))
    (hw : bytesAt s.mem D (16 * (n / 16)) = xorKs (ciphOf s.mem Ctx R) (inc32 J) 0 X) (hP : P Ctx W R s) :
    WP isa (.seq (.ite .e (oneUndo v.callees) cr) (.block [.mov .rax (.mem (at_ .r15 auxO))])) s
      fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ Frame (oneFrameB W D SP n) s.mem s'.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.gpr .rax = BitVec.ofNat 64 k ∧
        bytesAt s'.mem D n = if k = 0 then X ++ bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16))
          else xorKs (ciphOf s.mem Ctx R) (inc32 J) 0
            (X ++ bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16))) := by
  have hlt := hd.ok.lt
  have hD := hd.ok.w
  obtain hq : 16 * (n / 16) ≤ n := by omega_arith
  obtain hXl : X.length = 16 * (n / 16) := by
    have := congrArg List.length hw; rw [length_bytesAt, Proof.Gcm.length_xorKs] at this; omega_arith
  obtain hdw := hd.drop hq
  obtain split : ∀ m : Mem, bytesAt m D n =
      bytesAt m D (16 * (n / 16)) ++ bytesAt m (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    fun m => by rw [← bytesAt_add, Nat.add_sub_cancel' hq]
  refine WP.mono (openEndG_ok (rsB := undoFrame W SP D (n / 16))
    (rsG := crFrame (W + BitVec.ofNat 64 16) W SP (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)))
    (Fail := fun m => bytesAt m D n = X ++ bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)))
    (Good := fun m => bytesAt m D n = xorKs (ciphOf s.mem Ctx R) (inc32 J) 0
      (X ++ bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)))) hz hax ?_ ?_ ?_ ?_)
    fun s' ⟨he', rd', wr', ax', hF, hG⟩ => ⟨he', ?_, rd', wr', ax', ?_⟩
  · -- The tags differ: the whole blocks encrypted again.
    intro _
    refine WP.mono (oneUndo_ok L v.callees v.ctr rfl he hR htl hdat hd) fun s₈ ⟨he₈, rd₈, wr₈, f₈, o₈, c₈⟩ =>
      ⟨he₈, f₈, rd₈, wr₈, ?_⟩
    obtain cw := Proof.Gcm.ctr_whole (ks := W + BitVec.ofNat 64 16) (icb := inc32 J) (n := 0)
      ⟨hj, fun h => absurd rfl h⟩ rfl o₈ c₈
    obtain ht₈ : bytesAt s₈.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) =
        bytesAt s.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) := by
      refine bytesAt_frame f₈ (fun r hr => ?_) (by omega_arith)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simpa using hdw.ok.st.sub_right (Lay.stSub (St := W + BitVec.ofNat 64 16) (d := 0) (n := 16) (by decide))
      · simpa using Offset.disjoint D (d := 16 * (n / 16)) (n := n - 16 * (n / 16)) (e := 0) (k := 16 * (n / 16))
          (.inr (by omega_arith)) (by omega_arith) (by omega_arith)
      · exact hdw.ok.w.sub_right (Lay.wSub (by decide))
      · exact hdw.ok.stk.symm
    show bytesAt s₈.mem D n = _
    rw [split s₈.mem, cw.1, hw, ← Proof.Gcm.gctr_eq, ← Proof.Gcm.gctr_eq, Proof.Gcm.gctr_gctr, ht₈]
  · -- The tags match: the rest decrypted.
    intro _
    refine WP.mono (hcr L (icb := inc32 J) (P₀ := 16 * (n / 16)) (by omega_arith) (by omega_arith) he hR hdat hlen
        hdw hP)
      fun s₈ ⟨cenv, cframe, rd₈, wr₈, cout⟩ => ⟨cenv, cframe, rd₈, wr₈, ?_⟩
    obtain out := cout ⟨by rw [hcb]; congr 1; omega_arith, fun h => absurd (by omega_arith) h⟩
    show bytesAt s₈.mem D n = _
    rw [split s₈.mem, bytesAt_frame cframe (pre_crFrame hd.ok hq) (by omega_arith), hw, out,
      Proof.Gcm.xorKs_append, hXl, Nat.zero_add]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact L.w_w (.inr (by decide)) (by decide) (by decide)
    · exact ((hD.sub_left (Region.sub_prefix hq)).sub_right (Lay.wSub (by decide))).symm
    · exact L.w_w (.inl (by decide)) (by decide) (by decide)
    · exact (L.stk_w (by decide)).symm
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hdw.ok.w.sub_right (Lay.wSub (by decide))).symm
    · exact (L.st_w (a := 48) (n := 32) (d := 216) (k := 8) (by decide) (.inr ⟨by decide, by decide⟩)).symm
    · exact L.w_w (.inl (by decide)) (by decide) (by decide)
    · exact (L.stk_w (by decide)).symm
  · by_cases h0 : k = 0
    · exact undo_B (hF h0).1
    · exact oneFrame_B hq (crFrame_one (hG h0).1)
  · by_cases h0 : k = 0
    · simp only [h0, ↓reduceIte]; exact (hF h0).2
    · simp only [h0, ↓reduceIte]; exact (hG h0).2

/-- After `oneAad`: the whole blocks decrypted and absorbed, and the tag of the
ciphertext compared with the received one. -/
theorem openFrontP_ok {tg : Prog isa} {P : Addr → Addr → Nat → State → Prop} (htg : TagOkP M P tg)
    (hPs : PStable P) {R t : Nat} {D : Addr} {n al : Nat} {H J : Block}
    {a : List Byte} {s : State}
    (h : ObPre M Ctx W SP R D n s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (htl : s.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (h1 : 1 ≤ t) (h16 : t ≤ 16)
    (habs : Absorbed s.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H (a ++ zeros (padLen a.length)))
    (hj : blockAt s.mem (W + BitVec.ofNat 64 16) = J) (hcb : blockAt s.mem (cbA W) = inc32 J) {Tp : Addr}
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨Tp, t⟩] (s.rd ++ s.wr)) (oT : OutWDS W D SP n ⟨Tp, t⟩)
    (oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩) :
    WP isa (.seq (oneBlocks B.dec) (.seq tg
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv
      (.seq (cmp uO)
        (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)])))))) s
      fun s' => OpenFront Ctx W SP R D n J (bytesAt s.mem D (16 * (n / 16)))
        (if (toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s.mem D n))))
          [ofBytes (lensBlock al n)] ^^^ ciphOf s.mem Ctx R J)).take t = bytesAt s.mem Tp t then 1 else 0) s s' ∧
        P Ctx W R s' := by
  have hD := h.data.ok.w
  have hlt := h.data.ok.lt
  have hR := h.rounds.2
  obtain hq : 16 * (n / 16) ≤ n := by omega_arith
  obtain hxa : (a ++ zeros (padLen a.length)).length % 16 = 0 := by
    simp only [List.length_append, Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _
  refine WP.seq (WP.mono (oneBlocksD_ok L B h) fun s₃ ⟨P, o₁, o₂, o₃⟩ => ?_)
  obtain ⟨f₃, hR₃, hH₃, hc₃, hJ₃, hw₃, ct₃, ab₃, ht₃⟩ := ob_facts L h P.frame hH hcb habs hxa o₁ o₂
    (Z := bytesAt s.mem D (16 * (n / 16))) (by rw [length_bytesAt]; omega_arith)
    (by rw [o₃, show (Ctx + 240 : Addr) = Ctx + BitVec.ofNat 64 240 from rfl, hH, Proof.Gcm.blocksAt_eq])
  obtain split : ∀ m : Mem, bytesAt m D n =
      bytesAt m D (16 * (n / 16)) ++ bytesAt m (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    fun m => by rw [← bytesAt_add, Nat.add_sub_cancel' hq]
  obtain hdw := (h.data.of_eq P.rd P.wr).drop hq
  obtain hlen₃ : s₃.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n - 16 * (n / 16)) := by
    rw [P.len]; congr 1; omega_arith
  obtain kp₃ : ∀ d, (128 ≤ d ∧ d + 8 ≤ 192) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      s₃.mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd => f₃.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (kept_oneFrameB L hD h.t_w hd)
      (by decide)
  obtain hT₃ : bytesAt s₃.mem Tp t = bytesAt s.mem Tp t := bytesAt_frame f₃ oT.oneFrameB (by omega_arith)
  obtain hTa₃ : s₃.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp := by
    rw [f₃.readW (r := ⟨SP + BitVec.ofNat 64 24, 8⟩) (Region.contains_self _ _) oA.oneFrameB (by decide), hTa]
  obtain hX : (a ++ zeros (padLen a.length) ++ bytesAt s.mem D (16 * (n / 16))).length % 16 = 0 := by
    rw [List.length_append, length_bytesAt]; omega_arith
  obtain X₃ : CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) s₃ :=
    (h.ext.keep P.rd P.wr f₃ fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h.ext.cw.sub_right (Region.sub_prefix (by decide))
      · exact h.ext.cw.sub_right (Lay.wSub (by decide))
      · exact h.ext.cw.sub_right (Lay.wSub (by decide))
      · exact h.ext.cd
      · exact h.ext.ct.symm).sub (Offset.sub_base D (by omega_arith))
  refine WP.mono (openCheckA_ok L htg hPs (x := a ++ zeros (padLen a.length) ++ bytesAt s.mem D (16 * (n / 16))) (N := n)
    hX P.env hH₃ hR₃ P.dat hlen₃ P.tlen hlt (by rw [kp₃ 184 (.inl ⟨by decide, by decide⟩)]; exact hal)
    (by rw [kp₃ 224 (.inr ⟨by decide, by decide⟩)]; exact htl) h1 h16 hdw.ok hdw.ok.w ab₃ (hJ₃.trans hj) hTa₃
    (by rw [P.rd, P.wr]; exact hTar) (by rw [P.rd, P.wr]; exact hTr) oT.ws oA.ws X₃.ctxOk (by omega_arith)) fun s₇ MP => ?_
  obtain ⟨M, hP₇⟩ := MP
  obtain eT : a ++ zeros (padLen a.length) ++ bytesAt s.mem D (16 * (n / 16)) ++
      bytesAt s₃.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) =
      a ++ zeros (padLen a.length) ++ bytesAt s.mem D n := by
    rw [ht₃, List.append_assoc, ← split]
  rw [eT, padded_eq, hc₃, hT₃] at M
  obtain F₇' := wFrame_one (D := D + BitVec.ofNat 64 (16 * (n / 16))) (n := n - 16 * (n / 16)) (.inr rfl) M.frame
  obtain kp₇ : ∀ d, (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      s₇.mem.readW (W + BitVec.ofNat 64 d) 64 = s₃.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd' => F₇'.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _)
      (kept_oneFrame L hdw.ok.w hd') (by decide)
  obtain dC : ∀ r ∈ (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP), (⟨Ctx, 256⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.kc.symm
  obtain dD : ∀ r ∈ (⟨W + BitVec.ofNat 64 112, 16⟩ :: wFrame W SP), (⟨D, n⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact h.data.ok.stk.symm
  obtain hc₇ : ciphOf s₇.mem Ctx R = ciphOf s₃.mem Ctx R := ciph_frame M.frame dC hR
  obtain hp₇ : bytesAt s₇.mem D (16 * (n / 16)) = bytesAt s₃.mem D (16 * (n / 16)) :=
    bytesAt_frame M.frame (fun r hr => (dD r hr).sub_left (Region.sub_prefix hq)) (by omega_arith)
  obtain ht₇ : bytesAt s₇.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) =
      bytesAt s₃.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    bytesAt_frame M.frame (fun r hr => (dD r hr).sub_left (Offset.sub_base D (by omega_arith))) (by omega_arith)
  refine ⟨⟨M.env, oneB_trans f₃ (oneFrame_B hq F₇'), M.rd.trans P.rd, M.wr.trans P.wr,
    ⟨by rw [kp₇ 176 (.inl ⟨by decide, by decide⟩)]; exact hR₃.1, hR⟩,
    by rw [kp₇ 192 (.inl ⟨by decide, by decide⟩)]; exact P.tlen,
    by rw [kp₇ 200 (.inl ⟨by decide, by decide⟩)]; exact P.dat,
    by rw [kp₇ 208 (.inl ⟨by decide, by decide⟩)]; exact hlen₃, M.zf, M.aux, M.j,
    by rw [M.cb, ct₃.1]; congr 1; omega_arith, by rw [hp₇, hw₃, hc₇, hc₃], ht₇.trans ht₃, hc₇.trans hc₃⟩, hP₇⟩

/-- `openFrontP_ok` for `TagOk`. -/
theorem openFront_ok {tg : Prog isa} (htg : TagOk M tg) {R t : Nat} {D : Addr} {n al : Nat} {H J : Block}
    {a : List Byte} {s : State}
    (h : ObPre M Ctx W SP R D n s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (htl : s.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (h1 : 1 ≤ t) (h16 : t ≤ 16)
    (habs : Absorbed s.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H (a ++ zeros (padLen a.length)))
    (hj : blockAt s.mem (W + BitVec.ofNat 64 16) = J) (hcb : blockAt s.mem (cbA W) = inc32 J) {Tp : Addr}
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨Tp, t⟩] (s.rd ++ s.wr)) (oT : OutWDS W D SP n ⟨Tp, t⟩)
    (oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩) :
    WP isa (.seq (oneBlocks B.dec) (.seq tg
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv
      (.seq (cmp uO)
        (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)])))))) s
      (OpenFront Ctx W SP R D n J (bytesAt s.mem D (16 * (n / 16)))
        (if (toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s.mem D n))))
          [ofBytes (lensBlock al n)] ^^^ ciphOf s.mem Ctx R J)).take t = bytesAt s.mem Tp t then 1 else 0) s) :=
  WP.mono (openFrontP_ok L B htg.toP pStable_true h hH hal htl h1 h16 habs hj hcb hTa hTar hTr oT oA) fun _ h => h.1

/-- After `oneAad`: the whole blocks decrypted and absorbed, the tag of the
ciphertext compared with the received one, and the data decrypted if they
match, or kept if not. -/
theorem openBody_ok {tg : Prog isa} {P : Addr → Addr → Nat → State → Prop} (htg : TagOkP M P tg) (hPs : PStable P)
    {cr : Prog isa} (hcr : CrOk P cr) {R t : Nat} {D : Addr} {n al : Nat} {H J : Block}
    {a : List Byte} {s : State}
    (h : ObPre M Ctx W SP R D n s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (htl : s.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (h1 : 1 ≤ t) (h16 : t ≤ 16)
    (habs : Absorbed s.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H (a ++ zeros (padLen a.length)))
    (hj : blockAt s.mem (W + BitVec.ofNat 64 16) = J) (hcb : blockAt s.mem (cbA W) = inc32 J) {Tp : Addr}
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = Tp) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨Tp, t⟩] (s.rd ++ s.wr)) (oT : OutWDS W D SP n ⟨Tp, t⟩)
    (oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩) :
    WP isa (.seq (oneBlocks B.dec) (.seq tg
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv
      (.seq (cmp uO)
      (.seq (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)])
      (.seq (.ite .e (oneUndo v.callees) cr)
        (.block [.mov .rax (.mem (at_ .r15 auxO))])))))))) s fun s' =>
      Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ Frame (oneFrameB W D SP n) s.mem s'.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧
      let T := toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s.mem D n))))
        [ofBytes (lensBlock al n)] ^^^ ciphOf s.mem Ctx R J)
      s'.gpr .rax = BitVec.ofNat 64 (if T.take t = bytesAt s.mem Tp t then 1 else 0) ∧
      bytesAt s'.mem D n = if T.take t = bytesAt s.mem Tp t then xorKs (ciphOf s.mem Ctx R) (inc32 J) 0 (bytesAt s.mem D n)
        else bytesAt s.mem D n := by
  obtain hq : 16 * (n / 16) ≤ n := by omega_arith
  obtain split : ∀ m : Mem, bytesAt m D n =
      bytesAt m D (16 * (n / 16)) ++ bytesAt m (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    fun m => by rw [← bytesAt_add, Nat.add_sub_cancel' hq]
  refine WP.seq6 (openFrontP_ok L B htg hPs h hH hal htl h1 h16 habs hj hcb hTa hTar hTr oT oA) fun s₇ FP => ?_
  obtain ⟨F, hP₇⟩ := FP
  generalize hT : toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s.mem D n))))
    [ofBytes (lensBlock al n)] ^^^ ciphOf s.mem Ctx R J) = T at F ⊢
  generalize hk : (if T.take t = bytesAt s.mem Tp t then 1 else 0) = k at F
  refine WP.mono (openEnd_ok v L hcr F.env F.rounds F.tlen F.dat F.len (h.data.of_eq F.rd F.wr) F.zf F.aux F.j F.cb
    F.whole hP₇) fun s' ⟨he', f', rd', wr', ax', d'⟩ => ⟨he', oneB_trans F.frame f', rd'.trans F.rd, wr'.trans F.wr,
      by rw [ax', ← hk], ?_⟩
  rw [d', F.tail, ← split, F.ciph]
  by_cases hc : T.take t = bytesAt s.mem Tp t
  · simp only [hc, ↓reduceIte] at hk ⊢; subst hk; simp
  · simp only [hc, ↓reduceIte] at hk ⊢; subst hk; simp

end

/-- The result of `open`, from the parts. -/
abbrev OpenRes (ciph : Block → Block) (H : Block) (t : Nat) (iv c a tag : List Byte) (D : Addr) (n : Nat)
    (s : State) : Prop :=
  match Spec.Gcm.openResult ciph H t iv c a tag with
  | some pt => s.gpr .rax = 1 ∧ bytesAt s.mem D n = pt
  | none => s.gpr .rax = 0 ∧ bytesAt s.mem D n = c

/-- What `open` leaves before the exit, for a tag length it allows. -/
abbrev OpenOkPost (s : State) (Ctx W SP Np A D T : Addr) (nl al n t : Nat) (s₅ : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s₅ ∧ SavedAt s₅.mem W s ∧ s₅.mem.readW SP 64 = s.mem.readW SP 64 ∧
    OpenRes (ctxCiph s.mem Ctx (s.gpr .rsi).toNat) (ctxH s.mem Ctx) t (bytesAt s.mem Np nl) (bytesAt s.mem D n)
      (bytesAt s.mem A al) (bytesAt s.mem T t) D n s₅

/-- `open`'s body for a tag length it allows, after the entry: the additional
data (`aadP`, which leaves what `oneAad` does), `oneBlocks`, the tag (`tg`),
the tags compared, and the rest decrypted or the whole blocks encrypted
again. -/
theorem openOkW_ok (v : GcmImpl) {M : Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) {aadP tg : Prog isa}
    {P : Addr → Addr → Nat → State → Prop} (htg : TagOkP M P tg) (hPs : PStable P) {cr : Prog isa} (hcr : CrOk P cr)
    {s s₂ : State}
    {Ctx W SP Np A D T : Addr} {nl al n t : Nat} (C : OneCtx s 5 Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s) (hal : (s.gpr .r9).toNat = al)
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = T) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨T, t⟩] (s.rd ++ s.wr)) (oT : OutWDS W D SP n ⟨T, t⟩)
    (oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩)
    (htl : s₂.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (hok' : Spec.Gcm.tagLenOk t = true)
    (ha : WP isa aadP s₂
      (OneMid s Ctx W SP D n (ctxH s.mem Ctx) (bytesAt s.mem Np nl) (bytesAt s.mem A al) s₂.mem)) :
    WP isa (.seq aadP (.seq (oneBlocks (v.withBlk B).dec) (.seq tg
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv (.seq (cmp uO) (.seq (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)])
      (.seq (.ite .e (oneUndo (v.withBlk B)) cr)
        (.block [.mov .rax (.mem (at_ .r15 auxO))]))))))))) s₂
      (OpenOkPost s Ctx W SP Np A D T nl al n t) := by
  have L := C.lay
  have hlt := C.data.ok.lt
  unfold OpenOkPost
  generalize hR : (s.gpr .rsi).toNat = R at *
  obtain hR' : R = 10 ∨ R = 12 ∨ R = 14 := hR ▸ C.rounds
  obtain hb : 1 ≤ t ∧ t ≤ 16 := by
    simp only [Spec.Gcm.tagLenOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
    omega_arith
  refine WP.seq (WP.mono ha fun s₃ M => ?_)
  generalize hH : ctxH s.mem Ctx = H at M
  generalize hiv : bytesAt s.mem Np nl = iv at M
  generalize ha : bytesAt s.mem A al = a at M
  obtain hal₃ : s₃.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al := by
    rw [M.alen, ← hal, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain hal' : a.length = al := by rw [← ha, length_bytesAt]
  obtain htl₃ : s₃.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t := by
    rw [M.fr.readW (r := ⟨W + BitVec.ofNat 64 224, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact L.w_w (.inr (by decide)) (by decide) (by decide)
      · exact L.w_w (.inr (by decide)) (by decide) (by decide)
      · exact L.w_w (.inl (by decide)) (by decide) (by decide)
      · exact (L.stk_w (by decide)).symm) (by decide), htl]
  obtain hTa₃ : s₃.mem.readW (SP + BitVec.ofNat 64 24) 64 = T := by
    rw [M.frame.readW (r := ⟨SP + BitVec.ofNat 64 24, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact oA _ (.inl fun _ h => h)
      · exact oA _ (.inr (.inr (below_sub (by decide) (by decide))))) (by decide), hTa]
  obtain X₃ := X.keep M.rd M.wr M.frame fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact X.cw
    · exact (X.ct.sub_left (below_sub (by decide) (by decide))).symm
  refine WP.mono (openBody_ok v L B htg hPs hcr (al := al) ⟨M.env, hR ▸ M.rounds, M.dat, M.len, C.data.of_eq M.rd M.wr, C.t_c,
    C.t_w, C.t_d, C.sp24, X₃⟩ M.hH hal₃ htl₃ hb.1 hb.2 M.abs M.j0 M.cb hTa₃ (by rw [M.rd, M.wr]; exact hTar)
    (by rw [M.rd, M.wr]; exact hTr) oT oA) fun s₄ ⟨he₄, f₄, _, _, hax₄, hD₄⟩ => ?_
  rw [← hal'] at hax₄ hD₄
  -- From the entry to `s₃`.
  obtain dM : ∀ (p : Addr) (k : Nat), (⟨p, k⟩ : Region).Disjoint ⟨W, 2560⟩ → (below SP 8).Disjoint ⟨p, k⟩ →
      ∀ r ∈ [(⟨W, 2560⟩ : Region), below SP 8], (⟨p, k⟩ : Region).Disjoint r := by
    intro p k h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h₁
    · exact h₂.symm
  obtain hc₃ : ciphOf s₃.mem Ctx R = ctxCiph s.mem Ctx R := ciph_frame M.frame (fun r hr => dM _ _ L.cw' L.kc r hr) hR'
  obtain hp₃ : bytesAt s₃.mem D n = bytesAt s.mem D n :=
    bytesAt_frame M.frame (dM _ _ C.dE C.data.ok.stk) (by omega_arith)
  obtain hw₃ : bytesAt s₃.mem T t = bytesAt s.mem T t := bytesAt_frame M.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact oT _ (.inl fun _ h => h)
    · exact oT _ (.inr (.inr (below_sub (by decide) (by decide))))) (by omega_arith)
  obtain dRet : ∀ r ∈ oneFrameB W D SP n, (⟨SP, 8⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact C.rW.sub_right (Region.sub_prefix (by decide))
    · exact C.rW.sub_right (Lay.wSub (by decide))
    · exact C.rW.sub_right (Lay.wSub (by decide))
    · exact C.rD
    · exact Offset.base_disjoint_below SP (n := 24) (k := 8) (by decide)
  refine ⟨he₄, M.saved.frame f₄ (saved_oneFrameB L C.dE C.t_w), ?_, ?_⟩
  · rw [ret_kept f₄ dRet, ret_kept M.frame (fun r hr => ?_)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact C.rW
    · exact ret_below SP
  · rw [hc₃, hp₃, hw₃] at hax₄
    rw [hc₃, hp₃, hw₃, ← Proof.Gcm.gctr_eq] at hD₄
    simp only [OpenRes, Spec.Gcm.openResult, hok', ↓reduceIte, Spec.Gcm.decryptWith,
      Proof.Gcm.fullTag_eq, length_bytesAt, ← Proof.Gcm.gctr_eq]
    split at hax₄
    · next e => simp only [e, ↓reduceIte] at hD₄ ⊢; exact ⟨hax₄, hD₄⟩
    · next e => simp only [e, ↓reduceIte] at hD₄ ⊢; exact ⟨hax₄, hD₄⟩

/-- `open`'s body for a tag length it allows, after the entry: `oneAad`,
`oneBlocks`, the tags compared, and the rest decrypted or the whole blocks
encrypted again. -/
theorem openOk_ok (v : GcmImpl) {M : Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) {s s₂ : State}
    {Ctx W SP Np A D T : Addr} {nl al n t : Nat} (C : OneCtx s 5 Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s) (E : OneEntry s Ctx W SP A D n s₂)
    (hNp : s.gpr .rdx = Np) (hnl : (s.gpr .rcx).toNat = nl) (hal : (s.gpr .r9).toNat = al)
    (hTa : s.mem.readW (SP + BitVec.ofNat 64 24) 64 = T) (hTar : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8)
    (hTr : Covers [⟨T, t⟩] (s.rd ++ s.wr)) (oT : OutWDS W D SP n ⟨T, t⟩)
    (oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩)
    (htl : s₂.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t) (hok' : Spec.Gcm.tagLenOk t = true) :
    WP isa (.seq (oneAad (v.withBlk B)) (.seq (oneBlocks (v.withBlk B).dec) (.seq (oneTag (v.withBlk B) uO)
      (.seq (.block [.mov .rbx (.mem (at_ .r15 tlO)), .mov .rsi (.mem (at_ .rsp 24))])
      (.seq recv (.seq (cmp uO) (.seq (.block [.store (at_ .r15 auxO) .rax, .alu .test .rax (.reg .rax)])
      (.seq (.ite .e (oneUndo (v.withBlk B)) (oneCrypt (v.withBlk B)))
        (.block [.mov .rax (.mem (at_ .r15 auxO))]))))))))) s₂
      (OpenOkPost s Ctx W SP Np A D T nl al n t) :=
  openOkW_ok v B (TagOk.toP (tagOk_oneTag v)) pStable_true (crOk_oneCrypt v) C X hal hTa hTar hTr oT oA htl hok'
    (oneMid_ok v C E hNp hnl hal)

/-- `open`'s body in any mode, around the code `mid` it runs for a tag
length it allows, and its exit: the entry `entry` leaves `OneEntry`, the tag
length `t` in `rbx` and `E` of the memory; for a length `tagLenOk` does not
allow, `rax := 0` and `Res` (`hbad`); for one it allows, `mid`, which leaves
`Res` (`hmid`); then the exit, which keeps `rax` and the memory (`hRes`). -/
theorem openSkel_ok {w : Nat} {entry : List Instr} {mid : Prog isa} {s : State}
    {Ctx W SP Np A D : Addr} {nl al n t : Nat} (C : OneCtx s w Ctx W SP Np A D nl al n) (hSP : s.gpr .rsp = SP)
    (ht : t < 2 ^ 64) {E : Mem → Prop} {Res : State → Prop}
    (hRes : ∀ s₁ s₂ : State, Res s₁ → s₂.gpr .rax = s₁.gpr .rax → s₂.mem = s₁.mem → Res s₂)
    (hentry : WP isa (.block entry) s fun s₁ =>
      OneEntry s Ctx W SP A D n s₁ ∧ s₁.gpr .rbx = BitVec.ofNat 64 t ∧ E s₁.mem)
    (hbad : Spec.Gcm.tagLenOk t = false → ∀ s₅ : State, s₅.gpr .rax = 0 → Frame [oneR W] s.mem s₅.mem → Res s₅)
    (hmid : ∀ s₂, OneEntry s Ctx W SP A D n s₂ → E s₂.mem → Spec.Gcm.tagLenOk t = true →
      WP isa mid s₂ fun s₅ => Env Ctx (W + BitVec.ofNat 64 16) W SP s₅ ∧ SavedAt s₅.mem W s ∧
        s₅.mem.readW SP 64 = s.mem.readW SP 64 ∧ Res s₅) :
    WP isa (.seq (.block entry) (.seq tagLenOk (.seq (.ite .e (.block [.alu32 .xor .rax (.reg .rax)]) mid) (.block restore)))) s
      fun s' => gprPreserved s s' ∧ Res s' := by
  have L := C.lay
  refine WP.seq (WP.mono hentry fun s₁ ⟨E₁, hbx₁, hE₁⟩ => ?_)
  refine WP.seq (WP.mono (tagLenOk_ok s₁ hbx₁ ht) fun s₂ ⟨hz₂, k₂⟩ => ?_)
  obtain E₂ : OneEntry s Ctx W SP A D n s₂ := E₁.keep L (fun r hr => k₂.gpr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) k₂.rd k₂.wr (by rw [k₂.mem]; exact Frame.refl _ _)
  obtain dR : ∀ r ∈ [oneR W], (⟨SP, 8⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact C.rW.sub_right (Lay.wSub (by decide))
  refine WP.seq (WP.mono (Q := fun (s₅ : State) => Env Ctx (W + BitVec.ofNat 64 16) W SP s₅ ∧ SavedAt s₅.mem W s ∧
      s₅.mem.readW SP 64 = s.mem.readW SP 64 ∧ Res s₅)
    (WP.ite (!Spec.Gcm.tagLenOk t) (eval_e hz₂) (fun hbad' => ?_) (fun hok => ?_)) fun s₅ h₅ => ?_)
  · -- A length `tagLenOk` does not allow.
    obtain hbad'' : Spec.Gcm.tagLenOk t = false := by simpa using hbad'
    refine WP.run (Q := fun s₅ => s₅.gpr .rax = 0 ∧ (∀ r, r ≠ .rax → s₅.gpr r = s₂.gpr r) ∧ s₅.mem = s₂.mem ∧
        s₅.rd = s₂.rd ∧ s₅.wr = s₂.wr)
      ⟨_, by xrun [], by simp [gpr_setReg, gpr_arithFlags], fun r hr => by simp [gpr_setReg, gpr_arithFlags, hr], by rfl, by rfl, by rfl⟩
      fun s₅ ⟨hax, hg₅, hm₅, hrd₅, hwr₅⟩ => ?_
    refine ⟨E₂.env.keep (fun r hr => hg₅ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide)) hrd₅ hwr₅, by rw [hm₅]; exact E₂.saved, ?_,
      hbad hbad'' s₅ hax (by rw [hm₅]; exact E₂.frame)⟩
    rw [hm₅, ret_kept E₂.frame dR]
  · -- An allowed length.
    exact hmid s₂ E₂ (by rw [k₂.mem]; exact hE₁) (by simpa using hok)
  obtain ⟨he₅, hsv₅, hret₅, hres⟩ := h₅
  refine WP.mono (exit_ok he₅.r15 (by rw [he₅.rsp, hSP]) (covers_left he₅.perm.w) hsv₅ (by rw [hSP, hret₅]))
    fun s' ⟨hg, hm, hax⟩ => ⟨hg, hRes _ _ hres hax hm⟩

theorem openRes_keep {ciph : Block → Block} {H : Block} {t : Nat} {iv c a tag : List Byte} {D : Addr} {n : Nat}
    (s₁ s₂ : State) (h : OpenRes ciph H t iv c a tag D n s₁) (hax : s₂.gpr .rax = s₁.gpr .rax)
    (hm : s₂.mem = s₁.mem) : OpenRes ciph H t iv c a tag D n s₂ := by
  simp only [OpenRes] at h ⊢
  split at h <;> rw [hax, hm] <;> exact h

/-- `open` with any code `mid` for a tag length it allows, after the entry,
that leaves what `openOk_ok` does: the exit. -/
theorem openM_of {M : Gcm.X86_64.Stitch.CtxMode} {mid : Prog isa} {s : State}
    (hp : (Proof.AesGcm.openX86_64M M).pre s)
    (hmid : ∀ {Ctx W SP Np A D T : Addr} {nl al n t R : Nat} {s₂ : State}, OneCtx s 5 Ctx W SP Np A D nl al n →
      CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s → OneEntry s Ctx W SP A D n s₂ →
      s.gpr .rdx = Np → (s.gpr .rcx).toNat = nl → (s.gpr .r9).toNat = al → (s.gpr .rsi).toNat = R →
      s.mem.readW (SP + BitVec.ofNat 64 24) 64 = T → InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 24) 8 →
      Covers [⟨T, t⟩] (s.rd ++ s.wr) → OutWDS W D SP n ⟨T, t⟩ → OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩ →
      s₂.mem.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t → Spec.Gcm.tagLenOk t = true →
      WP isa mid s₂ (OpenOkPost s Ctx W SP Np A D T nl al n t)) :
    WP isa (.seq (.block (oneEntry 40 ++ ([.mov .rbx (.mem (at_ .rsp 32)), .store (at_ .r15 tlO) .rbx] : List Instr)))
      (.seq tagLenOk (.seq (.ite .e (.block [.alu32 .xor .rax (.reg .rax)]) mid) (.block restore)))) s
      fun s' => gprPreserved s s' ∧ Proof.AesGcm.openX86_64.post s s' := by
  obtain X := CtxExt.ofOpen hp.1 hp.2
  obtain ⟨C, hTr, d_td, d_tw, t_t⟩ := OneCtx.ofOpen hp.1 M.ge
  have hW' : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 40) 64 = stackArg s 4 := rfl
  have hTa : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 24) 64 = stackArg s 2 := rfl
  obtain hTar := C.args 2 (by decide)
  generalize hCtx : s.gpr .rdi = Ctx at *
  generalize hSP : s.gpr .rsp = SP at *
  generalize hNp : s.gpr .rdx = Np at *
  generalize hnl : (s.gpr .rcx).toNat = nl at *
  generalize hA : s.gpr .r8 = A at *
  generalize hal : (s.gpr .r9).toNat = al at *
  generalize hD : stackArg s 0 = D at *
  generalize hn : (stackArg s 1).toNat = n at *
  generalize hT : stackArg s 2 = T at *
  generalize hW : stackArg s 4 = W at *
  have L := C.lay
  generalize hR : (s.gpr .rsi).toNat = R at *
  generalize ht : (stackArg s 3).toNat = t at hTr d_td d_tw t_t
  obtain hst : stackArg s 3 = BitVec.ofNat 64 t := by rw [← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain oT : OutWDS W D SP n ⟨T, t⟩ := fun r hr =>
    hr.elim d_tw.sub_right fun h => h.elim d_td.sub_right t_t.symm.sub_right
  obtain oA : OutWDS W D SP n ⟨SP + BitVec.ofNat 64 24, 8⟩ := fun r hr => arg24_disj (by decide) C.dA C.dAD hr
  obtain dDR : ∀ r ∈ [oneR W], (⟨D, n⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact C.dE.sub_right (Lay.wSub (by decide))
  have hlt := C.data.ok.lt
  obtain ht' : t < 2 ^ 64 := by rw [← ht]; exact (stackArg s 3).isLt
  refine WP.mono (openSkel_ok (E := fun m => m.readW (W + BitVec.ofNat 64 224) 64 = BitVec.ofNat 64 t)
    (Res := fun s₅ => OpenRes (ctxCiph s.mem Ctx R) (ctxH s.mem Ctx) t (bytesAt s.mem Np nl) (bytesAt s.mem D n)
      (bytesAt s.mem A al) (bytesAt s.mem T t) D n s₅) C hSP ht' (fun _ _ h => openRes_keep _ _ h) ?_ ?_ ?_)
    fun s' ⟨hg, hres⟩ => ⟨hg, ?_⟩
  · exact WP.mono (openEntry_ok C hCtx hSP hA hD hn hW') fun s₁ ⟨E, hbx₁, htl₁, _⟩ =>
      ⟨E, by rw [hbx₁, hst], by rw [htl₁, hst]⟩
  · intro hbad s₅ hax fE
    simp only [OpenRes, Spec.Gcm.openResult, hbad, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hax, bytesAt_frame fE dDR (by omega_arith)⟩
  · intro s₂ E₂ htl₂ hok
    refine WP.mono (hmid C X E₂ rfl rfl rfl rfl hTa hTar hTr oT oA htl₂ hok) fun s₅ h₅ => ?_
    simp only [OpenOkPost, hR] at h₅
    exact h₅
  simp only [Proof.AesGcm.openX86_64, Proof.AesGcm.arg]
  rw [hCtx, hNp, hnl, hA, hal, hD, hn, hT, hR, ht]
  simp only [OpenRes] at hres
  split
  · next h => rw [h] at hres; exact ⟨by rw [hres.1]; rfl, hres.2⟩
  · next h => rw [h] at hres; exact ⟨by rw [hres.1]; rfl, hres.2⟩

/-- `vg_aes_gcm_open`, for a key context of kind `M`. -/
theorem openM_wp (v : GcmImpl) {M : Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) {s : State}
    (hp : (Proof.AesGcm.openX86_64M M).pre s) :
    WP isa («open» (v.withBlk B)) s fun s' => gprPreserved s s' ∧ Proof.AesGcm.openX86_64.post s s' :=
  openM_of hp fun C X E hNp hnl hal _ hTa hTar hTr oT oA htl hok =>
    openOk_ok v B C X E hNp hnl hal hTa hTar hTr oT oA htl hok

/-- `vg_aes_gcm_open`. -/
theorem open_wp (v : GcmImpl) {s : State} (hp : Proof.AesGcm.openX86_64.pre s) :
    WP isa («open» v.callees) s fun s' => gprPreserved s s' ∧ Proof.AesGcm.openX86_64.post s s' :=
  openM_wp v v.blkB ⟨hp, trivial⟩

end VG.Proof.AesGcm.X86_64
