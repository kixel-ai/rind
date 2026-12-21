module
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract

import VerifiedGarbage.Proof.AesGcm.X86_64.Init
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Init
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec

/-!
# AES-GCM on x86-64: `vg_aes_gcm_init` is constant time

Untrusted: everything here is checked by Lean. The code between the calls
is checked by the taint analysis from the public arguments; the calls of
`vg_aes_expand_key_scratch` and `vg_aes_ctr32` have the same arguments in both runs,
which correctness gives (`initA_ok`, `initC_ok`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64

/-- After the entry: the call of `vg_aes_expand_key_scratch`, and what stays for the rest. -/
structure InitA (K Ctx W SP : Addr) (L R : Nat) (rd wr : List Region) (s : State) : Prop where
  call : KeyCall s K Ctx (W + BitVec.ofNat 64 512) L
  r15 : s.gpr .r15 = W
  r13 : s.gpr .r13 = Ctx
  rbx : s.gpr .rbx = BitVec.ofNat 64 R
  rsp : s.gpr .rsp = SP
  rd : s.rd = rd
  wr : s.wr = wr

theorem initA_ok {cl : Nat} (hcl : 256 ≤ cl) {s : State} (hp : Proof.AesGcm.initPreL cl s) :
    WP isa (.block (save .rcx ++ ([.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi),
      .shift .shr .rbx 2, .alu .add .rbx (imm 6)] : List Instr) ++ ptr .rcx .r15 scrO)) s
      (InitA (s.gpr .rdi) (s.gpr .rdx) (s.gpr .rcx) (s.gpr .rsp) (s.gpr .rsi).toNat
        (Spec.Aes.rounds ((s.gpr .rsi).toNat / 4)) s.rd s.wr) := by
  simp only [Proof.AesGcm.initPreL, Proof.AesGcm.ret, Proof.AesGcm.stk] at hp
  obtain ⟨hrd, hwr, d_kc, d_ks, d_cs, -, -, k_k, k_c, k_s, -, -, hL⟩ := hp
  obtain c256 : Region.Sub ⟨s.gpr .rdx, 256⟩ ⟨s.gpr .rdx, cl⟩ := Region.sub_prefix hcl
  obtain pC₀ : Covers [⟨s.gpr .rdx, cl⟩] s.wr := by rw [hwr]; exact covers_of_mem (List.mem_cons_self ..)
  replace d_kc := d_kc.sub_right c256
  replace d_cs := d_cs.sub_left c256
  replace k_c := k_c.sub_right c256
  generalize hK : s.gpr .rdi = K at *
  generalize hLn : (s.gpr .rsi).toNat = L at *
  generalize hCtx : s.gpr .rdx = Ctx at *
  generalize hW : s.gpr .rcx = W at *
  generalize hSP : s.gpr .rsp = SP at *
  obtain pW : Covers [⟨W, 2560⟩] s.wr := by rw [hwr]; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain pC : Covers [⟨Ctx, 256⟩] s.wr := covers_prefix pC₀ hcl
  obtain ⟨s₁, run₁, hg₁, hrd₁, hwr₁, -, -⟩ := save_ok s .rcx hW pW
  obtain hsi : s.gpr .rsi = BitVec.ofNat 64 L := by rw [← hLn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain hR : BitVec.ofNat 64 L >>> 2 + 6#64 = BitVec.ofNat 64 (Spec.Aes.rounds (L / 4)) := by
    rcases hL with rfl | rfl | rfl <;> decide
  obtain ⟨s₂, run₂, h15, h13, hbx, hcx, hdi, hsi₂, hdx, hsp, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
      ([.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi), .shift .shr .rbx 2,
        .alu .add .rbx (imm 6)] ++ ptr .rcx .r15 scrO) s₁ = some s₂ ∧
      s₂.gpr .r15 = W ∧ s₂.gpr .r13 = Ctx ∧ s₂.gpr .rbx = BitVec.ofNat 64 (Spec.Aes.rounds (L / 4)) ∧
      s₂.gpr .rcx = W + BitVec.ofNat 64 512 ∧ s₂.gpr .rdi = K ∧ s₂.gpr .rsi = BitVec.ofNat 64 L ∧
      s₂.gpr .rdx = Ctx ∧ s₂.gpr .rsp = SP ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [gpr_setReg, rd_setReg, rd_arithFlags, wr_setReg,
      wr_arithFlags, gpr_setFlags, rd_setFlags, wr_setFlags, hg₁, hW, hCtx, hK, hsi, hSP, hR]
  rw [List.append_assoc]
  refine WP.block_append (WP.of_runBlock ⟨s₁, run₁, WP.of_runBlock ⟨s₂, run₂, ?_, h15, h13, hbx, hsp,
    hrd₂.trans hrd₁, hwr₂.trans hwr₁⟩⟩)
  obtain rd₂ : s₂.rd = s.rd := hrd₂.trans hrd₁
  obtain wr₂ : s₂.wr = s.wr := hwr₂.trans hwr₁
  obtain pS : Covers [⟨W + BitVec.ofNat 64 512, 512⟩] s.wr := covers_off pW (by decide) (by decide)
  refine ⟨hdi, hsi₂, hdx, hcx, hL, d_kc.sub_right (Region.sub_prefix (by decide)),
    d_ks.sub_right (Lay.wSub (by decide)), (d_cs.sub_left (Region.sub_prefix (by decide))).sub_right
      (Lay.wSub (by decide)), by rw [hsp]; exact k_k, by rw [hsp]; exact k_c.sub_right (Region.sub_prefix (by decide)),
    by rw [hsp]; exact k_s.sub_right (Lay.wSub (by decide)), ?_, ?_⟩
  · rw [rd₂, wr₂, hrd]
    exact covers_cons (covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _)))
      (covers_left (covers_cons (covers_prefix pC (by decide)) pS))
  · rw [wr₂]; exact covers_cons (covers_prefix pC (by decide)) pS

/-- After the call of `vg_aes_expand_key_scratch`: the call of `vg_aes_ctr32`. -/
theorem initC_ok {cl : Nat} (hcl : 256 ≤ cl) {s : State} (hp : Proof.AesGcm.initPreL cl s) {R : Nat} (hR' : R = 10 ∨ R = 12 ∨ R = 14)
    {s₃ : State} (h15 : s₃.gpr .r15 = s.gpr .rcx) (h13 : s₃.gpr .r13 = s.gpr .rdx)
    (hbx : s₃.gpr .rbx = BitVec.ofNat 64 R) (hsp : s₃.gpr .rsp = s.gpr .rsp) (hwr : s₃.wr = s.wr) :
    WP isa (.block (([.alu32 .xor .rax (.reg .rax), .store (at_ .r13 240) .rax, .store (at_ .r13 248) .rax,
        .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax, .mov .rdi (.reg .r13),
        .mov .rsi (.reg .rbx)] : List Instr) ++ ptr .rdx .r15 tO ++ ptr .rcx .r13 240 ++ ([.mov32 .r8 (imm 1)] : List Instr) ++
        ptr .r9 .r15 scrO)) s₃ fun s₄ =>
      CtrCall s₄ (s.gpr .rdx) (s.gpr .rcx + BitVec.ofNat 64 96) (s.gpr .rdx + BitVec.ofNat 64 240)
        (s.gpr .rcx + BitVec.ofNat 64 512) R 1 ∧ s₄.gpr .r15 = s.gpr .rcx ∧ s₄.gpr .rsp = s.gpr .rsp ∧
        s₄.gpr .r13 = s.gpr .rdx ∧ s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
  simp only [Proof.AesGcm.initPreL, Proof.AesGcm.ret, Proof.AesGcm.stk] at hp
  obtain ⟨-, hwr', -, -, d_cs, -, -, -, k_c, k_s, wc, -, -⟩ := hp
  obtain c256 : Region.Sub ⟨s.gpr .rdx, 256⟩ ⟨s.gpr .rdx, cl⟩ := Region.sub_prefix hcl
  obtain pC₀ : Covers [⟨s.gpr .rdx, cl⟩] s.wr := by rw [hwr']; exact covers_of_mem (List.mem_cons_self ..)
  replace d_cs := d_cs.sub_left c256
  replace k_c := k_c.sub_right c256
  replace wc : (s.gpr .rdx).toNat + 256 ≤ 2 ^ 64 := by omega_using [hcl, wc]
  generalize hCtx : s.gpr .rdx = Ctx at *
  generalize hW : s.gpr .rcx = W at *
  generalize hSP : s.gpr .rsp = SP at *
  obtain pW : Covers [⟨W, 2560⟩] s.wr := by rw [hwr']; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain pC : Covers [⟨Ctx, 256⟩] s.wr := covers_prefix pC₀ hcl
  obtain w₁ := in_off pC (show 240 + 8 ≤ 256 by decide) (by decide)
  obtain w₂ := in_off pC (show 248 + 8 ≤ 256 by decide) (by decide)
  obtain w₃ := in_off pW (show 96 + 8 ≤ 2560 by decide) (by decide)
  obtain w₄ := in_off pW (show 104 + 8 ≤ 2560 by decide) (by decide)
  rw [← hwr] at w₁ w₂ w₃ w₄
  obtain ⟨s₄, run₄, hdi₄, hsi₄, hdx₄, hcx₄, h8₄, h9₄, hg₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa
      ([.alu32 .xor .rax (.reg .rax), .store (at_ .r13 240) .rax, .store (at_ .r13 248) .rax,
        .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax, .mov .rdi (.reg .r13),
        .mov .rsi (.reg .rbx)] ++ ptr .rdx .r15 tO ++ ptr .rcx .r13 240 ++ [.mov32 .r8 (imm 1)] ++
        ptr .r9 .r15 scrO) s₃ = some s₄ ∧
      s₄.gpr .rdi = Ctx ∧ s₄.gpr .rsi = BitVec.ofNat 64 R ∧ s₄.gpr .rdx = W + BitVec.ofNat 64 96 ∧
      s₄.gpr .rcx = Ctx + BitVec.ofNat 64 240 ∧ s₄.gpr .r8 = BitVec.ofNat 64 1 ∧
      s₄.gpr .r9 = W + BitVec.ofNat 64 512 ∧ (∀ r ∈ calleeSaved, s₄.gpr r = s₃.gpr r) ∧
      s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
    refine ⟨_, by xrun [h15, h13, w₁, w₂, w₃, w₄], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg]
    · simp [gpr_setReg, hbx]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · intro r hr
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg]
    · simp [rd_setReg, rd_arithFlags]
    · simp [wr_setReg, wr_arithFlags]
  refine WP.of_runBlock ⟨s₄, run₄, ?_, by rw [hg₄ .r15 (by decide), h15], by rw [hg₄ .rsp (by decide), hsp],
    by rw [hg₄ .r13 (by decide), h13], hrd₄, hwr₄⟩
  obtain g4sp : s₄.gpr .rsp = SP := by rw [hg₄ .rsp (by decide), hsp]
  obtain wr₄ : s₄.wr = s.wr := hwr₄.trans hwr
  obtain dCW : ∀ d n, d + n ≤ 256 → ∀ e k, e + k ≤ 2560 →
      (⟨Ctx + BitVec.ofNat 64 d, n⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 e, k⟩ := fun d n hd e k he =>
    (d_cs.sub_left (Offset.sub_base _ hd)).sub_right (Lay.wSub he)
  obtain dK0 : (⟨Ctx, 240⟩ : Region).Disjoint ⟨Ctx + BitVec.ofNat 64 240, 16⟩ :=
    Offset.base_disjoint Ctx (by decide) (by omega_using [])
  obtain pC' : Covers [⟨Ctx, 256⟩] s₄.wr := by rw [wr₄]; exact pC
  obtain pW' : Covers [⟨W, 2560⟩] s₄.wr := by rw [wr₄]; exact pW
  refine ⟨hdi₄, hsi₄, hdx₄, hcx₄, h8₄, h9₄, hR', ?_, ?_, dK0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := Nat.mod_le (Ctx.toNat + 240 % 2 ^ 64) (2 ^ 64); omega_using [wc]
  · simpa using dCW 0 240 (by decide) 96 16 (by decide)
  · simpa using dCW 0 240 (by decide) 512 2048 (by decide)
  · exact (dCW 240 16 (by decide) 96 16 (by decide)).symm
  · exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)
  · exact dCW 240 16 (by decide) 512 2048 (by decide)
  · rw [g4sp]; exact k_c.sub_right (Region.sub_prefix (by decide))
  · rw [g4sp]; exact k_s.sub_right (Lay.wSub (by decide))
  · rw [g4sp]; exact k_c.sub_right (Offset.sub_base _ (by decide))
  · rw [g4sp]; exact k_s.sub_right (Lay.wSub (by decide))
  · exact covers_cons (covers_left (covers_prefix pC' (by decide))) (covers_cons
      (covers_left (covers_off pW' (by decide) (by decide))) (covers_cons
      (covers_left (covers_off pC' (by decide) (by decide))) (covers_left (covers_off pW' (by decide) (by decide)))))
  · exact covers_cons (covers_off pW' (by decide) (by decide)) (covers_cons (covers_off pC' (by decide) (by decide))
      (covers_off pW' (by decide) (by decide)))

/-- After `init`'s code, before its exit: `r13`, `r15` and `rsp` as on
entry, and the permissions. -/
def InitTail (Ctx W SP : Addr) (rd wr : List Region) (s : State) : Prop :=
  s.gpr .r13 = Ctx ∧ s.gpr .r15 = W ∧ s.gpr .rsp = SP ∧ s.rd = rd ∧ s.wr = wr

theorem initWith_rel (v : GcmImpl) {cl : Nat} (hcl : 256 ≤ cl) {s₀ s₀' : State}
    (hp : Proof.AesGcm.initPreL cl s₀) (hp' : Proof.AesGcm.initPreL cl s₀') (hq : Proof.AesGcm.initX86_64.pub s₀ s₀')
    {t : Prog isa}
    (ht : RelCT isa (fun s₁ s₂ => InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) s₀.rd s₀.wr s₁ ∧
      InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) s₀'.rd s₀'.wr s₂) t fun _ _ => True) :
    RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (initWith v.callees t) fun _ _ => True := by
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := hq
  have hL : (s₀.gpr .rsi).toNat = 16 ∨ (s₀.gpr .rsi).toNat = 24 ∨ (s₀.gpr .rsi).toNat = 32 := hp.2.2.2.2.2.2.2.2.2.2.2.2
  generalize hRd : Spec.Aes.rounds ((s₀.gpr .rsi).toNat / 4) = R
  obtain hR' : R = 10 ∨ R = 12 ∨ R = 14 := by rw [← hRd]; rcases hL with h | h | h <;> rw [h] <;> decide
  let A₁ := InitA (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R s₀.rd s₀.wr
  let A₂ := InitA (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R s₀'.rd s₀'.wr
  obtain hA₂ := initA_ok hcl hp'
  rw [← q₁, ← q₂, ← q₃, ← q₄, ← q₅, hRd] at hA₂
  obtain hA₁ := initA_ok hcl hp
  rw [hRd] at hA₁
  obtain a := rel_wp (rel_taint (P := fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀')
      (c := .block (save .rcx ++ [.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi),
        .shift .shr .rbx 2, .alu .add .rbx (imm 6)] ++ ptr .rcx .r15 scrO)) [.rdi, .rsi, .rdx, .rcx, .rsp]
      (fun _ _ h r hr => by
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption) ⟨_, by taint_decide⟩)
    (fun _ _ h => h) (G₁ := A₁) (G₂ := A₂) (fun s h => by subst h; exact hA₁) (fun s h => by subst h; exact hA₂)
  -- After the call of `vg_aes_expand_key_scratch`.
  let K₁ : State → Prop := fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
    s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = s₀.rd ∧ s₃.wr = s₀.wr
  let K₂ : State → Prop := fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
    s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = s₀'.rd ∧ s₃.wr = s₀'.wr
  obtain hK : ∀ {rd wr : List Region} (s : State),
      InitA (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R rd wr s →
      WP isa (.call v.key.fn.name v.key.fn.code) s fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
        s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = rd ∧ s₃.wr = wr := fun s h =>
    WP.mono (key_call v.key h.call) fun _ g => ⟨by rw [g.saved .r15 (by decide), h.r15],
      by rw [g.saved .r13 (by decide), h.r13], by rw [g.saved .rbx (by decide), h.rbx],
      by rw [g.saved .rsp (by decide), h.rsp], by rw [g.rd, h.rd], by rw [g.wr, h.wr]⟩
  obtain k := rel_wp (key_rel v.key (P := fun s₁ s₂ => True ∧ A₁ s₁ ∧ A₂ s₂) fun s₁ s₂ h =>
      ⟨_, _, _, _, h.2.1.call, h.2.2.call, by rw [h.2.1.rsp, h.2.2.rsp]⟩)
    (fun _ _ h => h.2) (G₁ := K₁) (G₂ := K₂) (fun s h => hK s h) (fun s h => hK s h)
  -- The call of `vg_aes_ctr32`.
  let C₁ : State → Prop := fun s₄ => CtrCall s₄ (s₀.gpr .rdx) (s₀.gpr .rcx + BitVec.ofNat 64 96)
    (s₀.gpr .rdx + BitVec.ofNat 64 240) (s₀.gpr .rcx + BitVec.ofNat 64 512) R 1 ∧ s₄.gpr .r15 = s₀.gpr .rcx ∧
    s₄.gpr .rsp = s₀.gpr .rsp ∧ s₄.gpr .r13 = s₀.gpr .rdx
  let D₁ : State → Prop := fun s₄ => C₁ s₄ ∧ s₄.rd = s₀.rd ∧ s₄.wr = s₀.wr
  let D₂ : State → Prop := fun s₄ => C₁ s₄ ∧ s₄.rd = s₀'.rd ∧ s₄.wr = s₀'.wr
  obtain hC₁ : ∀ s, K₁ s → WP isa _ s D₁ := fun s h =>
    WP.mono (initC_ok hcl hp hR' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2) fun _ ⟨cc, a, b, c, d, e⟩ =>
      ⟨⟨cc, a, b, c⟩, d.trans h.2.2.2.2.1, e.trans h.2.2.2.2.2⟩
  obtain hC₂ : ∀ s, K₂ s → WP isa _ s D₂ := fun s h => by
    have := initC_ok hcl hp' hR' (s₃ := s) (by rw [h.1, q₄]) (by rw [h.2.1, q₃]) h.2.2.1 (by rw [h.2.2.2.1, q₅])
      h.2.2.2.2.2
    rw [← q₃, ← q₄, ← q₅] at this
    exact WP.mono this fun _ ⟨cc, a, b, c, d, e⟩ => ⟨⟨cc, a, b, c⟩, d.trans h.2.2.2.2.1, e.trans h.2.2.2.2.2⟩
  obtain c := rel_wp (rel_taint (P := fun s₁ s₂ => True ∧ K₁ s₁ ∧ K₂ s₂) [.r13, .r15, .rbx, .rsp]
      (fun _ _ h r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [h.2.1.2.1, h.2.2.2.1]
        · rw [h.2.1.1, h.2.2.1]
        · rw [h.2.1.2.2.1, h.2.2.2.2.1]
        · rw [h.2.1.2.2.2.1, h.2.2.2.2.2.1]) ⟨_, by taint_decide⟩)
    (fun _ _ h => h.2) hC₁ hC₂
  obtain hE : ∀ {rd wr : List Region} (s : State), C₁ s → s.rd = rd → s.wr = wr →
      WP isa (.call v.ctr.callee.name v.ctr.callee.code) s
        (InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) rd wr) := fun s h hrd hwr =>
    WP.mono (ctr_call v.ctr h.1) fun _ g => ⟨by rw [g.saved .r13 (by decide), h.2.2.2],
      by rw [g.saved .r15 (by decide), h.2.1], by rw [g.saved .rsp (by decide), h.2.2.1],
      by rw [g.rd, hrd], by rw [g.wr, hwr]⟩
  obtain d := rel_wp (ctr_rel v.ctr (P := fun s₁ s₂ => True ∧ D₁ s₁ ∧ D₂ s₂) fun s₁ s₂ h =>
      ⟨_, _, _, _, _, _, h.2.1.1.1, h.2.2.1.1, by rw [h.2.1.1.2.2.1, h.2.2.1.2.2.1]⟩) (fun _ _ h => h.2)
    (fun s h => hE s h.1 h.2.1 h.2.2) (fun s h => hE s h.1 h.2.1 h.2.2)
  exact RelCT.seq a (RelCT.seq k (RelCT.seq c (RelCT.seq d (ht.mono (fun _ _ h => h.2) fun _ _ h => h))))

theorem init_rel (v : GcmImpl) {s₀ s₀' : State} (hp : Proof.AesGcm.initX86_64.pre s₀)
    (hp' : Proof.AesGcm.initX86_64.pre s₀') (hq : Proof.AesGcm.initX86_64.pub s₀ s₀') :
    RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (init v.callees) fun _ _ => True :=
  initWith_rel v (Nat.le_refl _) hp hp' hq (rel_taint [.r15, .rsp] (fun _ _ h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h.1.2.1, h.2.2.1]
    · rw [h.1.2.2.1, h.2.2.2.1]) ⟨_, by taint_decide⟩)

theorem init_ct (v : GcmImpl) :
    ConstantTime isa Proof.AesGcm.initX86_64.pre Proof.AesGcm.initX86_64.pub (init v.callees) :=
  ct_of_rel fun _ _ hp hp' hq => init_rel v hp hp' hq

/-! ## Without working space for the functions called (`initF_wp`) -/

/-- `InitA`, for the key expansion without a scratch buffer. -/
structure InitAF (K Ctx W SP : Addr) (L R : Nat) (rd wr : List Region) (s : State) : Prop where
  call : KeyCallF s K Ctx L
  r15 : s.gpr .r15 = W
  r13 : s.gpr .r13 = Ctx
  rbx : s.gpr .rbx = BitVec.ofNat 64 R
  rsp : s.gpr .rsp = SP
  rd : s.rd = rd
  wr : s.wr = wr

theorem initAF_ok {s : State} (hp : Proof.AesGcm.initPreF s) :
    WP isa (.block (save .rcx ++ ([.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi),
      .shift .shr .rbx 2, .alu .add .rbx (imm 6)] : List Instr) ++ ptr .rcx .r15 scrO)) s
      (InitAF (s.gpr .rdi) (s.gpr .rdx) (s.gpr .rcx) (s.gpr .rsp) (s.gpr .rsi).toNat
        (Spec.Aes.rounds ((s.gpr .rsi).toNat / 4)) s.rd s.wr) := by
  simp only [Proof.AesGcm.initPreF, Proof.AesGcm.ret, Proof.AesGcm.stk] at hp
  obtain ⟨hrd, hwr, d_kc, -, -, -, -, k_k, k_c, -, -, -, hL⟩ := hp
  generalize hK : s.gpr .rdi = K at *
  generalize hLn : (s.gpr .rsi).toNat = L at *
  generalize hCtx : s.gpr .rdx = Ctx at *
  generalize hW : s.gpr .rcx = W at *
  generalize hSP : s.gpr .rsp = SP at *
  obtain pW : Covers [⟨W, 176⟩] s.wr := by rw [hwr]; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain pC : Covers [⟨Ctx, 256⟩] s.wr := by rw [hwr]; exact covers_of_mem (List.mem_cons_self ..)
  obtain ⟨s₁, run₁, hg₁, hrd₁, hwr₁, -, -⟩ := save_ok s .rcx hW pW
  obtain hsi : s.gpr .rsi = BitVec.ofNat 64 L := by rw [← hLn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain hR : BitVec.ofNat 64 L >>> 2 + 6#64 = BitVec.ofNat 64 (Spec.Aes.rounds (L / 4)) := by
    rcases hL with rfl | rfl | rfl <;> decide
  obtain ⟨s₂, run₂, h15, h13, hbx, hdi, hsi₂, hdx, hsp, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
      ([.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi), .shift .shr .rbx 2,
        .alu .add .rbx (imm 6)] ++ ptr .rcx .r15 scrO) s₁ = some s₂ ∧
      s₂.gpr .r15 = W ∧ s₂.gpr .r13 = Ctx ∧ s₂.gpr .rbx = BitVec.ofNat 64 (Spec.Aes.rounds (L / 4)) ∧
      s₂.gpr .rdi = K ∧ s₂.gpr .rsi = BitVec.ofNat 64 L ∧
      s₂.gpr .rdx = Ctx ∧ s₂.gpr .rsp = SP ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [gpr_setReg, rd_setReg, rd_arithFlags, wr_setReg,
      wr_arithFlags, gpr_setFlags, rd_setFlags, wr_setFlags, hg₁, hW, hCtx, hK, hsi, hSP, hR]
  rw [List.append_assoc]
  refine WP.block_append (WP.of_runBlock ⟨s₁, run₁, WP.of_runBlock ⟨s₂, run₂, ?_, h15, h13, hbx, hsp,
    hrd₂.trans hrd₁, hwr₂.trans hwr₁⟩⟩)
  obtain rd₂ : s₂.rd = s.rd := hrd₂.trans hrd₁
  obtain wr₂ : s₂.wr = s.wr := hwr₂.trans hwr₁
  refine ⟨hdi, hsi₂, hdx, hL, d_kc.sub_right (Region.sub_prefix (by decide)),
    by rw [hsp]; exact k_k, by rw [hsp]; exact k_c.sub_right (Region.sub_prefix (by decide)), ?_, ?_⟩
  · rw [rd₂, wr₂, hrd]
    exact covers_cons (covers_of_mem (List.mem_append_left _ (List.mem_singleton_self _)))
      (covers_left (covers_prefix pC (by decide)))
  · rw [wr₂]; exact covers_prefix pC (by decide)

/-- `initC_ok`, for counter mode without a scratch buffer. -/
theorem initCF_ok {s : State} (hp : Proof.AesGcm.initPreF s) {R : Nat} (hR' : R = 10 ∨ R = 12 ∨ R = 14)
    {s₃ : State} (h15 : s₃.gpr .r15 = s.gpr .rcx) (h13 : s₃.gpr .r13 = s.gpr .rdx)
    (hbx : s₃.gpr .rbx = BitVec.ofNat 64 R) (hsp : s₃.gpr .rsp = s.gpr .rsp) (hwr : s₃.wr = s.wr) :
    WP isa (.block (([.alu32 .xor .rax (.reg .rax), .store (at_ .r13 240) .rax, .store (at_ .r13 248) .rax,
        .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax, .mov .rdi (.reg .r13),
        .mov .rsi (.reg .rbx)] : List Instr) ++ ptr .rdx .r15 tO ++ ptr .rcx .r13 240 ++ ([.mov32 .r8 (imm 1)] : List Instr) ++
        ptr .r9 .r15 scrO)) s₃ fun s₄ =>
      CtrCallF s₄ (s.gpr .rdx) (s.gpr .rcx + BitVec.ofNat 64 96) (s.gpr .rdx + BitVec.ofNat 64 240)
        (s.gpr .rcx + BitVec.ofNat 64 512) R 1 ∧ s₄.gpr .r15 = s.gpr .rcx ∧ s₄.gpr .rsp = s.gpr .rsp ∧
        s₄.gpr .r13 = s.gpr .rdx ∧ s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
  simp only [Proof.AesGcm.initPreF, Proof.AesGcm.ret, Proof.AesGcm.stk] at hp
  obtain ⟨-, hwr', -, -, d_cs, -, -, -, k_c, k_s, wc, -, -⟩ := hp
  generalize hCtx : s.gpr .rdx = Ctx at *
  generalize hW : s.gpr .rcx = W at *
  generalize hSP : s.gpr .rsp = SP at *
  obtain pW : Covers [⟨W, 176⟩] s.wr := by rw [hwr']; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain pC : Covers [⟨Ctx, 256⟩] s.wr := by rw [hwr']; exact covers_of_mem (List.mem_cons_self ..)
  obtain w₁ := in_off pC (show 240 + 8 ≤ 256 by decide) (by decide)
  obtain w₂ := in_off pC (show 248 + 8 ≤ 256 by decide) (by decide)
  obtain w₃ := in_off pW (show 96 + 8 ≤ 176 by decide) (by decide)
  obtain w₄ := in_off pW (show 104 + 8 ≤ 176 by decide) (by decide)
  rw [← hwr] at w₁ w₂ w₃ w₄
  obtain ⟨s₄, run₄, hdi₄, hsi₄, hdx₄, hcx₄, h8₄, h9₄, hg₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa
      ([.alu32 .xor .rax (.reg .rax), .store (at_ .r13 240) .rax, .store (at_ .r13 248) .rax,
        .store (at_ .r15 tO) .rax, .store (at_ .r15 (tO + 8)) .rax, .mov .rdi (.reg .r13),
        .mov .rsi (.reg .rbx)] ++ ptr .rdx .r15 tO ++ ptr .rcx .r13 240 ++ [.mov32 .r8 (imm 1)] ++
        ptr .r9 .r15 scrO) s₃ = some s₄ ∧
      s₄.gpr .rdi = Ctx ∧ s₄.gpr .rsi = BitVec.ofNat 64 R ∧ s₄.gpr .rdx = W + BitVec.ofNat 64 96 ∧
      s₄.gpr .rcx = Ctx + BitVec.ofNat 64 240 ∧ s₄.gpr .r8 = BitVec.ofNat 64 1 ∧
      s₄.gpr .r9 = W + BitVec.ofNat 64 512 ∧ (∀ r ∈ calleeSaved, s₄.gpr r = s₃.gpr r) ∧
      s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
    refine ⟨_, by xrun [h15, h13, w₁, w₂, w₃, w₄], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg]
    · simp [gpr_setReg, hbx]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · simp [gpr_setReg]
    · intro r hr
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg]
    · simp [rd_setReg, rd_arithFlags]
    · simp [wr_setReg, wr_arithFlags]
  refine WP.of_runBlock ⟨s₄, run₄, ?_, by rw [hg₄ .r15 (by decide), h15], by rw [hg₄ .rsp (by decide), hsp],
    by rw [hg₄ .r13 (by decide), h13], hrd₄, hwr₄⟩
  obtain g4sp : s₄.gpr .rsp = SP := by rw [hg₄ .rsp (by decide), hsp]
  obtain wr₄ : s₄.wr = s.wr := hwr₄.trans hwr
  obtain dCW : ∀ d n, d + n ≤ 256 → ∀ e k, e + k ≤ 176 →
      (⟨Ctx + BitVec.ofNat 64 d, n⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 e, k⟩ := fun d n hd e k he =>
    (d_cs.sub_left (Offset.sub_base _ hd)).sub_right (Offset.sub_base _ he)
  obtain dK0 : (⟨Ctx, 240⟩ : Region).Disjoint ⟨Ctx + BitVec.ofNat 64 240, 16⟩ :=
    Offset.base_disjoint Ctx (by decide) (by omega_using [])
  obtain pC' : Covers [⟨Ctx, 256⟩] s₄.wr := by rw [wr₄]; exact pC
  obtain pW' : Covers [⟨W, 176⟩] s₄.wr := by rw [wr₄]; exact pW
  refine ⟨hdi₄, hsi₄, hdx₄, hcx₄, h8₄, h9₄, hR', ?_, ?_, dK0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := Nat.mod_le (Ctx.toNat + 240 % 2 ^ 64) (2 ^ 64); omega_using [wc]
  · simpa using dCW 0 240 (by decide) 96 16 (by decide)
  · exact (dCW 240 16 (by decide) 96 16 (by decide)).symm
  · rw [g4sp]; exact k_c.sub_right (Region.sub_prefix (by decide))
  · rw [g4sp]; exact k_s.sub_right (Offset.sub_base _ (by decide))
  · rw [g4sp]; exact k_c.sub_right (Offset.sub_base _ (by decide))
  · exact covers_cons (covers_left (covers_prefix pC' (by decide))) (covers_cons
      (covers_left (covers_off pW' (by decide) (by decide)))
      (covers_left (covers_off pC' (by decide) (by decide))))
  · exact covers_cons (covers_off pW' (by decide) (by decide)) (covers_off pC' (by decide) (by decide))

theorem initF_rel (v : GcmImpl) (fk : KeyFree v.key.fn.code) (fc : Proof.Aes.X86_64.Ctr32Free v.ctr.callee)
    {s₀ s₀' : State} (hp : Proof.AesGcm.initPreF s₀) (hp' : Proof.AesGcm.initPreF s₀')
    (hq : Proof.AesGcm.initX86_64.pub s₀ s₀') :
    RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (init v.callees) fun _ _ => True := by
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := hq
  have hL : (s₀.gpr .rsi).toNat = 16 ∨ (s₀.gpr .rsi).toNat = 24 ∨ (s₀.gpr .rsi).toNat = 32 := hp.2.2.2.2.2.2.2.2.2.2.2.2
  generalize hRd : Spec.Aes.rounds ((s₀.gpr .rsi).toNat / 4) = R
  obtain hR' : R = 10 ∨ R = 12 ∨ R = 14 := by rw [← hRd]; rcases hL with h | h | h <;> rw [h] <;> decide
  let A₁ := InitAF (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R s₀.rd s₀.wr
  let A₂ := InitAF (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R s₀'.rd s₀'.wr
  obtain hA₂ := initAF_ok hp'
  rw [← q₁, ← q₂, ← q₃, ← q₄, ← q₅, hRd] at hA₂
  obtain hA₁ := initAF_ok hp
  rw [hRd] at hA₁
  obtain a := rel_wp (rel_taint (P := fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀')
      (c := .block (save .rcx ++ [.mov .r15 (.reg .rcx), .mov .r13 (.reg .rdx), .mov .rbx (.reg .rsi),
        .shift .shr .rbx 2, .alu .add .rbx (imm 6)] ++ ptr .rcx .r15 scrO)) [.rdi, .rsi, .rdx, .rcx, .rsp]
      (fun _ _ h r hr => by
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption) ⟨_, by taint_decide⟩)
    (fun _ _ h => h) (G₁ := A₁) (G₂ := A₂) (fun s h => by subst h; exact hA₁) (fun s h => by subst h; exact hA₂)
  -- After the call of `vg_aes_expand_key_scratch`.
  let K₁ : State → Prop := fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
    s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = s₀.rd ∧ s₃.wr = s₀.wr
  let K₂ : State → Prop := fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
    s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = s₀'.rd ∧ s₃.wr = s₀'.wr
  obtain hK : ∀ {rd wr : List Region} (s : State),
      InitAF (s₀.gpr .rdi) (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) (s₀.gpr .rsi).toNat R rd wr s →
      WP isa (.call v.key.fn.name v.key.fn.code) s fun s₃ => s₃.gpr .r15 = s₀.gpr .rcx ∧ s₃.gpr .r13 = s₀.gpr .rdx ∧
        s₃.gpr .rbx = BitVec.ofNat 64 R ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧ s₃.rd = rd ∧ s₃.wr = wr := fun s h =>
    WP.mono (key_callF v.key fk h.call) fun _ g => ⟨by rw [g.saved .r15 (by decide), h.r15],
      by rw [g.saved .r13 (by decide), h.r13], by rw [g.saved .rbx (by decide), h.rbx],
      by rw [g.saved .rsp (by decide), h.rsp], by rw [g.rd, h.rd], by rw [g.wr, h.wr]⟩
  obtain k := rel_wp (key_relF v.key fk (P := fun s₁ s₂ => True ∧ A₁ s₁ ∧ A₂ s₂) fun s₁ s₂ h =>
      ⟨_, _, _, h.2.1.call, h.2.2.call, by rw [h.2.1.rsp, h.2.2.rsp]⟩)
    (fun _ _ h => h.2) (G₁ := K₁) (G₂ := K₂) (fun s h => hK s h) (fun s h => hK s h)
  -- The call of `vg_aes_ctr32`.
  let C₁ : State → Prop := fun s₄ => CtrCallF s₄ (s₀.gpr .rdx) (s₀.gpr .rcx + BitVec.ofNat 64 96)
    (s₀.gpr .rdx + BitVec.ofNat 64 240) (s₀.gpr .rcx + BitVec.ofNat 64 512) R 1 ∧ s₄.gpr .r15 = s₀.gpr .rcx ∧
    s₄.gpr .rsp = s₀.gpr .rsp ∧ s₄.gpr .r13 = s₀.gpr .rdx
  let D₁ : State → Prop := fun s₄ => C₁ s₄ ∧ s₄.rd = s₀.rd ∧ s₄.wr = s₀.wr
  let D₂ : State → Prop := fun s₄ => C₁ s₄ ∧ s₄.rd = s₀'.rd ∧ s₄.wr = s₀'.wr
  obtain hC₁ : ∀ s, K₁ s → WP isa _ s D₁ := fun s h =>
    WP.mono (initCF_ok hp hR' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2) fun _ ⟨cc, a, b, c, d, e⟩ =>
      ⟨⟨cc, a, b, c⟩, d.trans h.2.2.2.2.1, e.trans h.2.2.2.2.2⟩
  obtain hC₂ : ∀ s, K₂ s → WP isa _ s D₂ := fun s h => by
    have := initCF_ok hp' hR' (s₃ := s) (by rw [h.1, q₄]) (by rw [h.2.1, q₃]) h.2.2.1 (by rw [h.2.2.2.1, q₅])
      h.2.2.2.2.2
    rw [← q₃, ← q₄, ← q₅] at this
    exact WP.mono this fun _ ⟨cc, a, b, c, d, e⟩ => ⟨⟨cc, a, b, c⟩, d.trans h.2.2.2.2.1, e.trans h.2.2.2.2.2⟩
  obtain c := rel_wp (rel_taint (P := fun s₁ s₂ => True ∧ K₁ s₁ ∧ K₂ s₂) [.r13, .r15, .rbx, .rsp]
      (fun _ _ h r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [h.2.1.2.1, h.2.2.2.1]
        · rw [h.2.1.1, h.2.2.1]
        · rw [h.2.1.2.2.1, h.2.2.2.2.1]
        · rw [h.2.1.2.2.2.1, h.2.2.2.2.2.1]) ⟨_, by taint_decide⟩)
    (fun _ _ h => h.2) hC₁ hC₂
  obtain hE : ∀ {rd wr : List Region} (s : State), C₁ s → s.rd = rd → s.wr = wr →
      WP isa (.call v.ctr.callee.name v.ctr.callee.code) s
        (InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) rd wr) := fun s h hrd hwr =>
    WP.mono (ctr_callF v.ctr fc h.1) fun _ g => ⟨by rw [g.saved .r13 (by decide), h.2.2.2],
      by rw [g.saved .r15 (by decide), h.2.1], by rw [g.saved .rsp (by decide), h.2.2.1],
      by rw [g.rd, hrd], by rw [g.wr, hwr]⟩
  obtain d := rel_wp (ctr_relF v.ctr fc (P := fun s₁ s₂ => True ∧ D₁ s₁ ∧ D₂ s₂) fun s₁ s₂ h =>
      ⟨_, _, _, _, _, _, h.2.1.1.1, h.2.2.1.1, by rw [h.2.1.1.2.2.1, h.2.2.1.2.2.1]⟩) (fun _ _ h => h.2)
    (fun s h => hE s h.1 h.2.1 h.2.2) (fun s h => hE s h.1 h.2.1 h.2.2)
  obtain e : RelCT isa (fun s₁ s₂ => InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) s₀.rd s₀.wr s₁ ∧
      InitTail (s₀.gpr .rdx) (s₀.gpr .rcx) (s₀.gpr .rsp) s₀'.rd s₀'.wr s₂) (.block restore) fun _ _ => True :=
    rel_taint [.r15, .rsp] (fun _ _ h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.1.2.1, h.2.2.1]
      · rw [h.1.2.2.1, h.2.2.2.1]) ⟨_, by taint_decide⟩
  exact RelCT.seq a (RelCT.seq k (RelCT.seq c (RelCT.seq d (e.mono (fun _ _ h => h.2) fun _ _ h => h))))

theorem initF_ct (v : GcmImpl) (fk : KeyFree v.key.fn.code) (fc : Proof.Aes.X86_64.Ctr32Free v.ctr.callee) :
    ConstantTime isa Proof.AesGcm.initX86_64F.pre Proof.AesGcm.initX86_64F.pub (init v.callees) :=
  ct_of_rel fun _ _ hp hp' hq => initF_rel v fk fc hp hp' hq

end VG.Proof.AesGcm.X86_64
