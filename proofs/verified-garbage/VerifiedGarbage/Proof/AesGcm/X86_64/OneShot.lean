module
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Fn

import VerifiedGarbage.Proof.AesGcm.X86_64.CryptOk
import VerifiedGarbage.Proof.AesGcm.X86_64.FinTag
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-GCM on x86-64: what `seal` and `open` share

Untrusted: everything here is checked by Lean. Their streaming state is in
`work`, at `W + 16`. The entry takes `W` from the stack and keeps the public
arguments in it (`oneEntry_ok`); `oneAad` computes `J₀` and absorbs the additional data,
padded (`oneAad_ok`); `oneCrypt` runs counter mode over the data from the
first counter block (`oneCrypt_ok`); and `oneTag o` absorbs the ciphertext,
padded, and writes the tag to `W + o` (`oneTag_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen)
open VG.Proof.Gcm (Absorbed Ctr xorKs)

/-- What the entry of `seal` and `open` writes in `W`. -/
abbrev oneR (W : Addr) : Region := ⟨W + BitVec.ofNat 64 128, 112⟩

/-- What the precondition of `seal` (`k = 3`) and `open` (`k = 4`) gives. -/
structure OneCtx (s : State) (k : Nat) (Ctx W SP Np A D : Addr) (nl al n : Nat) : Prop where
  lay : Lay Ctx (W + BitVec.ofNat 64 16) W SP
  perm : Perm Ctx (W + BitVec.ofNat 64 16) W s
  ww : W.toNat + 2560 ≤ 2 ^ 64
  args : ∀ i < k, InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 (8 * (i + 1))) 8
  dA : (⟨SP + BitVec.ofNat 64 8, 8 * k⟩ : Region).Disjoint ⟨W, 2560⟩
  nonce : DataOk (W + BitVec.ofNat 64 16) W SP s Np nl
  aad : DataOk (W + BitVec.ofNat 64 16) W SP s A al
  data : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n
  rD : (⟨SP, 8⟩ : Region).Disjoint ⟨D, n⟩
  rW : (⟨SP, 8⟩ : Region).Disjoint ⟨W, 2560⟩
  dE : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩
  dAD : (⟨SP + BitVec.ofNat 64 8, 8 * k⟩ : Region).Disjoint ⟨D, n⟩
  rounds : (s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14
  /-- The stack of the call of `vg_aes_gcm_encrypt_blocks` or `_decrypt_blocks`. -/
  t_c : (below SP 24).Disjoint ⟨Ctx, 256⟩
  t_w : (below SP 24).Disjoint ⟨W, 2560⟩
  t_d : (below SP 24).Disjoint ⟨D, n⟩
  sp24 : 24 ≤ SP.toNat

/-- `OneCtx`, from `oneLay` and where the buffers are, with `work` the `w`-th
of `k` arguments on the stack. -/
theorem OneCtx.ofAt {cl w k id il : Nat} {s : State} (hp : Proof.AesGcm.oneLay cl w k s id il) (hcl : 256 ≤ cl)
    (pc : Covers [⟨s.gpr .rdi, cl⟩] (s.rd ++ s.wr)) (pn : Covers [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩] (s.rd ++ s.wr))
    (pa : Covers [⟨s.gpr .r8, (s.gpr .r9).toNat⟩] (s.rd ++ s.wr))
    (pm : Covers [⟨s.gpr .rsp + BitVec.ofNat 64 8, 8 * k⟩] (s.rd ++ s.wr))
    (pd : Covers [⟨stackArg s id, (stackArg s il).toNat⟩] s.wr) (pW : Covers [⟨stackArg s w, 2560⟩] s.wr) :
    OneCtx s k (s.gpr .rdi) (stackArg s w) (s.gpr .rsp) (s.gpr .rdx) (s.gpr .r8) (stackArg s id)
      (s.gpr .rcx).toNat (s.gpr .r9).toNat (stackArg s il).toNat := by
  simp only [Proof.AesGcm.oneLay, Proof.AesGcm.stk24, Proof.AesGcm.ret, Proof.AesGcm.args,
    Proof.AesGcm.arg, Proof.AesGcm.rounds] at hp
  sig_split hp
  rename_i d_cd d_cw d_nd d_nw d_ad d_aw d_dw d_da d_wa r_d r_w t_c t_n t_a t_d t_w wc wn wa wd ww sp24 wsp
  have hR := hp
  clear hp
  obtain c256 : Region.Sub ⟨s.gpr .rdi, 256⟩ ⟨s.gpr .rdi, cl⟩ := Region.sub_prefix hcl
  replace d_cd := d_cd.sub_left c256
  replace d_cw := d_cw.sub_left c256
  replace t_c := t_c.sub_right c256
  replace wc : (s.gpr .rdi).toNat + 256 ≤ 2 ^ 64 := by omega_arith
  replace pc : Covers [⟨s.gpr .rdi, 256⟩] (s.rd ++ s.wr) := fun a m ⟨r, hr, hc⟩ => by
    simp only [List.mem_singleton] at hr; subst hr
    exact pc a m ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc ⊢; omega_arith⟩
  obtain b8 : Region.Sub (below (s.gpr .rsp) 8) (below (s.gpr .rsp) 24) := below_sub (by decide) (by decide)
  obtain k_c := t_c.sub_left b8
  obtain k_n := t_n.sub_left b8
  obtain k_a := t_a.sub_left b8
  obtain k_d := t_d.sub_left b8
  obtain k_w := t_w.sub_left b8
  obtain hA : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := by simp [stackArgAddr]
  rw [hA] at d_da d_wa
  obtain hSt : (⟨stackArg s w + BitVec.ofNat 64 16, 80⟩ : Region).Sub ⟨stackArg s w, 2560⟩ := Lay.wSub (by decide)
  obtain L : Lay (s.gpr .rdi) (stackArg s w + BitVec.ofNat 64 16) (stackArg s w) (s.gpr .rsp) := by
    refine ⟨wc, ?_, ww, d_cw.sub_right hSt, d_cw, ?_, ?_, k_c, k_w.sub_right hSt, k_w, by decide, by decide⟩
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := Nat.mod_le ((stackArg s w).toNat + 16 % 2 ^ 64) (2 ^ 64)
      omega_arith
    · simpa using Offset.disjoint (stackArg s w) (d := 16) (n := 80) (e := 0) (k := 16) (.inr (by decide))
        (by omega_arith) (by omega_arith)
    · exact Offset.disjoint (stackArg s w) (d := 16) (n := 80) (e := 96) (k := 2464) (.inl (by decide))
        (by omega_arith) (by omega_arith)
  refine ⟨L, ⟨pc, covers_off pW (show 16 + 80 ≤ 2560 by decide) (by decide), pW⟩, ww, fun i hi => ?_,
    d_wa.symm, ⟨pn, by have := (s.gpr .rcx).isLt; omega_arith, wn, d_nw.sub_right hSt, d_nw, k_n⟩,
    ⟨pa, by have := (s.gpr .r9).isLt; omega_arith, wa, d_aw.sub_right hSt, d_aw, k_a⟩,
    ⟨⟨covers_left pd, by have := (stackArg s il).isLt; omega_arith, wd, d_dw.sub_right hSt, d_dw, k_d⟩, pd, d_cd⟩,
    r_d, r_w, d_dw, d_da.symm, hR, t_c, t_w, t_d, sp24⟩
  have := in_off pm (d := 8 * i) (n := 8) (by omega_arith) (by omega_arith)
  rwa [add_ofNat_assoc, show 8 + 8 * i = 8 * (i + 1) by omega_arith] at this

theorem OneCtx.of {cl w k : Nat} {s : State} (hp : Proof.AesGcm.oneLay cl w k s) (hcl : 256 ≤ cl)
    (pc : Covers [⟨s.gpr .rdi, cl⟩] (s.rd ++ s.wr)) (pn : Covers [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩] (s.rd ++ s.wr))
    (pa : Covers [⟨s.gpr .r8, (s.gpr .r9).toNat⟩] (s.rd ++ s.wr))
    (pm : Covers [⟨s.gpr .rsp + BitVec.ofNat 64 8, 8 * k⟩] (s.rd ++ s.wr))
    (pd : Covers [⟨stackArg s 0, (stackArg s 1).toNat⟩] s.wr) (pW : Covers [⟨stackArg s w, 2560⟩] s.wr) :
    OneCtx s k (s.gpr .rdi) (stackArg s w) (s.gpr .rsp) (s.gpr .rdx) (s.gpr .r8) (stackArg s 0)
      (s.gpr .rcx).toNat (s.gpr .r9).toNat (stackArg s 1).toNat :=
  OneCtx.ofAt (id := 0) (il := 1) hp hcl pc pn pa pm pd pW

/-- What `seal`'s precondition gives: `OneCtx`, and `tag`, 16 bytes to write
at `T` (the third argument on the stack). -/
theorem OneCtx.ofSeal {cl : Nat} {s : State} (hp : Proof.AesGcm.sealPre cl s) (hcl : 256 ≤ cl) :
    OneCtx s 4 (s.gpr .rdi) (stackArg s 3) (s.gpr .rsp) (s.gpr .rdx) (s.gpr .r8) (stackArg s 0)
      (s.gpr .rcx).toNat (s.gpr .r9).toNat (stackArg s 1).toNat ∧ Covers [⟨stackArg s 2, 16⟩] s.wr ∧
      (⟨stackArg s 2, 16⟩ : Region).Disjoint ⟨stackArg s 0, (stackArg s 1).toNat⟩ ∧
      (⟨stackArg s 2, 16⟩ : Region).Disjoint ⟨stackArg s 3, 2560⟩ ∧
      (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨stackArg s 2, 16⟩ := by
  have hp' := hp
  simp only [Proof.AesGcm.sealPre, Proof.AesGcm.ret, Proof.AesGcm.args, Proof.AesGcm.arg] at hp'
  obtain ⟨hrd, hwr, hl, d_td, d_tw, r_t, -⟩ := hp'
  obtain hA : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := by simp [stackArgAddr]
  rw [hA] at hrd
  refine ⟨OneCtx.of (w := 3) hl hcl ?_ ?_ ?_ ?_ ?_ ?_, ?_, d_td, d_tw, r_t⟩
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_self ..))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
  · rw [hwr]; exact covers_of_mem (List.mem_cons_self ..)
  · rw [hwr]; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · rw [hwr]; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- What `open`'s precondition gives: `OneCtx`, and the received tag, the
`tag_len` (fourth argument on the stack) bytes to read at `T` (the third). -/
theorem OneCtx.ofOpen {cl : Nat} {s : State} (hp : Proof.AesGcm.openPre cl s) (hcl : 256 ≤ cl) :
    OneCtx s 5 (s.gpr .rdi) (stackArg s 4) (s.gpr .rsp) (s.gpr .rdx) (s.gpr .r8) (stackArg s 0)
      (s.gpr .rcx).toNat (s.gpr .r9).toNat (stackArg s 1).toNat ∧
      Covers [⟨stackArg s 2, (stackArg s 3).toNat⟩] (s.rd ++ s.wr) ∧
      (⟨stackArg s 2, (stackArg s 3).toNat⟩ : Region).Disjoint ⟨stackArg s 0, (stackArg s 1).toNat⟩ ∧
      (⟨stackArg s 2, (stackArg s 3).toNat⟩ : Region).Disjoint ⟨stackArg s 4, 2560⟩ ∧
      (below (s.gpr .rsp) 24).Disjoint ⟨stackArg s 2, (stackArg s 3).toNat⟩ := by
  have hp' := hp
  simp only [Proof.AesGcm.openPre, Proof.AesGcm.stk24, Proof.AesGcm.args, Proof.AesGcm.arg] at hp'
  obtain ⟨hrd, hwr, hl, d_td, d_tw, t_t, -⟩ := hp'
  obtain hA : stackArgAddr s 0 = s.gpr .rsp + BitVec.ofNat 64 8 := by simp [stackArgAddr]
  rw [hA] at hrd
  refine ⟨OneCtx.of (w := 4) hl hcl ?_ ?_ ?_ ?_ ?_ ?_, ?_, d_td, d_tw, t_t⟩
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_self ..))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))))
  · rw [hwr]; exact covers_of_mem (List.mem_cons_self ..)
  · rw [hwr]; exact covers_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · rw [hrd]; exact covers_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

end VG.Proof.AesGcm.X86_64

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)

/-- After `oneEntry`. -/
structure OneEntry (s₀ : State) (Ctx W SP A D : Addr) (n : Nat) (s : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s
  rounds : RoundsAt s.mem W (s₀.gpr .rsi).toNat
  aad : s.mem.readW (W + BitVec.ofNat 64 232) 64 = A
  alen : s.mem.readW (W + BitVec.ofNat 64 184) 64 = s₀.gpr .r9
  dat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D
  len : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n
  r12 : s.gpr .r12 = s₀.gpr .rdx
  rbp : s.gpr .rbp = s₀.gpr .rcx
  rsp : s.gpr .rsp = SP
  saved : SavedAt s.mem W s₀
  frame : Frame [oneR W] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- What the entry of `seal` and `open` writes in `W`: the saved registers
and the slots of `rounds` and `aad_len` (`[128, 192)`), of `data` and `len`
(`[200, 216)`) and of `aad` (`[232, 240)`). -/
abbrev entryFrame (W : Addr) : List Region :=
  [⟨W + BitVec.ofNat 64 128, 64⟩, ⟨W + BitVec.ofNat 64 200, 16⟩, ⟨W + BitVec.ofNat 64 232, 8⟩]

/-- `oneEntry wo`, with `W` at `[rsp + wo]`, and what it writes (`entryFrame`). -/
theorem oneEntryAt_okL {s : State} {k : Nat} {id il : Nat} (hid : id < k) (hil : il < k) {Ctx W SP Np A D : Addr} {nl al n : Nat}
    (C : OneCtx s k Ctx W SP Np A D nl al n) {wo : Nat} (hCtx : s.gpr .rdi = Ctx) (hSP : s.gpr .rsp = SP)
    (hA : s.gpr .r8 = A) (hD : stackArg s id = D) (hn : (stackArg s il).toNat = n)
    (hW' : s.mem.readW (SP + BitVec.ofNat 64 wo) 64 = W) (a₂ : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 wo) 8) :
    WP isa (.block (oneEntry wo (8 * (id + 1)) (8 * (il + 1)))) s fun s' => OneEntry s Ctx W SP A D n s' ∧ Frame (entryFrame W) s.mem s'.mem := by
  have hD' : s.mem.readW (SP + BitVec.ofNat 64 (8 * (id + 1))) 64 = D := by rw [← hD, ← hSP]; rfl
  have hn' : s.mem.readW (SP + BitVec.ofNat 64 (8 * (il + 1))) 64 = BitVec.ofNat 64 n := by
    rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hSP]; rfl
  have a₀ := C.args id hid
  have a₁ := C.args il hil
  obtain ⟨s₀, run₀, hax₀, hg₀, hm₀, hrd₀, hwr₀⟩ : ∃ s₀', runBlock isa [.mov .rax (.mem (at_ .rsp wo))] s = some s₀' ∧
      s₀'.gpr .rax = W ∧ (∀ r, r ≠ .rax → s₀'.gpr r = s.gpr r) ∧ s₀'.mem = s.mem ∧ s₀'.rd = s.rd ∧ s₀'.wr = s.wr := by
    refine ⟨_, by xrun [hSP, a₂], ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, hW']
    · intro r a; simp [gpr_setReg, a]
    all_goals rfl
  have hperm₀ : Perm Ctx (W + BitVec.ofNat 64 16) W s₀ := C.perm.of_eq hrd₀ hwr₀
  obtain ⟨s₁, run₁, hg₁, hrd₁, hwr₁, hsv₁, f₁⟩ := save_ok s₀ .rax hax₀ hperm₀.w
  have hsv₁' : SavedAt s₁.mem W s := by
    intro p hp; rw [hsv₁ p hp]
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg₀ _ (by decide)
  have w₁ := in_off C.perm.w (show 176 + 8 ≤ 2560 by decide) (by decide)
  have w₂ := in_off C.perm.w (show 232 + 8 ≤ 2560 by decide) (by decide)
  have w₃ := in_off C.perm.w (show 184 + 8 ≤ 2560 by decide) (by decide)
  have w₄ := in_off C.perm.w (show 200 + 8 ≤ 2560 by decide) (by decide)
  have w₅ := in_off C.perm.w (show 208 + 8 ≤ 2560 by decide) (by decide)
  rw [← hwr₀, ← hwr₁] at w₁ w₂ w₃ w₄ w₅
  rw [← hrd₀, ← hwr₀, ← hrd₁, ← hwr₁] at a₀ a₁
  have dAW : ∀ i < k, ∀ (m : Mem) (k' : Nat), Frame [⟨W + BitVec.ofNat 64 128, k'⟩] s.mem m → k' ≤ 2432 →
      m.readW (SP + BitVec.ofNat 64 (8 * (i + 1))) 64 = s.mem.readW (SP + BitVec.ofNat 64 (8 * (i + 1))) 64 :=
    fun i hi m k' hf hk' => hf.readW (r := ⟨SP + BitVec.ofNat 64 (8 * (i + 1)), 8⟩) (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := (C.dA.sub_left (show Region.Sub ⟨SP + BitVec.ofNat 64 (8 * (i + 1)), 8⟩ ⟨SP + BitVec.ofNat 64 8, 8 * k⟩ by
          rw [show 8 * (i + 1) = 8 + 8 * i by omega_arith, ← add_ofNat_assoc]; exact Offset.sub_base _ (by omega_arith)))
        exact this.sub_right (Lay.wSub (by omega_arith))) (by decide)
  have hD₁ : s₁.mem.readW (SP + BitVec.ofNat 64 (8 * (id + 1))) 64 = D := by
    have := dAW id hid _ 48 (hm₀ ▸ f₁) (by decide); simpa [hD'] using this
  have hn₁ : s₁.mem.readW (SP + BitVec.ofNat 64 (8 * (il + 1))) 64 = BitVec.ofNat 64 n := by
    have := dAW il hil _ 48 (hm₀ ▸ f₁) (by decide); simpa [hn'] using this
  have sA : ∀ i < k, ∀ d, 176 ≤ d → d + 8 ≤ 240 →
      Mem.Sep (SP + BitVec.ofNat 64 (8 * (i + 1))) (64 / 8) (W + BitVec.ofNat 64 d) (64 / 8) := by
    intro i hi d _ _
    apply Region.Disjoint.sep _ (Region.contains_self _ _) (Region.contains_self _ _)
    have hs : Region.Sub ⟨SP + BitVec.ofNat 64 (8 * (i + 1)), 8⟩ ⟨SP + BitVec.ofNat 64 8, 8 * k⟩ := by
      rw [show 8 * (i + 1) = 8 + 8 * i by omega_arith, ← add_ofNat_assoc]
      exact Offset.sub_base _ (by omega_arith)
    exact (C.dA.sub_left hs).sub_right (Lay.wSub (by omega_arith))
  have p₁ := sA id hid 176 (by decide) (by decide)
  have p₂ := sA id hid 232 (by decide) (by decide)
  have p₃ := sA id hid 184 (by decide) (by decide)
  have p₄ := sA il hil 176 (by decide) (by decide)
  have p₅ := sA il hil 232 (by decide) (by decide)
  have p₆ := sA il hil 184 (by decide) (by decide)
  have p₇ := sA il hil 200 (by decide) (by decide)
  have sep : ∀ a d : Nat, a + 8 ≤ d ∨ d + 8 ≤ a → a + 8 ≤ 2560 → d + 8 ≤ 2560 →
      Mem.Sep (W + BitVec.ofNat 64 a) (64 / 8) (W + BitVec.ofNat 64 d) (64 / 8) :=
    fun a d h ha hd => Offset.sep W h (by omega_arith) (by omega_arith)
  have q₀ := sep 176 232 (by decide) (by decide) (by decide)
  have q₁ := sep 176 184 (by decide) (by decide) (by decide)
  have q₂ := sep 176 200 (by decide) (by decide) (by decide)
  have q₃ := sep 176 208 (by decide) (by decide) (by decide)
  have q₄ := sep 232 184 (by decide) (by decide) (by decide)
  have q₅ := sep 232 200 (by decide) (by decide) (by decide)
  have q₆ := sep 232 208 (by decide) (by decide) (by decide)
  have q₇ := sep 184 200 (by decide) (by decide) (by decide)
  have q₈ := sep 184 208 (by decide) (by decide) (by decide)
  have q₉ := sep 200 208 (by decide) (by decide) (by decide)
  have e : oneEntry wo (8 * (id + 1)) (8 * (il + 1)) = [.mov .rax (.mem (at_ .rsp wo))] ++ save .rax ++
      [.mov .r15 (.reg .rax), .mov .r14 (.reg .r15), .alu .add .r14 (imm 16), .mov .r13 (.reg .rdi),
        .store (at_ .r15 roundsO) .rsi, .store (at_ .r15 aadO) .r8, .store (at_ .r15 alenO) .r9,
        .mov .rax (.mem (at_ .rsp (8 * (id + 1)))), .store (at_ .r15 dataO) .rax, .mov .rax (.mem (at_ .rsp (8 * (il + 1)))),
        .store (at_ .r15 lenO) .rax, .mov .r12 (.reg .rdx), .mov .rbp (.reg .rcx)] := by
    simp [oneEntry, ptr, stO]
  obtain ⟨s₂, run₂, h15, h14, h13, h12, hbp, hsp, hm₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
      [.mov .r15 (.reg .rax), .mov .r14 (.reg .r15), .alu .add .r14 (imm 16), .mov .r13 (.reg .rdi),
        .store (at_ .r15 roundsO) .rsi, .store (at_ .r15 aadO) .r8, .store (at_ .r15 alenO) .r9,
        .mov .rax (.mem (at_ .rsp (8 * (id + 1)))), .store (at_ .r15 dataO) .rax, .mov .rax (.mem (at_ .rsp (8 * (il + 1)))),
        .store (at_ .r15 lenO) .rax, .mov .r12 (.reg .rdx), .mov .rbp (.reg .rcx)] s₁ = some s₂ ∧
      s₂.gpr .r15 = W ∧ s₂.gpr .r14 = W + BitVec.ofNat 64 16 ∧ s₂.gpr .r13 = Ctx ∧ s₂.gpr .r12 = s.gpr .rdx ∧
      s₂.gpr .rbp = s.gpr .rcx ∧ s₂.gpr .rsp = SP ∧
      s₂.mem = ((((s₁.mem.writeW (W + BitVec.ofNat 64 176) (s.gpr .rsi)).writeW (W + BitVec.ofNat 64 232) A).writeW
        (W + BitVec.ofNat 64 184) (s.gpr .r9)).writeW (W + BitVec.ofNat 64 200) D).writeW
          (W + BitVec.ofNat 64 208) (BitVec.ofNat 64 n) ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    have g : ∀ r, r ≠ .rax → s₁.gpr r = s.gpr r := fun r h => by rw [hg₁, hg₀ r h]
    have hax₁ : s₁.gpr .rax = W := by rw [hg₁, hax₀]
    have hsp₁ : s₁.gpr .rsp = SP := by rw [g _ (by decide), hSP]
    have hrdx := g .rdx (by decide); have hrdi := g .rdi (by decide); have hrsi := g .rsi (by decide)
    have hrcx := g .rcx (by decide); have hr8 := g .r8 (by decide); have hr9 := g .r9 (by decide)
    refine ⟨_, by xrun [hax₁, hsp₁, w₁, w₂, w₃, w₄, w₅, a₀, a₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, hax₁]
    · simp [gpr_setReg, gpr_arithFlags, hax₁]
    · simp [gpr_setReg, gpr_arithFlags, hrdi, hCtx]
    · simp [gpr_setReg, gpr_arithFlags, hrdx]
    · simp [gpr_setReg, gpr_arithFlags, hrcx]
    · simp [gpr_setReg, gpr_arithFlags, hsp₁]
    · simp (disch := first | decide | with_reducible assumption) [gpr_setReg, mem_setReg, mem_arithFlags, gpr_arithFlags,
        Mem.readW_writeW_sep, hD₁, hn₁, hrsi, hr8, hr9, hA]
    all_goals rfl
  rw [e]
  refine WP.block_append (WP.block_append (WP.of_runBlock ⟨s₀, run₀, WP.of_runBlock ⟨s₁, run₁,
    WP.of_runBlock ⟨s₂, run₂, ?_⟩⟩⟩))
  have hrd' : s₂.rd = s.rd := hrd₂.trans (hrd₁.trans hrd₀)
  have hwr' : s₂.wr = s.wr := hwr₂.trans (hwr₁.trans hwr₀)
  have f₂ : Frame [⟨W + BitVec.ofNat 64 176, 64⟩] s₁.mem s₂.mem := by
    rw [hm₂]
    have c : ∀ d, 176 ≤ d → d + 8 ≤ 240 → (⟨W + BitVec.ofNat 64 176, 64⟩ : Region).Contains (W + BitVec.ofNat 64 d) (64 / 8) :=
      fun d h₁ h₂ => Offset.contains _ h₁ (by omega_arith) (by omega_arith)
    exact (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c 176 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 232 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 184 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 200 (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (c 208 (by decide) (by decide))
  have rd : ∀ d (v : BitVec 64), (d = 176 ∧ v = s.gpr .rsi) ∨ (d = 232 ∧ v = A) ∨ (d = 184 ∧ v = s.gpr .r9) ∨
      (d = 200 ∧ v = D) ∨ (d = 208 ∧ v = BitVec.ofNat 64 n) → s₂.mem.readW (W + BitVec.ofNat 64 d) 64 = v := by
    intro d v h
    rw [hm₂]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := first | decide | with_reducible assumption) only [Mem.readW_writeW_self64,
        Mem.readW_writeW_sep]
  have f₂' : Frame [⟨W + BitVec.ofNat 64 176, 16⟩, ⟨W + BitVec.ofNat 64 200, 16⟩, ⟨W + BitVec.ofNat 64 232, 8⟩]
      s₁.mem s₂.mem := by
    rw [hm₂]
    have c : ∀ e d, e ≤ d → d + 8 ≤ e + 16 → e + 16 < 2 ^ 64 →
        (⟨W + BitVec.ofNat 64 e, 16⟩ : Region).Contains (W + BitVec.ofNat 64 d) (64 / 8) :=
      fun e d h₁ h₂ h₃ => Offset.contains _ h₁ h₂ h₃
    exact (((((Frame.refl _ _).writeW (List.mem_cons_self ..) _ (c 176 176 (by decide) (by decide) (by decide))).writeW
      (by simp) _ (Region.contains_self _ _)).writeW
      (List.mem_cons_self ..) _ (c 176 184 (by decide) (by decide) (by decide))).writeW
      (by simp) _ (c 200 200 (by decide) (by decide) (by decide))).writeW
      (by simp) _ (c 200 208 (by decide) (by decide) (by decide))
  refine ⟨⟨⟨h13, h14, h15, hsp, C.perm.of_eq hrd' hwr'⟩, ⟨?_, C.rounds⟩, rd 232 _ (.inr (.inl ⟨rfl, rfl⟩)),
    rd 184 _ (.inr (.inr (.inl ⟨rfl, rfl⟩))), rd 200 _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
    rd 208 _ (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), h12, hbp, hsp, ?_, ?_, hrd', hwr'⟩, ?_⟩
  · rw [rd 176 _ (.inl ⟨rfl, rfl⟩)]; exact BitVec.eq_of_toNat_eq (by simp)
  · exact hsv₁'.frame f₂ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inl (by decide)) (by have := C.ww; omega_arith) (by have := C.ww; omega_arith)
  · rw [hm₀] at f₁
    exact (f₁.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by decide) (by decide)⟩).trans
      (f₂.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Offset.sub _ (by decide) (by decide)⟩)
  · rw [hm₀] at f₁
    refine (f₁.sub fun r hr => ?_).trans (f₂'.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub _ (by decide) (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Offset.sub _ (by decide) (by decide)⟩
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨_, by simp, fun _ h => h⟩

theorem oneEntry_okL {s : State} {k : Nat} (hk : 2 ≤ k) {Ctx W SP Np A D : Addr} {nl al n : Nat}
    (C : OneCtx s k Ctx W SP Np A D nl al n) {wo : Nat} (hCtx : s.gpr .rdi = Ctx) (hSP : s.gpr .rsp = SP)
    (hA : s.gpr .r8 = A) (hD : stackArg s 0 = D) (hn : (stackArg s 1).toNat = n)
    (hW' : s.mem.readW (SP + BitVec.ofNat 64 wo) 64 = W) (a₂ : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 wo) 8) :
    WP isa (.block (oneEntry wo)) s fun s' => OneEntry s Ctx W SP A D n s' ∧ Frame (entryFrame W) s.mem s'.mem :=
  oneEntryAt_okL (id := 0) (il := 1) (by omega_arith) (by omega_arith) C hCtx hSP hA hD hn hW' a₂

/-- `oneEntry wo`, with `W` at `[rsp + wo]`. -/
theorem oneEntry_ok {s : State} {k : Nat} (hk : 2 ≤ k) {Ctx W SP Np A D : Addr} {nl al n : Nat}
    (C : OneCtx s k Ctx W SP Np A D nl al n) {wo : Nat} (hCtx : s.gpr .rdi = Ctx) (hSP : s.gpr .rsp = SP)
    (hA : s.gpr .r8 = A) (hD : stackArg s 0 = D) (hn : (stackArg s 1).toNat = n)
    (hW' : s.mem.readW (SP + BitVec.ofNat 64 wo) 64 = W) (a₂ : InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 wo) 8) :
    WP isa (.block (oneEntry wo)) s (OneEntry s Ctx W SP A D n) :=
  WP.mono (oneEntry_okL hk C hCtx hSP hA hD hn hW' a₂) fun _ h => h.1

end VG.Proof.AesGcm.X86_64

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen)
open VG.Proof.Gcm (Absorbed Ctr xorKs)

/-- What `seal` and `open` write after their entry: `W` but for the saved
registers and the kept values, the data and the stack. -/
abbrev oneFrame (W D SP : Addr) (n : Nat) : List Region :=
  [⟨W, 128⟩, ⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 2320⟩, ⟨D, n⟩, below SP 8]

/-- What the pieces but `crypt` and the tag write: `W` but for the received
tag, the saved registers and the kept values, and the stack. -/
abbrev wFrame (W SP : Addr) : List Region :=
  [⟨W + BitVec.ofNat 64 16, 112⟩, ⟨W + BitVec.ofNat 64 216, 8⟩, ⟨W + BitVec.ofNat 64 240, 2320⟩, below SP 8]

theorem wFrame_one {W D SP : Addr} {n o : Nat} (ho : o = 0 ∨ o = 112) {m m' : Mem}
    (h : Frame (⟨W + BitVec.ofNat 64 o, 16⟩ :: wFrame W SP) m m') : Frame (oneFrame W D SP n) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨W, 128⟩, by simp, Offset.sub_base W (by omega_arith)⟩
  · exact ⟨⟨W, 128⟩, by simp, Offset.sub_base W (by decide)⟩
  · exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩

theorem wFrame_cons {W SP : Addr} {o : Nat} {m m' : Mem} (h : Frame (wFrame W SP) m m') :
    Frame (⟨W + BitVec.ofNat 64 o, 16⟩ :: wFrame W SP) m m' := h.mono fun _ hr => List.mem_cons_of_mem _ hr

theorem w_wFrame {W SP : Addr} {d k : Nat}
    (h : (16 ≤ d ∧ d + k ≤ 128) ∨ (216 ≤ d ∧ d + k ≤ 224) ∨ (240 ≤ d ∧ d + k ≤ 2560)) :
    ∃ r ∈ wFrame W SP, Region.Sub ⟨W + BitVec.ofNat 64 d, k⟩ r := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨W + BitVec.ofNat 64 16, 112⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩
  · exact ⟨⟨W + BitVec.ofNat 64 216, 8⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩
  · exact ⟨⟨W + BitVec.ofNat 64 240, 2320⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩

theorem st_wFrame {W SP : Addr} {d k : Nat} (h : d + k ≤ 80) :
    ∃ r ∈ wFrame W SP, Region.Sub ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 d, k⟩ r := by
  rw [add_ofNat_assoc]; exact w_wFrame (.inl ⟨by omega_arith, by omega_arith⟩)

section
variable {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

omit L in
/-- A part of `W` in `oneFrame`. -/
theorem w_oneFrame {D SP : Addr} {n d k : Nat} (h : d + k ≤ 128 ∨ (216 ≤ d ∧ d + k ≤ 224) ∨ (240 ≤ d ∧ d + k ≤ 2560)) :
    ∃ r ∈ oneFrame W D SP n, Region.Sub ⟨W + BitVec.ofNat 64 d, k⟩ r := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨W, 128⟩, by simp, Offset.sub_base W h⟩
  · exact ⟨⟨W + BitVec.ofNat 64 216, 8⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩
  · exact ⟨⟨W + BitVec.ofNat 64 240, 2320⟩, by simp, Offset.sub _ h₁ (by omega_arith)⟩

omit L in
theorem st_oneFrame {D SP : Addr} {n d k : Nat} (h : d + k ≤ 80) :
    ∃ r ∈ oneFrame W D SP n, Region.Sub ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 d, k⟩ r := by
  rw [add_ofNat_assoc]; exact w_oneFrame (.inl (by omega_arith))

/-- The kept values are outside `oneFrame`. -/
theorem kept_oneFrame {D : Addr} {n d : Nat} (hD : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩)
    (h : (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240)) :
    ∀ r ∈ oneFrame W D SP n, (⟨W + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simpa using L.w_w (a := d) (n := 8) (d := 0) (k := 128) (.inr (by omega_arith)) (by omega_arith) (by decide)
  · exact L.w_w (by omega_arith) (by omega_arith) (by decide)
  · exact L.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
  · exact (hD.sub_right (Lay.wSub (by omega_arith))).symm
  · exact (L.stk_w (by omega_arith)).symm

theorem saved_oneFrame {D : Addr} {n : Nat} (hD : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩) :
    ∀ r ∈ oneFrame W D SP n, (savedR W).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simpa using L.w_w (a := 128) (n := 48) (d := 0) (k := 128) (.inr (by decide)) (by decide) (by decide)
  · exact L.w_w (.inl (by decide)) (by decide) (by decide)
  · exact L.w_w (.inl (by decide)) (by decide) (by decide)
  · exact (hD.sub_right (Lay.wSub (by decide))).symm
  · exact (L.stk_w (by decide)).symm

end

end VG.Proof.AesGcm.X86_64

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen)
open VG.Proof.Gcm (Absorbed Ctr xorKs)

/-- After `oneAad`: `J₀`, the additional data absorbed and padded, and the
first counter block. -/
structure OneAad (Ctx W SP : Addr) (H : Block) (iv a : List Byte) (m₀ : Mem) (s : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H
  j0 : blockAt s.mem (W + BitVec.ofNat 64 16) = Spec.Gcm.j0 H iv
  abs : Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H
    (a ++ zeros (padLen a.length))
  cb : blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) = inc32 (Spec.Gcm.j0 H iv)
  frame : Frame (wFrame W SP) m₀ s.mem

section
variable (v : GcmImpl) {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

omit L in
theorem j0Frame_one {m m' : Mem} (h : Frame (j0Frame (W + BitVec.ofNat 64 16) W SP) m m') :
    Frame (wFrame W SP) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact w_wFrame (.inl ⟨by decide, by decide⟩)
  · exact w_wFrame (.inl ⟨by decide, by decide⟩)
  · exact w_wFrame (.inr (.inl ⟨by decide, by decide⟩))
  · exact w_wFrame (.inr (.inr ⟨by decide, by decide⟩))
  · exact ⟨below SP 8, by simp, fun _ h => h⟩

omit L in
theorem absFrame_one {m m' : Mem} (h : Frame (absFrame (W + BitVec.ofNat 64 16) W SP 16) m m') :
    Frame (wFrame W SP) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact st_wFrame (by decide)
  · exact st_wFrame (by decide)
  · exact w_wFrame (.inr (.inr ⟨by decide, by decide⟩))
  · exact ⟨below SP 8, by simp, fun _ h => h⟩

omit L in
theorem tFrame_one {m m' : Mem} (h : Frame (tFrame (W + BitVec.ofNat 64 16) W SP 16) m m') :
    Frame (wFrame W SP) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact st_wFrame (by decide)
  · exact w_wFrame (.inl ⟨by decide, by decide⟩)
  · exact w_wFrame (.inr (.inr ⟨by decide, by decide⟩))
  · exact ⟨below SP 8, by simp, fun _ h => h⟩

omit L in
theorem crFrame_one {D : Addr} {n : Nat} {m m' : Mem} (h : Frame (crFrame (W + BitVec.ofNat 64 16) W SP D n) m m') :
    Frame (oneFrame W D SP n) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨⟨D, n⟩, by simp, fun _ h => h⟩
  · exact st_oneFrame (by decide)
  · exact w_oneFrame (.inr (.inr ⟨by decide, by decide⟩))
  · exact ⟨below SP 8, by simp, fun _ h => h⟩

omit L in
theorem tagFrame_one {o : Nat} {m m' : Mem}
    (h : Frame (tagFrame (W + BitVec.ofNat 64 16) W SP o) m m') :
    Frame (⟨W + BitVec.ofNat 64 o, 16⟩ :: wFrame W SP) m m' := h.sub fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r, hr, hs⟩ := w_wFrame (W := W) (SP := SP) (d := 16) (k := 32) (.inl ⟨by decide, by decide⟩)
    exact ⟨r, List.mem_cons_of_mem _ hr, hs⟩
  · obtain ⟨r, hr, hs⟩ := w_wFrame (W := W) (SP := SP) (d := 96) (k := 16) (.inl ⟨by decide, by decide⟩)
    exact ⟨r, List.mem_cons_of_mem _ hr, hs⟩
  · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
  · obtain ⟨r, hr, hs⟩ := w_wFrame (W := W) (SP := SP) (d := 512) (k := 2048) (.inr (.inr ⟨by decide, by decide⟩))
    exact ⟨r, List.mem_cons_of_mem _ hr, hs⟩
  · exact ⟨below SP 8, by simp, fun _ h => h⟩

/-- `oneAad`. -/
theorem oneAad_ok {D Np A : Addr} {nl al n : Nat} {H : Block} {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s)
    (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H) (h12 : s.gpr .r12 = Np) (hbp : s.gpr .rbp = BitVec.ofNat 64 nl)
    (hN : DataOk (W + BitVec.ofNat 64 16) W SP s Np nl) (hAd : DataOk (W + BitVec.ofNat 64 16) W SP s A al)
    (hDW : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩)
    (haad : s.mem.readW (W + BitVec.ofNat 64 232) 64 = A)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al) :
    WP isa (oneAad v.callees) s (OneAad Ctx W SP H (bytesAt s.mem Np nl) (bytesAt s.mem A al) s.mem) := by
  refine WP.seq (WP.mono (WP.with_rdwr (j0_ok v L ⟨he, hH, h12, hbp, hN⟩)) fun s₁ ⟨jo, hrd₁, hwr₁⟩ => ?_)
  obtain f₁ := wFrame_one (D := D) (n := n) (o := 0) (.inl rfl) (wFrame_cons (j0Frame_one jo.frame))
  have he₁ := jo.env
  obtain kp : ∀ {m m' : Mem}, Frame (oneFrame W D SP n) m m' → ∀ d, (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      m'.readW (W + BitVec.ofNat 64 d) 64 = m.readW (W + BitVec.ofNat 64 d) 64 :=
    fun hf d hd => hf.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (kept_oneFrame L hDW hd)
      (by decide)
  obtain q₁ := he₁.perm.wR (show 232 + 8 ≤ 2560 by decide)
  obtain q₂ := he₁.perm.wR (show 184 + 8 ≤ 2560 by decide)
  obtain ⟨s₂, run₂, h12₂, hbp₂, hbx₂, hg₂, hm₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa [.mov .r12 (.mem (at_ .r15 aadO)),
      .mov .rbp (.mem (at_ .r15 alenO)), .alu32 .xor .rbx (.reg .rbx)] s₁ = some s₂ ∧
      s₂.gpr .r12 = A ∧ s₂.gpr .rbp = BitVec.ofNat 64 al ∧ s₂.gpr .rbx = BitVec.ofNat 64 0 ∧
      (∀ r, r ≠ .r12 → r ≠ .rbp → r ≠ .rbx → s₂.gpr r = s₁.gpr r) ∧ s₂.mem = s₁.mem ∧ s₂.rd = s₁.rd ∧
      s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [he₁.r15, q₁, q₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, kp f₁ 232 (.inr ⟨by decide, by decide⟩), haad]
    · simp [gpr_setReg, gpr_arithFlags, kp f₁ 184 (.inl ⟨by decide, by decide⟩), hal]
    · simp [gpr_setReg, gpr_arithFlags]
    · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
  obtain he₂ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₂ := he₁.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide)) hrd₂ hwr₂
  obtain dAj : ∀ r ∈ j0Frame (W + BitVec.ofNat 64 16) W SP, (⟨A, al⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hAd.st
    · exact hAd.w.sub_right (Lay.wSub (by decide))
    · exact hAd.w.sub_right (Lay.wSub (by decide))
    · exact hAd.w.sub_right (Lay.wSub (by decide))
    · exact hAd.stk.symm
  obtain ha₂ : bytesAt s₂.mem A al = bytesAt s.mem A al := by
    rw [hm₂]; exact bytesAt_frame jo.frame dAj (by have := hAd.lt; omega_arith)
  obtain hai : AbsIn Ctx (W + BitVec.ofNat 64 16) W SP 16 H [] A al s₂ :=
    ⟨he₂, h12₂, hbp₂, hbx₂, hAd.of_eq (by rw [hrd₂, hrd₁]) (by rw [hwr₂, hwr₁]), by rw [hm₂]; exact jo.hH⟩
  refine WP.mono (absorbPad_ok v L (yo := 16) (.inr rfl) hai rfl) fun s₅ hf => ?_
  rw [List.nil_append, ha₂] at hf
  obtain ⟨m₃, fa, ft⟩ := hf.frame
  obtain dS0 : ∀ r ∈ absFrame (W + BitVec.ofNat 64 16) W SP 16, (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 0, 16⟩ : Region).Disjoint r ∧
      (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨L.st_st (.inl (by decide)) (by decide) (by decide), L.st_st (.inr (by decide)) (by decide) (by decide)⟩
    · exact ⟨L.st_st (.inl (by decide)) (by decide) (by decide), L.st_st (.inr (by decide)) (by decide) (by decide)⟩
    · exact ⟨L.st_w (by decide) (.inr ⟨by decide, by decide⟩), L.st_w (by decide) (.inr ⟨by decide, by decide⟩)⟩
    · exact ⟨(L.stk_st (by decide)).symm, (L.stk_st (by decide)).symm⟩
  obtain dT0 : ∀ r ∈ tFrame (W + BitVec.ofNat 64 16) W SP 16, (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 0, 16⟩ : Region).Disjoint r ∧
      (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨L.st_st (.inl (by decide)) (by decide) (by decide), L.st_st (.inr (by decide)) (by decide) (by decide)⟩
    · exact ⟨L.st_w (by decide) (.inr ⟨by decide, by decide⟩), L.st_w (by decide) (.inr ⟨by decide, by decide⟩)⟩
    · exact ⟨L.st_w (by decide) (.inr ⟨by decide, by decide⟩), L.st_w (by decide) (.inr ⟨by decide, by decide⟩)⟩
    · exact ⟨(L.stk_st (by decide)).symm, (L.stk_st (by decide)).symm⟩
  obtain hj₅ : blockAt s₅.mem (W + BitVec.ofNat 64 16) = Spec.Gcm.j0 H (bytesAt s.mem Np nl) := by
    obtain e₁ : blockAt s₅.mem (W + BitVec.ofNat 64 16) = blockAt m₃ (W + BitVec.ofNat 64 16) :=
      blockAt_frame ft fun r hr => by simpa using (dT0 r hr).1
    obtain e₂ : blockAt m₃ (W + BitVec.ofNat 64 16) = blockAt s₁.mem (W + BitVec.ofNat 64 16) := by
      rw [blockAt_frame fa fun r hr => by simpa using (dS0 r hr).1, hm₂]
    rw [e₁, e₂]; exact jo.j0
  refine ⟨hf.env, hf.hH, hj₅, hf.abs (by rw [hm₂]; exact Proof.Gcm.absorbed_nil _ jo.y), ?_, ?_⟩
  · rw [blockAt_frame ft (fun r hr => (dT0 r hr).2), blockAt_frame fa (fun r hr => (dS0 r hr).2), hm₂]
    exact jo.cb
  · have g₁ := j0Frame_one jo.frame
    obtain g₃ := absFrame_one fa
    rw [hm₂] at g₃
    exact (g₁.trans g₃).trans (tFrame_one ft)

end

end VG.Proof.AesGcm.X86_64

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen ghashFrom ghash blocks
  ofBytes toBytes)
open VG.Proof.Gcm (Absorbed Ctr xorKs lensBlock padded)

theorem padded_eq (a c : List Byte) :
    a ++ zeros (padLen a.length) ++ c ++ zeros (padLen (a ++ zeros (padLen a.length) ++ c).length) = padded a c := by
  by_cases hc : c = []
  · subst hc
    have : padLen (a ++ zeros (padLen a.length)).length = 0 := by
      apply Proof.Gcm.padLen_of_mod
      simp only [List.length_append, Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _
    rw [List.append_nil, this, padded, Proof.Gcm.ghashInput_nil]
    simp [zeros]
  · rw [padded, Proof.Gcm.ghashInput_of_ne hc]

section
variable (v : GcmImpl) {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

/-- Where `oneCryptG` reads the `n` bytes it writes at `D`: in place, `D`
(`Q = D`); out of place (`to`), fewer than 16 at `Q`, readable and apart from
`D`, which is as many bytes before the end of `dst` (`[SP + 8]`, of the total
length at `W + 192`). -/
def CryptSrc (to : Bool) (W SP : Addr) (s : State) (D Q : Addr) (n : Nat) : Prop :=
  if to then n < 16 ∧ InRegions (s.rd ++ s.wr) (SP + BitVec.ofNat 64 8) 8 ∧
    s.mem.readW (SP + BitVec.ofNat 64 8) 64 + (s.mem.readW (W + BitVec.ofNat 64 192) 64 - BitVec.ofNat 64 n) = D ∧
    DataOk (W + BitVec.ofNat 64 16) W SP s Q n ∧ (⟨Q, n⟩ : Region).Disjoint ⟨D, n⟩
  else Q = D

omit L in
/-- `oneCryptG`'s first block out of place: the end of `dst` in `r12`, the
length in `rbp` and the data in `rbx`, what `cryptTailG` needs from the
start of a keystream block. -/
theorem oneCryptBlkTo_ok {R : Nat} {icb : Block} {P : Nat} (hP : P % 16 = 0) {D Q : Addr} {n : Nat}
    {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hR : RoundsAt s.mem W R)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = Q) (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n)
    (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n) (hsrc : CryptSrc true W SP s D Q n) :
    WP isa (.block (oneCryptBlk true)) s fun s₁ => CrMid Ctx (W + BitVec.ofNat 64 16) W SP R icb P D n s₁.mem 0 s₁ ∧
      TailSrc true (W + BitVec.ofNat 64 16) W SP s₁ s₁.mem D 0 n Q ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
  obtain q₁ := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  obtain q₂ := he.perm.wR (show 208 + 8 ≤ 2560 by decide)
  obtain q₃ := he.perm.wR (show 192 + 8 ≤ 2560 by decide)
  simp only [CryptSrc, ↓reduceIte] at hsrc
  obtain ⟨hn16, q₄, hD, hQ, hQD⟩ := hsrc
  obtain ⟨s₁, run₁, h12, hbp, hbx, hg₁, hm₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa [.mov .r12 (.mem (at_ .rsp 8)),
      .mov .rax (.mem (at_ .r15 tlenO)), .alu .sub .rax (.mem (at_ .r15 lenO)), .alu .add .r12 (.reg .rax),
      .mov .rbp (.mem (at_ .r15 lenO)), .mov .rbx (.mem (at_ .r15 dataO))] s = some s₁ ∧
      s₁.gpr .r12 = D ∧ s₁.gpr .rbp = BitVec.ofNat 64 n ∧ s₁.gpr .rbx = Q ∧
      (∀ r, r ≠ .r12 → r ≠ .rbp → r ≠ .rbx → r ≠ .rax → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧
      s₁.wr = s.wr := by
    refine ⟨_, by xrun [he.r15, he.rsp, q₁, q₂, q₃, q₄], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, hlen, ← hD]
    · simp [gpr_setReg, gpr_arithFlags, hlen]
    · simp [gpr_setReg, gpr_arithFlags, hdat]
    · intro r a b c d; simp [gpr_setReg, gpr_arithFlags, a, b, c, d]
    all_goals rfl
  simp only [oneCryptBlk, ↓reduceIte]
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  obtain he₁ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide) (by decide)) hrd₁ hwr₁
  refine ⟨⟨he₁, Nat.zero_le _, by rw [h12]; simp, by rw [hbp, Nat.sub_zero], hd.of_eq hrd₁ hwr₁, by rw [hm₁]; exact hR,
    fun hc₀ => by simpa using hc₀, fun _ => by simp [bytesAt]; rfl, rfl, .inr (by omega_arith), Frame.refl _ _⟩,
    ?_, hm₁, hrd₁, hwr₁⟩
  simp only [TailSrc, ↓reduceIte, Nat.sub_zero]
  exact ⟨hbx, hQ.of_eq hrd₁ hwr₁, Or.inr (by simpa using hQD), trivial⟩

/-- `oneCryptG`: counter mode over the `n` bytes kept at `W + 200` (`Q`), from
the first counter block, into `D` (`CryptSrc`: in place, `Q` itself). -/
theorem oneCryptG_ok (to : Bool) {R : Nat} {icb : Block} {P : Nat} (hP : P % 16 = 0) {D Q : Addr} {n : Nat}
    {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hR : RoundsAt s.mem W R)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = Q) (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n)
    (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n) (hsrc : CryptSrc to W SP s D Q n) :
    WP isa (oneCryptG v.callees to) s fun s' => CrOutQ Ctx (W + BitVec.ofNat 64 16) W SP R icb P D n s.mem Q 0 s' ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain q₁ := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  obtain q₂ := he.perm.wR (show 208 + 8 ≤ 2560 by decide)
  obtain q₃ := he.perm.wR (show 192 + 8 ≤ 2560 by decide)
  cases to
  · simp only [CryptSrc, Bool.false_eq_true, ↓reduceIte] at hsrc
    subst hsrc
    simp only [oneCryptG, oneCryptBlk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s₁, run₁, h12, hbp, hbx, hg₁, hm₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa [.mov .r12 (.mem (at_ .r15 dataO)),
        .mov .rbp (.mem (at_ .r15 lenO)), .alu32 .xor .rbx (.reg .rbx)] s = some s₁ ∧
        s₁.gpr .r12 = Q ∧ s₁.gpr .rbp = BitVec.ofNat 64 n ∧ s₁.gpr .rbx = BitVec.ofNat 64 (P % 16) ∧
        (∀ r, r ≠ .r12 → r ≠ .rbp → r ≠ .rbx → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧
        s₁.wr = s.wr := by
      refine ⟨_, by xrun [he.r15, q₁, q₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [gpr_setReg, gpr_arithFlags, hdat]
      · simp [gpr_setReg, gpr_arithFlags, hlen]
      · simp [gpr_setReg, gpr_arithFlags, hP]
      · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
      all_goals rfl
    refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
    obtain he₁ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ := he.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide)) hrd₁ hwr₁
    have := WP.with_rdwr (cryptAl_ok v L (R := R) (icb := icb) (P := P)
      ⟨he₁, h12, hbp, hbx, hd.of_eq hrd₁ hwr₁, by rw [hm₁]; exact hR⟩ hP)
    rw [hm₁] at this
    exact WP.mono this fun s' ⟨o, a, b⟩ => ⟨⟨o.env, o.rounds, o.ctr, fun hc => by
      rw [o.out hc, show bytesAt s.mem Q 0 = [] by simp [bytesAt], List.nil_append, Nat.sub_zero], o.frame⟩,
      a.trans hrd₁, b.trans hwr₁⟩
  · simp only [oneCryptG, ↓reduceIte]
    refine WP.seq (WP.mono (oneCryptBlkTo_ok (R := R) (icb := icb) hP he hR hdat hlen hd hsrc)
      fun s₁ ⟨hmid, hts, hm₁, hrd₁, hwr₁⟩ => ?_)
    obtain hn16 : n < 16 := by simp only [CryptSrc, ↓reduceIte] at hsrc; exact hsrc.1
    have := WP.with_rdwr (cryptTailG_ok v L true hmid (by omega_arith) rfl hts)
    rw [hm₁] at this
    exact WP.mono this fun s' ⟨o, a, b⟩ => ⟨o, a.trans hrd₁, b.trans hwr₁⟩

/-- `oneCrypt`: counter mode over the data, from the first counter block. -/
theorem oneCrypt_ok {R : Nat} {icb : Block} {P : Nat} (hP : P % 16 = 0) {D : Addr} {n : Nat} {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hR : RoundsAt s.mem W R)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D) (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n)
    (hd : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n) :
    WP isa (oneCrypt v.callees) s fun s' => CrOut Ctx (W + BitVec.ofNat 64 16) W SP R icb P D n s.mem s' ∧
      s'.rd = s.rd ∧ s'.wr = s.wr :=
  WP.mono (oneCryptG_ok v L false hP he hR hdat hlen hd (by simp [CryptSrc])) fun _ ⟨o, a, b⟩ =>
    ⟨⟨o.env, o.rounds, o.ctr, fun hc => by
      rw [o.out hc, show bytesAt s.mem D 0 = [] by simp [bytesAt], List.nil_append, Nat.sub_zero], o.frame⟩, a, b⟩

end

end VG.Proof.AesGcm.X86_64

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt StreamRepr ctxH ctxCiph ghashInput gctr inc32 zeros padLen ghashFrom ghash blocks
  ofBytes toBytes)
open VG.Proof.Gcm (Absorbed Ctr xorKs lensBlock padded)

section
variable (v : GcmImpl) {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

/-- `oneTag o`: the ciphertext absorbed, padded, and the tag into `W + o`. -/
theorem tagCiphertext_ok {o R : Nat} (ho : o = 0 ∨ o = 112) {D : Addr} {n N al : Nat} {H : Block} {x : List Byte}
    (hx16 : x.length % 16 = 0) {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hR : RoundsAt s.mem W R) (h12 : s.gpr .r12=D) (hbp : s.gpr .rbp=BitVec.ofNat 64 n) (hbx : s.gpr .rbx=BitVec.ofNat 64 (x.length%16))
    (htl : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (hd : DataOk (W + BitVec.ofNat 64 16) W SP s D n) (hDW : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩) :
    WP isa (tagCiphertext v.callees o) s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧
      Frame (⟨W + BitVec.ofNat 64 o, 16⟩ :: wFrame W SP) s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) = blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 (blockAt s.mem (W + BitVec.ofNat 64 16)) ∧
      (Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H x →
        bytesAt s'.mem (W + BitVec.ofNat 64 o) 16 =
          toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
              zeros (padLen (x ++ bytesAt s.mem D n).length))))
            [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16)))) := by
  obtain kp : ∀ {m m' : Mem}, Frame (oneFrame W D SP n) m m' → ∀ d, (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      m'.readW (W + BitVec.ofNat 64 d) 64 = m.readW (W + BitVec.ofNat 64 d) 64 :=
    fun hf d hd => hf.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (kept_oneFrame L hDW hd)
      (by decide)
  have hlt := hd.lt
  obtain hai : AbsIn Ctx (W + BitVec.ofNat 64 16) W SP 16 H x D n s :=
    ⟨he, h12, hbp, hbx, hd, hH⟩
  refine WP.seq (WP.mono (WP.with_rdwr (absorbPad_ok v L (yo := 16) (.inr rfl) hai hx16))
    fun s₄ ⟨hf, hrd₄, hwr₄⟩ => ?_)
  obtain ⟨m₂, fa, ft⟩ := hf.frame
  have he₄ := hf.env
  obtain g₂ := absFrame_one fa
  obtain f₂ := wFrame_one (D := D) (n := n) (o := 0) (.inl rfl) (wFrame_cons g₂)
  obtain g₄ := tFrame_one ft
  obtain f₄ := wFrame_one (D := D) (n := n) (o := 0) (.inl rfl) (wFrame_cons g₄)
  obtain q₄ := he₄.perm.wR (show 184 + 8 ≤ 2560 by decide)
  obtain q₅ := he₄.perm.wR (show 192 + 8 ≤ 2560 by decide)
  obtain ⟨s₅, run₅, hbx₅, hbp₅, hg₅, hm₅, hrd₅, hwr₅⟩ : ∃ s₅, runBlock isa [.mov .rbx (.mem (at_ .r15 alenO)),
      .mov .rbp (.mem (at_ .r15 tlenO))] s₄ = some s₅ ∧ s₅.gpr .rbx = BitVec.ofNat 64 al ∧
      s₅.gpr .rbp = BitVec.ofNat 64 N ∧ (∀ r, r ≠ .rbx → r ≠ .rbp → s₅.gpr r = s₄.gpr r) ∧ s₅.mem = s₄.mem ∧
      s₅.rd = s₄.rd ∧ s₅.wr = s₄.wr := by
    refine ⟨_, by xrun [he₄.r15, q₄, q₅], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, kp f₄ 184 (.inl ⟨by decide, by decide⟩), kp f₂ 184 (.inl ⟨by decide, by decide⟩), hal]
    · simp [gpr_setReg, kp f₄ 192 (.inl ⟨by decide, by decide⟩), kp f₂ 192 (.inl ⟨by decide, by decide⟩), htl]
    · intro r a b; simp [gpr_setReg, a, b]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₅, run₅, ?_⟩)
  obtain he₅ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₅ := he₄.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₅ _ (by decide) (by decide)) hrd₅ hwr₅
  obtain g₅ : Frame (wFrame W SP) s.mem s₅.mem := by rw [hm₅]; exact g₂.trans g₄
  obtain f₅ : Frame (oneFrame W D SP n) s.mem s₅.mem := wFrame_one (o := 0) (.inl rfl) (wFrame_cons g₅)
  obtain hR₅ : RoundsAt s₅.mem W R := ⟨by rw [kp f₅ 176 (.inl ⟨by decide, by decide⟩)]; exact hR.1, hR.2⟩
  obtain dC : ∀ r ∈ wFrame W SP, (⟨Ctx, 256⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by decide))
    · exact L.kc.symm
  obtain dS0 : ∀ r ∈ absFrame (W + BitVec.ofNat 64 16) W SP 16, (⟨W + BitVec.ofNat 64 16, 16⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa using L.st_st (a := 0) (n := 16) (d := 16) (k := 16) (.inl (by decide)) (by decide) (by decide)
    · simpa using L.st_st (a := 0) (n := 16) (d := 32) (k := 16) (.inl (by decide)) (by decide) (by decide)
    · simpa using L.st_w (a := 0) (n := 16) (d := 512) (k := 256) (by decide) (.inr ⟨by decide, by decide⟩)
    · simpa using (L.stk_st (a := 0) (n := 16) (by decide)).symm
  obtain dT0 : ∀ r ∈ tFrame (W + BitVec.ofNat 64 16) W SP 16, (⟨W + BitVec.ofNat 64 16, 16⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa using L.st_st (a := 0) (n := 16) (d := 16) (k := 16) (.inl (by decide)) (by decide) (by decide)
    · simpa using L.st_w (a := 0) (n := 16) (d := 96) (k := 16) (by decide) (.inr ⟨by decide, by decide⟩)
    · simpa using L.st_w (a := 0) (n := 16) (d := 512) (k := 256) (by decide) (.inr ⟨by decide, by decide⟩)
    · simpa using (L.stk_st (a := 0) (n := 16) (by decide)).symm
  obtain hJ₅ : blockAt s₅.mem (W + BitVec.ofNat 64 16) = blockAt s.mem (W + BitVec.ofNat 64 16) := by
    rw [hm₅, blockAt_frame ft dT0, blockAt_frame fa dS0]
  obtain hH₅ : blockAt s₅.mem (Ctx + BitVec.ofNat 64 240) = H := by rw [hm₅, hf.hH]
  refine WP.mono (WP.with_rdwr (tag_ok v L (by decide) (TagCall.base v) ho he₅ hH₅ hR₅ hJ₅)) fun s₆ ⟨ht, hrd₆, hwr₆⟩ =>
    ⟨ht.env, (wFrame_cons g₅).trans (tagFrame_one ht.frame), by rw [hrd₆, hrd₅, hrd₄],
      by rw [hwr₆, hwr₅, hwr₄], ?_, ht.j, fun hab => ?_⟩
  · have d48 : ∀ r ∈ tagFrame (W + BitVec.ofNat 64 16) W SP o,
        (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simpa using L.st_st (a := 48) (n := 16) (d := 0) (k := 32) (.inr (by decide)) (by decide) (by decide)
      · exact L.st_w (by decide) (.inr ⟨by decide, by decide⟩)
      · exact L.st_w (by decide) (by omega_arith)
      · exact L.st_w (by decide) (.inr ⟨by decide, by decide⟩)
      · exact (L.stk_st (by decide)).symm
    obtain d48a : ∀ r ∈ absFrame (W + BitVec.ofNat 64 16) W SP 16,
        (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact L.st_st (.inr (by decide)) (by decide) (by decide)
      · exact L.st_st (.inr (by decide)) (by decide) (by decide)
      · exact L.st_w (by decide) (.inr ⟨by decide, by decide⟩)
      · exact (L.stk_st (by decide)).symm
    obtain d48t : ∀ r ∈ tFrame (W + BitVec.ofNat 64 16) W SP 16,
        (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact L.st_st (.inr (by decide)) (by decide) (by decide)
      · exact L.st_w (by decide) (.inr ⟨by decide, by decide⟩)
      · exact L.st_w (by decide) (.inr ⟨by decide, by decide⟩)
      · exact (L.stk_st (by decide)).symm
    rw [blockAt_frame ht.frame d48, hm₅, blockAt_frame ft d48t, blockAt_frame fa d48a]
  obtain hw := (hf.abs hab).whole_eq (by
    simp only [List.length_append, Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _)
  rw [ht.out, ciph_frame g₅ dC hR.2, hbx₅, hbp₅, toNat_ofNat_of_lt hN, BitVec.toNat_ofNat, lensBlock_mod_left,
    hm₅, hw]


theorem oneTag_ok {o R : Nat} (ho : o = 0 ∨ o = 112) {D : Addr} {n N al : Nat} {H : Block} {x : List Byte}
    (hx16 : x.length % 16 = 0) {s : State}
    (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H)
    (hR : RoundsAt s.mem W R) (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D)
    (hlen : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n)
    (htl : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (hal : s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al)
    (hd : DataOk (W + BitVec.ofNat 64 16) W SP s D n) (hDW : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩) :
    WP isa (oneTag v.callees o) s fun s' => Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧
      Frame (⟨W + BitVec.ofNat 64 o, 16⟩ :: wFrame W SP) s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) = blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) ∧
      blockAt s'.mem (W + BitVec.ofNat 64 16) = inc32 (blockAt s.mem (W + BitVec.ofNat 64 16)) ∧
      (Absorbed s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H x →
        bytesAt s'.mem (W + BitVec.ofNat 64 o) 16 =
          toBytes (ghashFrom H (ghash H (blocks (x ++ bytesAt s.mem D n ++
              zeros (padLen (x ++ bytesAt s.mem D n).length))))
            [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16)))) := by
  obtain q₁ := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  obtain q₂ := he.perm.wR (show 208 + 8 ≤ 2560 by decide)
  obtain ⟨s₁, run₁, h12, hbp, hbx, hg₁, hm₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa [.mov .r12 (.mem (at_ .r15 dataO)),
      .mov .rbp (.mem (at_ .r15 lenO)), .alu32 .xor .rbx (.reg .rbx)] s = some s₁ ∧
      s₁.gpr .r12 = D ∧ s₁.gpr .rbp = BitVec.ofNat 64 n ∧ s₁.gpr .rbx = BitVec.ofNat 64 (x.length % 16) ∧
      (∀ r, r ≠ .r12 → r ≠ .rbp → r ≠ .rbx → s₁.gpr r = s.gpr r) ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧
      s₁.wr = s.wr := by
    refine ⟨_, by xrun [he.r15, q₁, q₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, hdat]
    · simp [gpr_setReg, gpr_arithFlags, hlen]
    · simp [gpr_setReg, gpr_arithFlags, hx16]
    · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide)) hrd₁ hwr₁
  refine (tagCiphertext_ok v L ho hx16 he₁ (hm₁ ▸ hH) (hm₁ ▸ hR) h12 hbp hbx (hm₁ ▸ htl) hN
    (hm₁ ▸ hal) (hd.of_eq hrd₁ hwr₁) hDW).mono fun t ⟨env,fr,rd,wr,cb,j,tg⟩ =>
    ⟨env,hm₁ ▸ fr,rd.trans hrd₁,wr.trans hwr₁,hm₁ ▸ cb,hm₁ ▸ j,hm₁ ▸ tg⟩

end

end VG.Proof.AesGcm.X86_64
