module

public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Steps
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Aes.AArch64.Aese.Ctr32
import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
import VerifiedGarbage.Proof.Framework.Contract

/-!
# Interleaved counter mode and GHASH on AArch64: `dec`

Untrusted: everything here is checked by Lean. `finish_ok`: `Y` and the
counter stored back; `decM_ok`: `Impl.Gcm.AArch64.Stitch.dec to` meets `DPostT` from a state of
`KPreM`, for any `ghPart` that is GHASH (`Gh8Ok`), the plaintext over the text or, out of place, at the destination.
-/

@[expose] public section

namespace VG.Proof.Gcm.AArch64.Stitch

open VG VG.AArch64
open VG.AArch64.RegUpd (v_setV_self v_setV_of_ne gpr_setV mem_setV rd_setV wr_setV sp_setV v_write
  gpr_write gpr_write_self gpr_write_of_ne mem_write rd_write wr_write sp_write)
open VG.Proof.Aes.AArch64 (DataInv DataInvM dataInvM_self dataInvM_frame dataInvM_store1 ctr32_of_dataInvM keyStream)
open VG.Proof.Aes.AArch64.Aese (sw32)
open VG.Proof.Gcm.AArch64.Pmull (ext8 VOnly blockAt_store ext8_ext8)
open VG.Spec.Gcm (Block blockAt blocksAt inc32 aesWith ghashFrom ctr32)
open VG.Impl.Gcm.AArch64.Stitch

/-- What `finish` leaves. -/
structure FPost (s₀ : State) (to : Bool) (hb : Nat → Block) (s : State) : Prop where
  y : blockAt s.mem (stp s₀ + BitVec.ofNat 64 16) = yh s₀ hb (8 * nb s₀)
  ctr : blockAt s.mem (stp s₀ + BitVec.ofNat 64 48) = Nat.repeat inc32 (8 * nb s₀) (icb s₀)
  data : DataInvM s₀.mem s.mem (dp s₀) (op s₀ to) (8 * nb s₀) (8 * nb s₀) (kst s₀)
  frame : Frame [yR s₀, cR s₀, oR s₀ to] s₀.mem s.mem
  gpr : ∀ r, r ∉ kRegsT to → s.gpr r = s₀.gpr r
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem finish_ok {s₀ : State} {to : Bool} (hp : KPreM s₀ to) {hb : Nat → Block} {s : State}
    (hI : LInv s₀ to hb (nb s₀) (nb s₀) s) : WP isa (.block finish) s (FPost s₀ to hb) := by
  have hn := hp.n16
  have hs := hp.wrap_s
  have g20 : s.gpr .x20 = stp s₀ := hI.gpr _ (notMem_kRegsT _ (by decide))
  have e60 : stp s₀ + BitVec.ofNat 64 60 = stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12 := by
    rw [Offset.add_add]
  have hy : InRegions s.wr (s.gpr .x20 + BitVec.ofNat 64 16) 16 := by rw [hI.wr, g20]; exact hp.y_in
  have hc : InRegions s.wr (s.gpr .x20 + BitVec.ofNat 64 60) 4 := by
    rw [hI.wr, g20, e60]
    exact CallLay.inRegions_sub hp.c_in (by omega_using []) (by omega_using [])
  rw [finish, WP.block_cons_iff]
  refine ⟨_, Pmull.exec_rev64b Y Y _, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, Pmull.exec_strq (t := Y) (off := 16) (by decide) (by decide)
    (by simpa only [wr_setV, gpr_setV] using hy), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_rev32, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_str_w (off := 60) (by decide) (by
    simpa only [wr_write, gpr_write_of_ne _ _ _ (show Reg.x20 ≠ Reg.x12 by decide), wr_setV, gpr_setV] using hc),
    WP.block_nil ?_⟩
  simp only [gpr_write_of_ne _ _ _ (show Reg.x20 ≠ Reg.x12 by decide), gpr_setV, gpr_write_self, g20,
    v_setV_self, mem_setV, mem_write, State.read, sw32, e60]
  have hx10 : BitVec.setWidth Size.w.bits (s.gpr .x10) = ctr0 s₀ + BitVec.ofNat 32 (8 * nb s₀) := by
    have := hI.x10; simp only [State.read] at this; exact this
  rw [hx10]
  generalize hm₁ : s.mem.write (stp s₀ + BitVec.ofNat 64 16) 16 (VRevOp.eval .rev64b (s.v Y)) = m₁
  -- `Y`.
  have fy : Frame [yR s₀] s.mem m₁ := by
    rw [← hm₁]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hy₁ : blockAt m₁ (stp s₀ + BitVec.ofNat 64 16) = yh s₀ hb (8 * nb s₀) := by
    rw [← hm₁, blockAt_store, hI.y, ext8_ext8]
  -- The counter block, apart from `Y` and the data.
  have hcb : ∀ k < 16, m₁ (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 k) =
      s₀.mem (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 k) := fun k hk => by
    rw [fy.bytes (R := cR s₀) (by simp only [List.mem_singleton, forall_eq]; exact hp.y_c.symm)
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk]
    exact hI.frame.bytes (R := cR s₀) (by simp only [List.mem_singleton, forall_eq]; exact hp.o_c.symm)
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk
  have hcb₁ : blockAt m₁ (stp s₀ + BitVec.ofNat 64 48) = icb s₀ :=
    Proof.Gcm.blockAt_congr fun k hk => hcb k hk
  have hlo : rev32 (m₁.readW (stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12) 32) = ctr0 s₀ := by
    rw [Proof.Aes.AArch64.icb_lo, hcb₁]
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, hI.sp, hI.rd, hI.wr⟩
  · -- `Y`, apart from the counter word.
    dsimp only
    rw [← hy₁]
    refine Proof.Gcm.blockAt_congr fun k hk => ?_
    exact ((Frame.refl [⟨stp s₀ + BitVec.ofNat 64 48 + BitVec.ofNat 64 12, 4⟩] m₁).writeW
      (List.mem_singleton_self _) _ (Region.contains_self _ _)).bytes (R := yR s₀)
      (by simp only [List.mem_singleton, forall_eq]
          exact hp.y_c.sub_right (Offset.sub_base _ (by omega_using [])))
      (by show (16 : Nat) ≤ 2 ^ 64; decide) hk
  · -- The counter.
    dsimp only
    rw [← hcb₁]
    refine Proof.Aes.AArch64.ctr_after fun k hk => ?_
    rw [Proof.Aes.AArch64.writeW_apply, Proof.Aes.AArch64.off_toNat _ (by omega_using [hk]) (by omega_using []), hlo]
    by_cases h : 12 ≤ k
    · rw [ite_eq_left h, ite_eq_left (show k - 12 < 32 / 8 by omega_using [hk]), ite_eq_right (show ¬ k < 12 by omega_using [h]),
        BitVec.setWidth_eq]
      congr 3
      apply BitVec.eq_of_toNat_eq; simp
    · rw [ite_eq_right h, ite_eq_right (show ¬ 2 ^ 64 + k - 12 < 32 / 8 by omega_using []),
        ite_eq_left (show k < 12 by omega_using [h])]
  · -- The data.
    dsimp only
    refine dataInvM_frame (rs := [yR s₀, cR s₀]) ?_ ?_ (by omega_using [hn])
      (by have := hI.data; rw [show 8 * nb s₀ = 8 * nb s₀ from rfl] at this; exact this)
    · rw [← hm₁]
      exact (((Frame.refl _ _).write (List.mem_cons_self ..) _ (Region.contains_self _ _)).writeW
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
        (Offset.contains_base _ (by omega_using []) (by omega_using [])))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (show (⟨op s₀ to, 16 * (8 * nb s₀)⟩ : Region) = oR s₀ to by simp [oR]; omega_using []) ▸ hp.o_y
      · exact (show (⟨op s₀ to, 16 * (8 * nb s₀)⟩ : Region) = oR s₀ to by simp [oR]; omega_using []) ▸ hp.o_c
  · -- The frame.
    dsimp only
    rw [← hm₁]
    exact ((hI.frame.mono fun r hr => by simp at hr ⊢; exact .inr (.inr hr)).write (List.mem_cons_self ..) _
      (Region.contains_self _ _)).writeW (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _
      (Offset.contains_base _ (by omega_using []) (by omega_using []))
  · have hk := (kRegsT_not hr).1
    simp only [kRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    dsimp only
    rw [gpr_write_of_ne _ _ _ hk.2.2.2.1, hI.gpr r hr]

/-! ## The loops -/

/-- The decryption to `x15`: over the text, or out of place. -/
theorem openBuffers_ok {s₀ : State} (hp : KPreM s₀ true) (gh : Gh8Ok) :
    WP isa openBuffers s₀ (DPostT s₀ true) := by
  unfold openBuffers
  refine WP.seq (WP.mono (setup_ok hp (blockO s₀)) fun s₁ hI₁ => ?_)
  refine WP.seq (WP.mono (byRounds_ok hp (f := decLoop) hI₁ fun s hI => decLoop_ok hp gh hI)
    fun s₂ hI₂ => ?_)
  refine WP.mono (finish_ok hp hI₂) fun s' h => ⟨ctr32_of_dataInvM h.data, h.ctr, ?_, h.frame,
    h.gpr, h.sp, h.rd, h.wr⟩
  rw [h.y]
  rfl

/-- Calling the shared kernel preserves the link register for the architectural return. -/
theorem openCall_ok {s : State} (hp : KPreM s true) (gh : Gh8Ok) :
    WP isa openCall s (fun u => DPostT s true u (kRegsT true ++ linkRegs)) := by
  have hp' : KPreM s.callEntry true := ⟨hp.rounds, hp.nb1, hp.k_in, hp.y_in, hp.c_in, hp.d_in, hp.o_in,
    hp.t_in, hp.o_k, hp.o_y, hp.o_c, hp.o_t, hp.d_o, hp.y_c, hp.wrap_d, hp.wrap_o, hp.wrap_k, hp.wrap_t, hp.wrap_s,
    hp.tbl⟩
  obtain ⟨tr, u, run, h⟩ := openBuffers_ok hp' gh
  refine ⟨_, _, Exec.call (call_callEntry s) run ?_, h.data, h.ctr, h.y, h.frame, ?_, h.sp, h.rd, h.wr⟩
  · simp only [isa, ret, h.gpr .x30 (by decide), ite_true]
  · intro r hr
    simp only [List.mem_append, not_or] at hr
    exact (h.gpr r hr.1).trans (s.callEntry_gpr hr.2)

/-- The decryption to `op s₀ to`: over the text, whose address it passes as
the destination, or out of place. -/
theorem decM_ok {s₀ : State} {to : Bool} (hp : KPreM s₀ to) (gh : Gh8Ok) :
    WP isa (dec to) s₀ (fun u => DPostT s₀ to u (kRegsT true ++ linkRegs)) := by
  cases to with
  | true => exact openCall_ok hp gh
  | false =>
    let u := s₀.write .x .x15 (dp s₀)
    have ru : runBlock isa [.addImm .x .x15 .x23 0] s₀ = some u := by
      rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_nil]
      simp [u, dp, State.read, Size.bits]
    have pu : KPreM u true := ⟨hp.rounds, hp.nb1, hp.k_in, hp.y_in, hp.c_in, hp.d_in, hp.o_in,
      hp.t_in, hp.o_k, hp.o_y, hp.o_c, hp.o_t, fun _ => .inl rfl, hp.y_c, hp.wrap_d, hp.wrap_o, hp.wrap_k, hp.wrap_t,
      hp.wrap_s, hp.tbl⟩
    refine WP.seq (WP.of_runBlock ⟨u, ru, WP.mono (openCall_ok pu gh) fun t z => ?_⟩)
    refine ⟨z.data, z.ctr, z.y, z.frame, ?_, z.sp, z.rd, z.wr⟩
    intro r h
    exact (z.gpr r h).trans (gpr_write_of_ne _ _ _ fun e => h (e ▸ List.mem_cons_self))

end VG.Proof.Gcm.AArch64.Stitch
