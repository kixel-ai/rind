module
public import Rind.X86_64.RsazMulPrepare
public import Rind.X86_64.RsazMulNormalize
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- The last column fits, so the discarded high digits are zero. -/
theorem result_val {s u v w : S} {n : Nat} {rest : List Region} {A N B F : Addr}
    (h : Pre s n rest) (r : Ready s u A N B F n rest) (i : Inv u v A N B F 9)
    (out : Normal v w (s.vg.gpr .rdi) F) :
    ∃ Q, Q < 2 ^ 1044 ∧ limbs (word320 w.vg.mem (s.vg.gpr .rdi)) 36 * 2 ^ 1044 =
      limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 +
      limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36 * Q := by
  obtain ⟨Q, hQ, hv⟩ := i.val
  obtain ⟨d, hd⟩ := out.sum
  rw [show 116 * 9 = 1044 by rfl] at hQ hv
  rw [show 4 * 9 = 36 by rfl, r.prod, r.modulus] at hv
  exact ⟨Q, hQ, by rw [no_carry hQ hv hd h.lt, hv]⟩

/-- Bytes pushed on entry survive the nine rounds and the result stores. -/
theorem saved_words {s u v w : S} {n : Nat} {rest : List Region} {A N B F : Addr}
    (h : Pre s n rest) (r : Ready s u A N B F n rest) (i : Inv u v A N B F 9)
    (out : Normal v w (s.vg.gpr .rdi) F)
    (x : Addr) (c1 : (s.vg.gpr .rsp).toNat ≤ x.toNat + 48) (c2 : x.toNat + 8 ≤ (s.vg.gpr .rsp).toNat) :
    w.vg.mem.readW x 64 = (pushes s.vg.mem (s.vg.gpr .rsp) s.vg.gpr).readW x 64 := by
  have hf := r.far
  have ho := h.oR
  unfold Off at ho
  have hr := h.hR
  apply readW_congr; intro j hj
  have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  rw [out.mem _ (by bv_omega), i.mem _ (by bv_omega), r.saved _ (by bv_omega) (by bv_omega)]

set_option maxHeartbeats 2000000 in
/-- The epilogue restores the ABI state and forgets only the private stack bytes. -/
theorem finish_ok {s u v w : S} {n : Nat} {rest : List Region} {A N B F : Addr}
    (h : Pre s n rest) (r : Ready s u A N B F n rest) (i : Inv u v A N B F 9)
    (out : Normal v w (s.vg.gpr .rdi) F) :
    ∃ t, execBlock I tailE w = some (t, epiTrace (s.vg.gpr .rsp)) ∧ Post s t := by
  have near := r.near
  have far := r.far
  have lo := h.lo
  have oR := h.oR
  unfold Off at oR
  have hR := h.hR
  obtain ⟨t, hx, e_sp, _, e15, e14, e13, e12, ebp, ebx, eg, ewr, emem, erd, elo⟩ :=
    epi_ok w F (s.vg.gpr .rsp) (n + ((s.vg.gpr .rsp).toNat - F.toNat)) rest
      (by rw [out.gpr, i.rsp]) (by rw [out.gpr, i.gpr .rbp (by decide), r.rbp])
      (by rw [out.wr, i.wr, r.ctx.wr]) (by omega) (by omega)
  have outside (y : Addr) (hy : y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat) :
      (s.vg.gpr .rsp).toNat - F.toNat ≤ (y - F).toNat := by
    rw [BitVec.toNat_sub]
    have := y.isLt
    have := F.isLt
    have := (s.vg.gpr .rsp).isLt
    rcases hy with hy | hy <;> omega
  have keep : ∀ y : Addr, y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      t.vg.mem y = w.vg.mem y := by
    intro y hy; rw [emem]; exact mul4x.lose_byte _ _ _ _ _ (outside y hy)
  have words : ∀ k, k < 40 → word320 t.vg.mem (s.vg.gpr .rdi) (8 * k) =
      word320 w.vg.mem (s.vg.gpr .rdi) (8 * k) := by
    intro k hk
    have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    simp only [word320, ite_eq_left (show 8 * k < 320 by omega)]
    apply readW_congr; intro j hj; apply keep
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    bv_omega
  refine ⟨t, hx, fun k hk => ?_, fun k h1 h2 => ?_, ?_, fun y hy1 hy2 => ?_, fun g hg => ?_, ?_, ?_, ?_⟩
  · rw [words k (by omega)]; exact out.bnd k hk
  · rw [words k h2, ← r.top k h1 h2]
    simp only [word320, ite_eq_left (show 8 * k < 320 by omega)]
    apply readW_congr; intro j hj
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    rw [out.mem _ (by bv_omega), i.mem _ (by bv_omega)]
  · rw [limbs_congr 36 (fun k hk => words k (by omega))]
    exact result_val h r i out
  · rw [keep _ hy2, out.mem _ (by omega), i.mem _ (le_trans (by omega) (outside y hy2)), r.keeps _ hy1 hy2]
  · have top5 := saved_words h r i out
    obtain ⟨v15, v14, v13, v12, vbp, vbx⟩ := pushes_saved' s.vg.mem (s.vg.gpr .rsp) s.vg.gpr (by omega)
    cases g
    all_goals first
      | (exfalso; exact hg (by decide))
      | exact e_sp
      | (rw [ebx, top5 _ (by bv_omega) (by bv_omega), vbx])
      | (rw [ebp, top5 _ (by bv_omega) (by bv_omega), vbp])
      | (rw [e12, top5 _ (by bv_omega) (by bv_omega), v12])
      | (rw [e13, top5 _ (by bv_omega) (by bv_omega), v13])
      | (rw [e14, top5 _ (by bv_omega) (by bv_omega), v14])
      | (rw [e15, top5 _ (by bv_omega) (by bv_omega), v15])
      | (rw [eg .r8 (by decide), out.gpr, i.gpr .r8 (by decide), r.r8])
  · rw [erd, out.rd, i.rd, r.rd]
  · rw [ewr, h.wr, Nat.add_sub_cancel]
  · rw [elo, out.lo, i.lo, r.lo]

end rind.x86_64.rsaz_mul
