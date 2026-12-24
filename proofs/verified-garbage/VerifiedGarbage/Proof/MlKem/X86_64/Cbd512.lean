module

public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd512
public import VerifiedGarbage.Proof.MlKem.X86_64.Cbd16Avx2
public import VerifiedGarbage.Proof.MlKem.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.Mem16
import VerifiedGarbage.Proof.MlKem.X86_64.VLay42
import VerifiedGarbage.Proof.MlKem.X86_64.YNtt
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
meta import VerifiedGarbage.Impl.MlKem.X86_64.Cbd512

-- separate module: what imports `Cbd16Avx2` does not load the proofs of the transforms with AVX-512

/-!
# ML-KEM on x86-64: `vg_mlkem16_cbd2_avx512`

A word of 16 bits of the input, moved down by a nibble's place, names the nibble's coefficient in a row of the table
(`cbd_lut`), which holds each twice.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open Cbd16 (cbd2_16K bP fP val)

/-- 8 words. -/
theorem xload_ok {s : State} {d : XReg} {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 16) :
    WP isa (.block [.vmovdquLoad .l128 d m]) s fun s' => Same [d] s s' ∧ ∀ e < 8, s'.zword d e = wordAt s.mem (s.ea m) e := by
  refine WP.block_cons_iff.mpr ⟨s.setV .l128 d (s.mem.readW (s.ea m) 128) 0, by
    simp only [exec, State.load128]
    rw [ifp h]; rfl, WP.block_nil ⟨⟨fun r hr e _ => ?_, rfl, rfl, rfl, rfl, rfl⟩, fun e he => ?_⟩⟩
  · have hr : r ≠ d := by simpa using hr
    simp [State.zword, State.zlane, State.lane, State.setV, hr]
  · have : (s.setV .l128 d (s.mem.readW (s.ea m) 128) 0).zlane d (e / 8) = s.mem.readW (s.ea m) 128 := by
      rw [Nat.div_eq_of_lt he]; simp [State.zlane, State.lane, State.setV]
    rw [State.zword, this, Nat.mod_eq_of_lt he]
    rw [show word (s.mem.readW (s.ea m) 128) e = (s.mem.readW (s.ea m) 128).extractLsb' (8 * (2 * e)) (8 * 2) by
      rw [← Nat.mul_assoc]; rfl, readW_extract _ _ (by omega)]
    rfl

/-- The rows `cbd16` reads. -/
theorem cbd_rows : ∀ e < 32, rowW 165 e = BitVec.ofNat 16 (e / 4) ∧ rowW 166 e = BitVec.ofNat 16 (4 * (e % 4)) ∧
    (rowW 167 e).toNat = (cbdX e + 3329 - cbdY e) % 3329 := by decide +kernel

/-- The coefficient of a nibble of a word. -/
theorem cbd_lut (m : Mem) (p : Addr) {r : Nat} (hr : r < 4) :
    (rowW 167 (((m.readW p 16) >>> (4 * r)).toNat % 32)).toNat =
      (cbdX ((m (p + BitVec.ofNat 64 (r / 2))).toNat / 16 ^ (r % 2)) + 3329 -
        cbdY ((m (p + BitVec.ofNat 64 (r / 2))).toNat / 16 ^ (r % 2))) % 3329 := by
  rw [(cbd_rows _ (Nat.mod_lt _ (by decide))).2.2]
  have h : ((m.readW p 16) >>> (4 * r)).toNat % 32 % 16 = (m (p + BitVec.ofNat 64 (r / 2))).toNat / 16 ^ (r % 2) % 16 := by
    have e := byte_readW m p (w := 16) (k := r / 2) (by omega)
    rw [← e]
    generalize m.readW p 16 = x
    have := x.isLt
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow] <;> omega
  have hx : ∀ a b, a % 16 = b % 16 → cbdX a = cbdX b ∧ cbdY a = cbdY b := fun a b h => by
    rw [cbdX, cbdX, cbdY, cbdY]; omega
  rw [(hx _ _ h).1, (hx _ _ h).2]

/-- After `i` groups of sixteen bytes. -/
structure CbdI (s₀ : State) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rdi, .rsi, .r9] s₀ s
  frame : Frame [sR (fP s₀)] s₀.mem s.mem
  rdi : s.gpr .rdi = bP s₀ + BitVec.ofNat 64 (16 * i)
  rsi : s.gpr .rsi = fP s₀ + BitVec.ofNat 64 (64 * i)
  c : ∀ e < 32, s.zword .xmm1 e = rowW 165 e ∧ s.zword .xmm2 e = rowW 166 e ∧ s.zword .xmm3 e = rowW 167 e
  done : ∀ k < 32 * i, (wordAt s.mem (fP s₀) k).toNat = val s₀ k

section
variable {s₀ : State} (hp : cbd2_16K.pre s₀)
include hp

theorem cbd_step {i : Nat} (hi : i < 8) {s : State} (h : CbdI s₀ i s) :
    WP isa (.block cbdStep) s fun s' => CbdI s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have ea0 : s.ea (at_ .rdi 0) = bP s₀ + BitVec.ofNat 64 (16 * i) := by rw [ea_at, add_ofNat_zero, h.rdi]
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdquLoad .l128 .xmm0 (at_ .rdi 0)] : List Instr))).mpr
    (WP.mono (xload_ok (by
      rw [ea0, h.keep.2.1, h.keep.2.2, hp.1]
      exact ⟨_, List.mem_cons_self, Offset.contains_base _ (by omega) (by omega)⟩)) fun s1 ⟨u1, v1⟩ => ?_)
  refine wp_zop (upd_permw s1 .xmm0 .xmm1 .xmm0) fun s2 u2 => wp_zop (upd_srlv s2 .xmm0 .xmm0 .xmm2) fun s3 u3 =>
    wp_zop (upd_permw s3 .xmm0 .xmm0 .xmm3) fun s4 u4 => ?_
  have S4 : Same [.xmm0] s s4 := (((u1.trans u2.same).trans u3.same).trans u4.same).mono (by decide)
  have v4 : ∀ e < 32, (s4.zword .xmm0 e).toNat = val s₀ (32 * i + e) := fun e he => by
    obtain ⟨c1, c2, c3⟩ := h.c e he
    obtain ⟨r1, r2, _⟩ := cbd_rows e he
    have w2 : s2.zword .xmm0 e = wordAt s.mem (bP s₀ + BitVec.ofNat 64 (16 * i)) (e / 4) := by
      rw [u2.val e he, u1.other _ (by decide) e he, c1, r1, BitVec.toNat_ofNat, show e / 4 % 2 ^ 16 % 32 = e / 4 by omega, v1 _ (by omega), ea0]
    have w3 : s3.zword .xmm0 e = wordAt s.mem (bP s₀ + BitVec.ofNat 64 (16 * i)) (e / 4) >>> (4 * (e % 4)) := by
      rw [u3.val e he, State.srlvWord, u2.other _ (by decide) e he, u1.other _ (by decide) e he, c2, r2, BitVec.toNat_ofNat,
        show 4 * (e % 4) % 2 ^ 16 = 4 * (e % 4) by omega, ite_eq_left (by omega), w2]
    rw [u4.val e he, w3, u3.other _ (by decide) _ (Nat.mod_lt _ (by decide)), u2.other _ (by decide) _ (Nat.mod_lt _ (by decide)),
      u1.other _ (by decide) _ (Nat.mod_lt _ (by decide)), (h.c _ (Nat.mod_lt _ (by decide))).2.2, wordAt, cbd_lut _ _ (by omega)]
    have hb : s.mem (wAddr (bP s₀ + BitVec.ofNat 64 (16 * i)) (e / 4) + BitVec.ofNat 64 (e % 4 / 2)) =
        (bytesAt s₀.mem (bP s₀) 128).getD ((32 * i + e) / 2) 0 := by
      rw [wAddr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, VG.Proof.MlKem.bytesAt_getD _ _ (by omega),
        show 16 * i + (2 * (e / 4) + e % 4 / 2) = (32 * i + e) / 2 by omega]
      exact bytes_frame h.frame (by simpa using hp.2.2.1) (by decide) _ (by omega)
    rw [val, samplePolyCBD2_val _ (by rw [n_eq]; omega), nibble, q_eq, ← hb, show (32 * i + e) % 2 = e % 4 % 2 by omega]
  have ea4 : s4.ea (at_ .rsi 0) = fP s₀ + BitVec.ofNat 64 (64 * i) := by rw [ea_at, add_ofNat_zero, S4.gpr, h.rsi]
  have hc : (sR (fP s₀)).Contains (fP s₀ + BitVec.ofNat 64 (64 * i)) 64 := Offset.contains_base _ (by omega) (by omega)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Store (at_ .rsi 0) .xmm0] : List Instr))).mpr
    (WP.mono (zstore_ok (by rw [ea4, S4.wr, h.keep.2.2, hp.2.1]; exact ⟨_, List.mem_cons_self, hc⟩)) fun s5 e5 => ?_)
  rw [ea4, S4.mem] at e5
  have g5 : s5.gpr = s.gpr := by rw [e5]; exact S4.gpr
  have k5 : Keep [] s s5 := ⟨fun r _ => by rw [g5], by rw [e5]; exact S4.rd, by rw [e5]; exact S4.wr⟩
  have z5 : ∀ r, r ≠ .xmm0 → ∀ e < 32, s5.zword r e = s.zword r e := fun r hr e he => by
    rw [e5]; exact S4.other r (by simpa using hr) e he
  have m5 : s5.mem = s.mem.writeW (fP s₀ + BitVec.ofNat 64 (64 * i)) (s4.zmm .xmm0) := by rw [e5]
  clear e5
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm 16)] : List Instr))).mpr
    (WP.mono (add_ok s5 .rdi (c := 16) (by decide)) fun s6 o6 => WP.mono (add_ok s6 .rsi (c := 64) (by decide)) fun s7 o7 =>
      ⟨?_, by rw [o7.keep.gpr (by decide), o6.keep.gpr (by decide), g5]⟩)
  have m7 : s7.mem = s5.mem := by rw [o7.mem, o6.mem]
  exact {
    keep := (((h.keep.trans k5).trans o6.keep).trans o7.keep).mono (by decide)
    frame := by rw [m7, m5]; exact h.frame.writeW (r := sR (fP s₀)) (by simp) _ hc
    rdi := by rw [o7.keep.gpr (by decide), o6.val, g5, h.rdi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rsi := by rw [o7.val, o6.keep.gpr (by decide), g5, h.rsi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    c := fun e he => by
      rw [o7.zw, o7.zw, o7.zw, o6.zw, o6.zw, o6.zw, z5 _ (by decide) e he, z5 _ (by decide) e he, z5 _ (by decide) e he]; exact h.c e he
    done := fun k hk => by
      rw [m7, m5, wordAt_write512 _ _ (by omega) _ (by omega)]
      split
      · rename_i hki
        rw [zmm_word _ _ (by omega), v4 _ (by omega), show 32 * i + k % 32 = k by omega]
      · exact h.done k (by omega) }

theorem cbd_main : WP isa cbd16 s₀ fun s => Keep [.rcx, .rdi, .rsi, .r9] s₀ s ∧ Frame [sR (fP s₀)] s₀.mem s.mem ∧
    ∀ k < 256, (wordAt s.mem (fP s₀) k).toNat = val s₀ k := by
  refine WP.seq (WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩)
  have o1 : One .r9 (s₀.syms zTbl) s₀ (s₀.setReg .r9 (s₀.syms zTbl)) := one_of ..
  generalize s₀.setReg .r9 (s₀.syms zTbl) = s1 at o1
  refine WP.mono (zrows_ok [(.xmm1, 165), (.xmm2, 166), (.xmm3, 167)] (by decide) (by decide) (by rw [o1.val, o1.syms])) fun s2 ⟨u2, v2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v2
  refine WP.seq (WP.mono (rcxLoop_ok (by decide) (by decide) (CbdI s₀) (fun _ _ _ _ o h => {
      keep := (h.keep.trans o.keep).mono (by decide)
      frame := by rw [o.mem]; exact h.frame
      rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
      rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
      c := fun e he => by rw [o.zw, o.zw, o.zw]; exact h.c e he
      done := by rw [o.mem]; exact h.done }) (fun i hi s h => cbd_step hp hi h) {
      keep := (o1.keep.trans (rs' := []) ⟨fun r _ => by rw [u2.gpr], u2.rd, u2.wr⟩).mono (by decide)
      frame := by rw [u2.mem, o1.mem]; exact Frame.refl _ _
      rdi := by rw [u2.gpr, o1.keep.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
      rsi := by rw [u2.gpr, o1.keep.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
      c := fun e he => ⟨v2.1 e he, v2.2.1 e he, v2.2.2 e he⟩
      done := fun k hk => absurd hk (by omega) }) fun s3 h3 => ?_)
  vrunm
  exact ⟨h3.keep, h3.frame, h3.done⟩

end

theorem cbd16_correct (s : State) (hs : cbd2_16K.pre s) :
    ∃ t s', Exec isa cbd16 s t s' ∧ abiPreserved s s' ∧ cbd2_16K.post s s' := by
  obtain ⟨t, s', he, hk, hf, hd⟩ := cbd_main hs
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf (by simpa using hs.2.2.2.2)),
    polyIsW_of_toNat fun k hk => hd k (by rw [n_eq] at hk; omega)⟩

theorem cbd16_ct : ConstantTime isa cbd2_16K.pre cbd2_16K.pub cbd16 :=
  VG.Taint.constantTime (A := taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rsp])
    (fun _ _ _ _ hp => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2])
    (by taint_decide)

end VG.Proof.MlKem.X86_64.Z
