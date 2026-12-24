module

public import VerifiedGarbage.Impl.MlKem.X86_64.Kg512
public import VerifiedGarbage.Proof.MlKem.X86_64.Enc512
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKg
public import VerifiedGarbage.Proof.MlKem.X86_64.KgRow
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlKem.X86_64.Kg512
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-KEM on x86-64: K-PKE key generation with AVX-512

The functions of `Impl/MlKem/X86_64/Kg512.lean`: `Z.keygen` meets `kpkeKgK` (`wp_keygen`), and
`Z.kgNtt` and `Z.kgRow` meet `kgNttK` and `kgRowK` (`wp_kgNtt`, `wp_kgRow`) with `ŝ` and `ê` kept
as the functions leave them (`kgRep`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Z

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Z
open VG.Spec.MlKem (Zq Poly)
open VG.Proof.MlKem.X86_64 (Rep wordAt wAddr pR)
open VG.Spec.Sha3 (bytesAt)

/-! ## The transforms -/

def moutW (b : Nat) (m : Regs) : List M × Regs := ([.st b (m.at b)], m)

/-- `nttW` after its loads. -/
def fwdW : List M := (mpieces regs0 (mnttL ++ (List.range 8).map moutW)).1

/-- Word `e` of row `j` of its output. -/
def outW' (j e : Nat) : E := bif Nat.blt j 8 then .v 8 7 (32 * j + e) else .junk

theorem fwdW_run : outOk outW' (init.run fwdR fwdW) = true := by lit_decide
theorem fwdW_all : fwdW.all M.ok = true := by lit_decide
theorem fwdW_fn (p o : Reg) : nttW p o = load8 p ++ fwdW.flatMap (M.code o) := by kernel_rfl

theorem nttW_ok {F : Poly} {s : State} {p o : Reg} (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16)
    (hp : Covers [⟨s.gpr p, 512⟩] (s.rd ++ s.wr)) (hw : Covers [pR (s.gpr o)] s.wr)
    (hF : ∀ i < 256, Rep 1 (wordAt s.mem (s.gpr p) i) F[i]!) :
    WP isa (.block (nttW p o)) s fun s' =>
      (∀ i < 256, Rep 8 (wordAt s'.mem (s.gpr o) i) (VG.Spec.MlKem.ntt F)[i]!) ∧ Kept (s.gpr o) s s' := by
  rw [fwdW_fn, ntt_eq_nttL]
  refine WP.mono (body_ok (fwd_ok F) fwdW_all fwdW_run h9 hq hp hw hF) fun s' ⟨h, k1, k2, k3, k4, k5, k6⟩ =>
    ⟨fun i hi => ?_, k1, k2, k3, k4, k5, k6⟩
  have h0 := h (i / 32) (by omega) (i % 32) (by omega)
  rw [outW', Nat.blt_eq.mpr (show i / 32 < 8 by omega), show 32 * (i / 32) + i % 32 = i by omega] at h0
  exact h0

/-! ## `ByteEncode₁₂` -/

open VG.Proof.MlKem.X86_64.S4 (ZUpd wp_zbin)

theorem p_rows : ∀ e < 32, rowW 162 e = (if e % 2 = 0 then 1#16 else 4096#16) ∧
    (∀ h < 2, 2 * (e % 8) + h < 12 → (rowW 163 e).extractLsb' (8 * h) 8 = BitVec.ofNat 8 ((2 * (e % 8) + h) / 3 * 4 + (2 * (e % 8) + h) % 3)) ∧
    (e < 24 → rowW 164 e = BitVec.ofNat 16 (e / 6 * 8 + e % 6)) := by decide +kernel

theorem byte_zword (s : State) (r : XReg) {l i : Nat} (hi : i < 16) :
    byte (s.zlane r l) i = (s.zword r (8 * l + i / 2)).extractLsb' (8 * (i % 2)) 8 := by
  rw [State.zword, show (8 * l + i / 2) / 8 = l by omega, show (8 * l + i / 2) % 8 = i / 2 by omega]
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [byte, word, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and, show 8 * (i % 2) + t < 16 by omega]
  exact congrArg _ (by omega)

/-- 32 values of 12 bits next to each other. -/
theorem put_ok {s : State} (h6 : ∀ e < 32, s.zword .xmm6 e = rowW 162 e) (h7 : ∀ e < 32, s.zword .xmm7 e = rowW 163 e)
    (h8 : ∀ e < 32, s.zword .xmm8 e = rowW 164 e) {v : Nat → Nat} (hv : ∀ e < 32, (s.zword .xmm0 e).toNat = v e ∧ v e < 4096) :
    WP isa (.block [zb .vpmaddwd .xmm0 .xmm0 .xmm6, zb .vpshufb .xmm0 .xmm0 .xmm7, pw .xmm0 .xmm8 .xmm0]) s fun s' => Same [.xmm0] s s' ∧
      ∀ P < 384, (s'.zword .xmm0 (P / 16)).getLsbD (P % 16) = (v (P / 12)).testBit (P % 12) := by
  refine wp_dop (dupd_madd s .xmm0 .xmm0 .xmm6) fun s1 u1 => wp_zbin fun s2 u2 => wp_zop (upd_permw s2 .xmm0 .xmm8 .xmm0) fun s3 u3 =>
    WP.block_nil ⟨((u1.same.trans (zupd_same u2)).trans u3.same).mono (by decide), fun P hP => ?_⟩
  have S2 := (u1.same.trans (zupd_same u2))
  obtain ⟨l, i, u, hl, hi, hu, rfl⟩ : ∃ l i u, l < 4 ∧ i < 12 ∧ u < 8 ∧ P = 96 * l + 8 * i + u :=
    ⟨P / 96, P % 96 / 8, P % 8, by omega, by omega, by omega, by omega⟩
  have hb : byte (s1.zlane .xmm7 l) i = BitVec.ofNat 8 (i / 3 * 4 + i % 3) := by
    have := (p_rows (8 * l + i / 2) (by omega)).2.1 (i % 2) (by omega) (by omega)
    rw [show 2 * ((8 * l + i / 2) % 8) + i % 2 = i by omega] at this
    rw [byte_zword _ _ (by omega), u1.same.other _ (by decide) _ (by omega), h7 _ (by omega), this]
  have hs : (s2.zlane .xmm0 l).getLsbD (8 * i + u) = (s1.zlane .xmm0 l).getLsbD (32 * (i / 3) + (8 * (i % 3) + u)) := by
    have hd : (i / 3 * 4 + i % 3) < 16 := by omega
    rw [u2.val l hl, show ZBinOp.sse .vpshufb = .pshufb from rfl, XBinOp.eval, getLsbD_ofBytes _ (by omega) hu,
      hb]
    have hm : (BitVec.ofNat 8 (i / 3 * 4 + i % 3)).msb = false := by rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
    have hn : ((BitVec.ofNat 8 (i / 3 * 4 + i % 3)).extractLsb' 0 4).toNat = i / 3 * 4 + i % 3 := by
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]; omega
    dsimp only
    rw [hm, hn, ite_eq_right (by decide), byte, BitVec.getLsbD_extractLsb', decide_eq_true hu, Bool.true_and]
    exact congrArg _ (by omega)
  have hj : (s1.zdword .xmm0 (4 * l + i / 3)).toNat = 2 ^ 12 * v (2 * (4 * l + i / 3) + 1) + v (2 * (4 * l + i / 3)) := by
    obtain ⟨j, hj⟩ : ∃ j, j = 4 * l + i / 3 := ⟨_, rfl⟩
    have hj' : j < 16 := by omega
    obtain ⟨a1, a2⟩ := hv (2 * j) (by omega)
    obtain ⟨b1, b2⟩ := hv (2 * j + 1) (by omega)
    rw [← hj, u1.val j hj', h6 _ (by omega), h6 _ (by omega), (p_rows _ (by omega)).1, (p_rows _ (by omega)).1, ite_eq_left (by omega), ite_eq_right (by omega),
      muls_ofNat (by omega) (by decide), muls_ofNat (by omega) (by decide), a1, b1, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      show (1#16).toNat = 1 from rfl, show (4096#16).toNat = 4096 from rfl]
    omega
  have hz : (s3.zword .xmm0 ((96 * l + 8 * i + u) / 16)).getLsbD ((96 * l + 8 * i + u) % 16) = (s2.zlane .xmm0 l).getLsbD (8 * i + u) := by
    have he : (96 * l + 8 * i + u) / 16 = 6 * l + i / 2 := by omega
    rw [u3.val _ (by omega), S2.other .xmm8 (by decide) _ (by omega), h8 _ (by omega), (p_rows _ (by omega)).2.2 (by omega), BitVec.toNat_ofNat, he,
      show ((6 * l + i / 2) / 6 * 8 + (6 * l + i / 2) % 6) % 2 ^ 16 % 32 = 8 * l + i / 2 by omega, State.zword,
      show (8 * l + i / 2) / 8 = l by omega, show (8 * l + i / 2) % 8 = i / 2 by omega, word, BitVec.getLsbD_extractLsb',
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, show 16 * (i / 2) + (96 * l + 8 * i + u) % 16 = 8 * i + u by omega]
  have hd : (s1.zlane .xmm0 l).getLsbD (32 * (i / 3) + (8 * (i % 3) + u)) = (s1.zdword .xmm0 (4 * l + i / 3)).toNat.testBit (8 * (i % 3) + u) := by
    change _ = (s1.zdword .xmm0 (4 * l + i / 3)).getLsbD _
    rw [State.zdword, show (4 * l + i / 3) / 4 = l by omega, show (4 * l + i / 3) % 4 = i / 3 by omega, dword, BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega), Bool.true_and]
  rw [hz, hs, hd, hj, Nat.testBit_two_pow_mul_add _ (hv _ (by omega)).2]
  split
  · rw [show (96 * l + 8 * i + u) / 12 = 2 * (4 * l + i / 3) by omega, show (96 * l + 8 * i + u) % 12 = 8 * (i % 3) + u by omega]
  · rw [show (96 * l + 8 * i + u) / 12 = 2 * (4 * l + i / 3) + 1 by omega, show (96 * l + 8 * i + u) % 12 = 8 * (i % 3) + u - 12 by omega]

/-- The constants of `put12`, with the factor `z`. -/
structure PK (z : Zq) (s : State) : Prop where
  c : ∀ e < 32, s.zword .xmm5 e = 1#16 ∧ s.zword .xmm11 e = zw z ∧ s.zword .xmm12 e = zw z * 62209#16 ∧ s.zword .xmm15 e = 3329#16
  p : ∀ e < 32, s.zword .xmm6 e = rowW 162 e ∧ s.zword .xmm7 e = rowW 163 e ∧ s.zword .xmm8 e = rowW 164 e
  r9 : s.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)

theorem PK.of {z : Zq} {s s' : State} (h : PK z s) (hv : ∀ r ∈ [XReg.xmm5, .xmm6, .xmm7, .xmm8, .xmm11, .xmm12, .xmm15], ∀ e < 32, s'.zword r e = s.zword r e)
    (h9 : s'.gpr .r9 = s.gpr .r9) : PK z s' := by
  refine ⟨fun e he => ?_, fun e he => ?_, by rw [h9]; exact h.r9⟩
  · rw [hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he]; exact h.c e he
  · rw [hv _ (by decide) e he, hv _ (by decide) e he, hv _ (by decide) e he]; exact h.p e he

/-- `s'` is `s` with the 32 values `v` of 12 bits after the bytes at `o`. -/
structure Put (o : Reg) (v : Nat → Zq) (s s' : State) : Prop where
  keep : Keep [o] s s'
  syms : s'.syms = s.syms
  vec : ∀ r, r ∉ [XReg.xmm0, .xmm1] → ∀ e < 32, s'.zword r e = s.zword r e
  ptr : s'.gpr o = s.gpr o + BitVec.ofNat 64 48
  frame : Frame [⟨s.gpr o, 48⟩] s.mem s'.mem
  bits : ∀ P < 384, (s'.mem (s.gpr o + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (v (P / 12)).val.testBit (P % 12)

theorem put12_ok {o : Reg} {z : Zq} {s : State} (hc : PK z s) {y : Nat → Zq}
    (hy : ∀ e < 32, ((s.zword .xmm0 e).toInt - ((y e).val : Int)) % 3329 = 0) (hw : Covers [⟨s.gpr o, 48⟩] s.wr) :
    WP isa (.block (put12 o)) s (Put o (fun e => z * y e) s) := by
  rw [show put12 o = mt .xmm0 .xmm1 .xmm11 .xmm12 ++
    (([zb .vpmulhw .xmm1 .xmm0 .xmm5, zb .vpandq .xmm1 .xmm1 .xmm15, zb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr) ++
    (([zb .vpmaddwd .xmm0 .xmm0 .xmm6, zb .vpshufb .xmm0 .xmm0 .xmm7, pw .xmm0 .xmm8 .xmm0] : List Instr) ++
    (([.kStore8 (at_ o 0) .r9 .xmm0] : List Instr) ++ ([.alu .add o (.imm (BitVec.ofNat 32 48))] : List Instr)))) from rfl]
  refine WP.block_append_iff.mpr (WP.mono (mt_ok (by decide) (by decide) (by decide) (by decide) fun e he => (hc.c e he).2.2.2) fun s1 ⟨u1, v1⟩ => ?_)
  refine WP.block_append_iff.mpr (WP.mono (cadd_ok (by decide) (by decide) (fun e he => by rw [u1.other _ (by decide) e he]; exact (hc.c e he).1)
    (fun e he => by rw [u1.other _ (by decide) e he]; exact (hc.c e he).2.2.2)) fun s2 ⟨u2, v2⟩ => ?_)
  have S2 : Same [.xmm0, .xmm1] s s2 := (u1.trans u2).mono (by decide)
  have k2 : PK z s2 := hc.of (fun r hr e he => S2.other r (fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
    rcases h with rfl | rfl <;> simp at hr) e he) (by rw [S2.gpr])
  refine WP.block_append_iff.mpr (WP.mono (put_ok (fun e he => (k2.p e he).1) (fun e he => (k2.p e he).2.1) (fun e he => (k2.p e he).2.2)
    (v := fun e => (z * y e).val) fun e he => ?_) fun s3 ⟨u3, v3⟩ => ?_)
  · rw [v2 e he, v1 e he (by rw [(hc.c e he).2.1]; exact (hc.c e he).2.2.1), (hc.c e he).2.1, cadd_rep (mont_rep z (hy e he))]
    exact ⟨rfl, Nat.lt_trans (VG.Proof.MlKem.val_lt _) (by decide)⟩
  have S3 : Same [.xmm0, .xmm1] s s3 := (S2.trans u3).mono (by decide)
  refine WP.block_append_iff.mpr (WP.mono (kSt_ok (n := 48) (by decide +kernel) (by decide) (by rw [u3.gpr]; exact k2.r9) (by rw [S3.gpr, S3.wr]; exact hw))
    fun s4 ⟨m, e4, f4, v4⟩ => WP.mono (add_ok s4 o (c := 48) (by decide)) fun s5 o5 => ?_)
  rw [S3.gpr] at f4 v4
  rw [S3.mem] at f4
  subst e4
  exact {
    keep := ⟨fun r hr => by rw [o5.keep.gpr hr]; exact congrFun S3.gpr r, o5.keep.2.1.trans S3.rd, o5.keep.2.2.trans S3.wr⟩
    syms := o5.syms.trans S3.syms
    vec := fun r hr e he => by rw [o5.zw]; exact S3.other r hr e he
    ptr := by rw [o5.val]; exact congrArg (· + _) (congrFun S3.gpr o)
    frame := by rw [o5.mem]; exact f4
    bits := fun P hP => by
      rw [o5.mem]
      change (m _).getLsbD _ = _
      rw [v4 _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, zmm_bit _ _ (by omega),
        show 8 * (P / 8) + P % 8 = P by omega]
      exact v3 P hP }

/-- The bytes of a polynomial, from their bits. -/
theorem e12_bytes {m : Mem} {out : Addr} {F : Poly}
    (h : ∀ P < 3072, (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12)) :
    bytesAt m out 384 = Spec.MlKem.encode12 F := by
  refine enc_bytes (d := 12) (by decide) (fun a ha => ?_) fun P hP => ?_
  · rw [Vector.toList_map] at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_trans (VG.Proof.MlKem.val_lt x) (by decide)
  · have hn : P / 12 < 256 := by omega
    rw [h P hP, getElem!_pos F _ hn, getElem!_pos (F.map Fin.val) _ hn, Vector.getElem_map]

/-- 32 more coefficients. -/
theorem bits_next {out : Addr} {i : Nat} (hi : i < 8) {F : Poly} {v : Nat → Zq} {m m' : Mem}
    (hf : Frame [⟨out + BitVec.ofNat 64 (48 * i), 48⟩] m m')
    (h : ∀ P < 384 * i, (m (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12))
    (hn : ∀ P < 384, (m' (out + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (v (P / 12)).val.testBit (P % 12))
    (hv : ∀ e < 32, v e = F[32 * i + e]!) :
    ∀ P < 384 * (i + 1), (m' (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12) := fun P hP => by
  by_cases hPi : P < 384 * i
  · rw [hf.bytes (R := ⟨out, 48 * i⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.base_disjoint out (Nat.le_refl _) (by omega)) (show 48 * i ≤ _ by omega) (show P / 8 < 48 * i by omega)]
    exact h P hPi
  · obtain ⟨Q, rfl⟩ : ∃ Q, P = 384 * i + Q := ⟨P - 384 * i, by omega⟩
    have a := hn Q (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hv _ (by omega)] at a
    rw [show (384 * i + Q) / 8 = 48 * i + Q / 8 by omega, show (384 * i + Q) % 8 = Q % 8 by omega, a,
      show (384 * i + Q) / 12 = 32 * i + Q / 12 by omega, show (384 * i + Q) % 12 = Q % 12 by omega]

/-- The constants of `put12`. -/
theorem pRows_ok {z zn : Nat} {c : Zq} (hz : z < 165) (hn : zn < 165) (h : ∀ e < 32, rowW z e = zw c ∧ rowW zn e = zw c * 62209#16) {s : State}
    (h9 : s.gpr .r9 = s.syms zTbl) (hq : ∀ e < 32, s.zword .xmm15 e = 3329#16) :
    WP isa (.block (pRows z zn)) s fun s' => PK c s' ∧ Keep [.r9] s s' ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
      ∀ r, r ∉ [XReg.xmm5, .xmm6, .xmm7, .xmm8, .xmm11, .xmm12] → ∀ e < 32, s'.zword r e = s.zword r e := by
  refine (WP.block_append_iff (M := isa) (l₁ := ([(.xmm5, 82), (.xmm6, 162), (.xmm7, 163), (.xmm8, 164), (.xmm11, z), (.xmm12, zn)] : List (XReg × Nat)).map
    fun p => zrow p.1 p.2)).mpr (WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s1 ⟨u1, v1⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil] at v1 u1
  obtain ⟨v5, v6, v7, v8, v11, v12⟩ := v1
  have o2 : One .r9 (BitVec.ofNat 64 (2 ^ 48 - 1)) s1 (s1.setReg .r9 (BitVec.ofNat 64 (2 ^ 48 - 1))) := one_of ..
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  generalize s1.setReg .r9 (BitVec.ofNat 64 (2 ^ 48 - 1)) = s2 at o2
  refine ⟨⟨fun e he => ⟨?_, ?_, ?_, ?_⟩, fun e he => ⟨?_, ?_, ?_⟩, o2.val⟩, ⟨fun r hr => by rw [o2.keep.gpr hr, u1.gpr], o2.keep.2.1.trans u1.rd,
    o2.keep.2.2.trans u1.wr⟩, o2.mem.trans u1.mem, o2.syms.trans u1.syms, fun r hr e he => by rw [o2.zw, u1.other r hr e he]⟩
  · rw [o2.zw, v5 e he]; exact (one_rows e he).2.1.2.2.2
  · rw [o2.zw, v11 e he]; exact (h e he).1
  · rw [o2.zw, v12 e he]; exact (h e he).2
  · rw [o2.zw, u1.other _ (by decide) e he]; exact hq e he
  · rw [o2.zw, v6 e he]
  · rw [o2.zw, v7 e he]
  · rw [o2.zw, v8 e he]

/-! ## `dk` -/

/-- `2⁻¹⁶`. -/
abbrev rI : Zq := Spec.MlKem.ofNat 169

theorem rI_mul (v : Zq) : rI * (κ 131 * v) = v := by
  rw [← zq_mul_assoc, show rI * κ 131 = κ 128 by decide +kernel, zq_one_mul]

theorem z_rows : (∀ e < 32, rowW 82 e = zw rI ∧ rowW 83 e = zw rI * 62209#16) ∧
    ∀ e < 32, rowW 9 e = zw (κ 128) ∧ rowW 10 e = zw (κ 128) * 62209#16 := by decide +kernel

/-- After `i` groups of the polynomial `F`, whose factor is at `p`, to `out`, from `σ`. -/
structure DI (σ : State) (p out : Addr) (F : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rsi, .rdi] σ s
  syms : s.syms = σ.syms
  k : PK rI s
  rsi : s.gpr .rsi = p + BitVec.ofNat 64 (64 * i)
  rdi : s.gpr .rdi = out + BitVec.ofNat 64 (48 * i)
  frame : Frame [⟨out, 384⟩] σ.mem s.mem
  bits : ∀ P < 384 * i, (s.mem (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12)

theorem PK.one {z : Zq} {r : Reg} {v : BitVec 64} {s s' : State} (o : One r v s s') (h : PK z s) (h9 : r ≠ .r9) : PK z s' :=
  h.of (fun r _ e _ => o.zw r e) (o.keep.gpr (by simpa using Ne.symm h9))

theorem DI.rcx {σ : State} {p out : Addr} {F : Poly} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s') (h : DI σ p out F i s) : DI σ p out F i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  syms := o.syms.trans h.syms
  k := h.k.one o (by decide)
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  frame := by rw [o.mem]; exact h.frame
  bits := by rw [o.mem]; exact h.bits

section
variable {σ : State} {p out : Addr} {F : Poly} (hF : Fac σ.mem p F) (hp : Covers [pR p] (σ.rd ++ σ.wr)) (ho : Covers [⟨out, 384⟩] σ.wr)
  (dp : Region.Disjoint (pR p) ⟨out, 384⟩)
include hF hp ho dp

theorem dk_step {i : Nat} (hi : i < 8) {s : State} (h : DI σ p out F i s) :
    WP isa (.block dkStep) s fun s' => DI σ p out F (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have ea : s.ea (at_ .rsi 512) = p + BitVec.ofNat 64 (2 * (256 + 32 * i)) := by
    rw [ea_at, h.rsi, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * i + 512 = 2 * (256 + 32 * i) by omega]
  have f1 := h.frame
  refine (WP.block_append_iff (M := isa) (l₁ := ([.vmovdqu32Load .xmm0 (at_ .rsi 512)] : List Instr))).mpr (WP.mono (zload_ok (by
    rw [ea, h.keep.2.1, h.keep.2.2]
    exact hp _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩)) fun s1 u1 => ?_)
  refine wp_zop (upd_rol s1 .xmm0 .xmm0) fun s2 u2 => WP.block_append_iff.mpr ?_
  have S2 : Same [.xmm0] s s2 := (u1.same.trans u2.same).mono (by decide)
  have hout : (⟨out, 384⟩ : Region).Contains (out + BitVec.ofNat 64 (48 * i)) 48 := Offset.contains_base _ (by omega) (by omega)
  refine WP.mono (put12_ok (o := .rdi) (z := rI) (y := fun e => κ 131 * F[32 * i + e]!) (h.k.of (fun r hr e he => S2.other r (fun h => by
    rw [List.mem_singleton.mp h] at hr; exact absurd hr (by decide)) e he) (by rw [S2.gpr])) (fun e he => ?_) ?_) fun s3 P => ?_
  · have := (hF (32 * i + (e + 1 - 2 * (e % 2))) (by omega)).2
    rw [u2.val e he, u1.val _ (by omega), ea, wordAt_off, show 256 + 32 * i + (e + 1 - 2 * (e % 2)) = 256 + (32 * i + (e + 1 - 2 * (e % 2))) by omega,
      wordAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dp) (by omega)]
    rw [show 32 * i + (e + 1 - 2 * (e % 2)) + 1 - 2 * ((32 * i + (e + 1 - 2 * (e % 2))) % 2) = 32 * i + e by omega] at this
    exact this.2.2
  · rw [S2.gpr, S2.wr, h.rdi, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, hout⟩).trans ho
  have hr : s2.gpr .rdi = out + BitVec.ofNat 64 (48 * i) := by rw [S2.gpr, h.rdi]
  have fP := P.frame
  have bP := P.bits
  rw [hr, S2.mem] at fP
  rw [hr] at bP
  refine WP.mono (add_ok s3 .rsi (c := 64) (by decide)) fun s4 o4 => ⟨?_, by rw [o4.keep.gpr (by decide), P.keep.gpr (by decide), S2.gpr]⟩
  exact {
    keep := (((h.keep.trans (show Keep [] s s2 from ⟨fun r _ => by rw [S2.gpr], S2.rd, S2.wr⟩)).trans P.keep).trans o4.keep).mono (by decide)
    syms := by rw [o4.syms, P.syms, S2.syms]; exact h.syms
    k := PK.one o4 (h.k.of (fun r hr e he => by
      have h0 : r ∉ [XReg.xmm0, .xmm1] := fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
        rcases h with rfl | rfl <;> simp at hr
      rw [P.vec r h0 e he, S2.other r (fun h => h0 (by rw [List.mem_singleton.mp h]; decide)) e he]) (by rw [P.keep.gpr (by decide), S2.gpr])) (by decide)
    rsi := by rw [o4.val, P.keep.gpr (by decide), S2.gpr, h.rsi]; exact ptr_step ..
    rdi := by rw [o4.keep.gpr (by decide), P.ptr, hr]; exact ptr_step ..
    frame := by
      rw [o4.mem]
      exact h.frame.trans (fP.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)
    bits := by rw [o4.mem]; exact bits_next hi fP h.bits bP fun e he => rI_mul _ }

theorem dkLoop_ok (hk : PK rI σ) (h1 : σ.gpr .rsi = p) (h2 : σ.gpr .rdi = out) :
    WP isa (rcxLoop 8 dkStep) σ (DI σ p out F 8) :=
  rcxLoop_ok (by decide) (by decide) (DI σ p out F) (fun _ _ _ _ o h => h.rcx o) (fun i hi s h => dk_step hF hp ho dp hi h) {
    keep := Keep.refl _ _
    syms := rfl
    k := hk
    rsi := by rw [h1, Nat.mul_zero, add_ofNat_zero]
    rdi := by rw [h2, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    bits := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-! ## The transforms and `dk` -/

open DecMul (cov_one)

/-- Polynomial `N` of `se`, at `rcx`. -/
abbrev rP (s : State) (N : Nat) : Poly := VG.Proof.MlKem.polyAtW 16 s.mem (s.gpr .rcx + BitVec.ofNat 64 (512 * N))

/-- What `nttP` needs. -/
structure NIn (k : Nat) (s : State) : Prop where
  k1 : 1 ≤ k
  k4 : k ≤ 4
  cr : Covers [⟨s.gpr .rcx, 1024 * k⟩] (s.rd ++ s.wr)
  cs : Covers [⟨s.gpr .rsi, 1024 * k⟩] s.wr
  ce : Covers [⟨s.gpr .rdx, 1024 * k⟩] s.wr
  cd : Covers [⟨s.gpr .rdi, 384 * k⟩] s.wr
  rs : Region.Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ⟨s.gpr .rsi, 1024 * k⟩
  re : Region.Disjoint ⟨s.gpr .rcx, 1024 * k⟩ ⟨s.gpr .rdx, 1024 * k⟩
  se : Region.Disjoint ⟨s.gpr .rsi, 1024 * k⟩ ⟨s.gpr .rdx, 1024 * k⟩
  ds : Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rsi, 1024 * k⟩
  de : Region.Disjoint ⟨s.gpr .rdi, 384 * k⟩ ⟨s.gpr .rdx, 1024 * k⟩
  red : VG.Proof.MlKem.VecReducedW 16 s.mem (s.gpr .rcx) (2 * k)

abbrev nRegs : List Reg := [.rcx, .rsi, .rdi, .r9, .r10, .r11]

abbrev nW (k : Nat) (s : State) : List Region := [⟨s.gpr .rsi, 1024 * k⟩, ⟨s.gpr .rdx, 1024 * k⟩]

/-- After `a` transforms of `s` and `b` of `e`, with the pointer `o`. -/
structure NT (k : Nat) (s₀ : State) (o : Addr) (a b : Nat) (s : State) : Prop extends Base nRegs (nW k s₀) s₀ s where
  rsi : s.gpr .rsi = s₀.gpr .rsi
  rdi : s.gpr .rdi = s₀.gpr .rdi
  rcx : s.gpr .rcx = s₀.gpr .rcx + BitVec.ofNat 64 (512 * (a + b))
  r11 : s.gpr .r11 = o
  fac : ∀ j < a, Fac s.mem (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) (VG.Spec.MlKem.ntt (rP s₀ j))
  wor : ∀ j < b, ∀ i < 256, Rep 8 (wordAt s.mem (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * j)) i) (VG.Spec.MlKem.ntt (rP s₀ (k + j)))[i]!

theorem NT.r10 {k : Nat} {s₀ : State} {o : Addr} {a b : Nat} {v : BitVec 64} {s s' : State} (u : One .r10 v s s') (h : NT k s₀ o a b s) : NT k s₀ o a b s' where
  toBase := h.toBase.one u (by decide) (by decide)
  rsi := by rw [u.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [u.keep.gpr (by decide)]; exact h.rdi
  rcx := by rw [u.keep.gpr (by decide)]; exact h.rcx
  r11 := by rw [u.keep.gpr (by decide)]; exact h.r11
  fac := by rw [u.mem]; exact h.fac
  wor := by rw [u.mem]; exact h.wor

/-- After `j` polynomials of `dk`. -/
structure ND (k : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  keep : Keep nRegs s₀ s
  frame : Frame (⟨s₀.gpr .rdi, 384 * k⟩ :: nW k s₀) s₀.mem s.mem
  c : PK rI s
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (384 * j)
  fac : ∀ j < k, Fac s.mem (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) (VG.Spec.MlKem.ntt (rP s₀ j))
  wor : ∀ j < k, ∀ i < 256, Rep 8 (wordAt s.mem (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * j)) i) (VG.Spec.MlKem.ntt (rP s₀ (k + j)))[i]!
  done : ∀ i < j, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i)) 384 = Spec.MlKem.encode12 (VG.Spec.MlKem.ntt (rP s₀ i))

theorem ND.r10 {k : Nat} {s₀ : State} {j : Nat} {v : BitVec 64} {s s' : State} (u : One .r10 v s s') (h : ND k s₀ j s) : ND k s₀ j s' where
  keep := (h.keep.trans u.keep).mono (by decide)
  frame := by rw [u.mem]; exact h.frame
  c := h.c.one u (by decide)
  rsi := by rw [u.keep.gpr (by decide)]; exact h.rsi
  rdi := by rw [u.keep.gpr (by decide)]; exact h.rdi
  fac := by rw [u.mem]; exact h.fac
  wor := by rw [u.mem]; exact h.wor
  done := by rw [u.mem]; exact h.done

theorem wor_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} (hd : ∀ r ∈ rs, (pR p).Disjoint r) {b : Nat} {f : Poly}
    (h : ∀ e < 256, Rep b (wordAt m p e) f[e]!) : ∀ e < 256, Rep b (wordAt m' p e) f[e]! := fun e he => by
  rw [wordAt_frame hf hd (by omega)]; exact h e he

section
variable {k : Nat} {s₀ : State} (I : NIn k s₀)
include I

theorem n_word {m : Mem} (hf : Frame (nW k s₀) s₀.mem m) {N : Nat} (hN : N < 2 * k) {n : Nat} (hn : n < 256) :
    (wordAt m (s₀.gpr .rcx + BitVec.ofNat 64 (512 * N)) n).toNat = ((rP s₀ N)[n]!).val := by
  have := I.k4
  have hs : Region.Sub ⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩ ⟨s₀.gpr .rcx, 1024 * k⟩ := Offset.sub_base _ (by omega)
  rw [word_keep hf (fun r hr => ?_) hn]
  · exact VG.Proof.MlKem.polyIsW_toNat ⟨I.red N hN, rfl⟩ hn
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact I.rs.sub_left hs
    · exact I.re.sub_left hs

theorem n_src {s : State} (h : Base nRegs (nW k s₀) s₀ s) {N : Nat} (hN : N < 2 * k) :
    Covers [⟨s₀.gpr .rcx + BitVec.ofNat 64 (512 * N), 512⟩] (s.rd ++ s.wr) := by
  have := I.k4
  rw [h.keep.2.1, h.keep.2.2]
  exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cr

theorem ns_step {j : Nat} (hj : j < k) {s : State} (h : NT k s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) j 0 s) :
    WP isa nttGB s fun s' => NT k s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * (j + 1))) (j + 1) 0 s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  rw [nttGB, WP.block_append_iff]
  refine WP.mono (nttG_ok (F := rP s₀ j) h.r9 h.q (by rw [h.rcx]; exact n_src I h.toBase (by omega)) ?_ fun i hi => ?_) fun s1 ⟨F, K⟩ => ?_
  · rw [h.r11, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cs
  · rw [h.rcx]; exact Rep.of_can (n_word I h.frame (by omega) hi)
  rw [h.r11] at F K
  have b1 := h.toBase.kept K ⟨_, List.mem_cons_self .., (Offset.sub_base _ (by omega) : Region.Sub ⟨_, 1024⟩ ⟨_, 1024 * k⟩)⟩
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toBase := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rsi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rsi
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; exact F
      · exact (h.fac j' (by omega)).frame K.frame fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega)
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem ne_step {j : Nat} (hj : j < k) {s : State} (h : NT k s₀ (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * j)) k j s) :
    WP isa nttWB s fun s' => NT k s₀ (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * (j + 1))) k (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  rw [nttWB, WP.block_append_iff]
  refine WP.mono (nttW_ok (F := rP s₀ (k + j)) h.r9 h.q (by rw [h.rcx]; exact n_src I h.toBase (by omega)) ?_ fun i hi => ?_) fun s1 ⟨F, K⟩ => ?_
  · rw [h.r11, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.ce
  · rw [h.rcx]; exact Rep.of_can (n_word I h.frame (by omega) hi)
  rw [h.r11] at F K
  have b1 := h.toBase.kept K ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (Offset.sub_base _ (by omega) : Region.Sub ⟨_, 1024⟩ ⟨_, 1024 * k⟩)⟩
  refine WP.mono (add2_ok s1 .rcx .r11 (c := 512) (c' := 1024) (by decide) (by decide)) fun s3 ⟨s2, o2, o3⟩ => ⟨?_, by
    rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]⟩
  exact {
    toBase := (b1.one o2 (by decide) (by decide)).one o3 (by decide) (by decide)
    rsi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rsi
    rdi := by rw [o3.keep.gpr (by decide), o2.keep.gpr (by decide), K.gpr]; exact h.rdi
    rcx := by rw [o3.keep.gpr (by decide), o2.val, K.gpr, h.rcx]; exact ptr_step ..
    r11 := by rw [o3.val, o2.keep.gpr (by decide), K.gpr, h.r11]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o3.mem, o2.mem]
      exact (h.fac j' hj').frame K.frame fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (I.se.sub_left (Offset.sub_base _ (by omega))).sub_right (Offset.sub_base _ (by omega))
    wor := fun j' hj' => by
      rw [o3.mem, o2.mem]
      by_cases e : j' = j
      · subst e; exact F
      · exact wor_frame K.frame (fun r hr => by
          rw [List.mem_singleton.mp hr]
          exact Offset.disjoint _ (by omega) (by omega) (by omega)) (h.wor j' (by omega)) }

theorem nd_step {j : Nat} (hj : j < k) {s : State} (h : ND k s₀ j s) :
    WP isa (.seq (rcxLoop 8 dkStep) (.block [.alu .add .rsi (.imm 512)])) s fun s' => ND k s₀ (j + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have := I.k4
  have hd : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * j), 384⟩ ⟨s₀.gpr .rdi, 384 * k⟩ := Offset.sub_base _ (by omega)
  refine WP.seq (WP.mono (dkLoop_ok (h.fac j hj) ?_ ?_ ((I.ds.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd) h.c h.rsi h.rdi) fun s1 D => ?_)
  · rw [h.keep.2.1, h.keep.2.2]
    exact Covers.right ((Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cs)
  · rw [h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans I.cd
  refine WP.mono (add_ok s1 .rsi (c := 512) (by decide)) fun s2 o => ⟨?_, by rw [o.keep.gpr (by decide), D.keep.gpr (by decide)]⟩
  exact {
    keep := ((h.keep.trans D.keep).trans o.keep).mono (by decide)
    frame := by
      rw [o.mem]
      exact h.frame.trans (D.frame.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., hd⟩)
    c := D.k.one o (by decide)
    rsi := by rw [o.val, D.rsi, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
    rdi := by rw [o.keep.gpr (by decide), D.rdi]; exact ptr_step ..
    fac := fun j' hj' => by
      rw [o.mem]
      exact (h.fac j' hj').frame D.frame fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (I.ds.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd
    wor := fun j' hj' => by
      rw [o.mem]
      exact wor_frame D.frame (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact (I.de.symm.sub_left (Offset.sub_base _ (by omega))).sub_right hd) (h.wor j' hj')
    done := fun i hi => by
      rw [o.mem]
      by_cases e : i = j
      · subst e; exact e12_bytes D.bits
      · rw [bytesAt_frame D.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by omega)]
        exact h.done i (by omega) }

theorem nttP_ok : WP isa (nttP k) s₀ (ND k s₀ k) := by
  have := I.k1
  have := I.k4
  refine WP.seq ((WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .rsi) fun s1 o1 =>
    WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩))
  have o2 : One .r9 (s1.syms zTbl) s1 (s1.setReg .r9 (s1.syms zTbl)) := one_of ..
  generalize s1.setReg .r9 (s1.syms zTbl) = s2 at o2
  refine WP.mono (ztbl_ok (by decide) (by rw [o2.val, o2.syms])) fun s3 u3 => ?_
  have g3 : ∀ r, r ≠ .r9 → r ≠ .r11 → s3.gpr r = s₀.gpr r := fun r h9 h11 => by
    rw [u3.gpr, o2.keep.gpr (by simpa using h9), o1.keep.gpr (by simpa using h11)]
  have m3 : s3.mem = s₀.mem := by rw [u3.mem, o2.mem, o1.mem]
  have h3 : NT k s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * 0)) 0 0 s3 := {
    keep := ⟨fun r hr => g3 r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)), by
      rw [u3.rd, o2.keep.2.1, o1.keep.2.1], by rw [u3.wr, o2.keep.2.2, o1.keep.2.2]⟩
    frame := by rw [m3]; exact Frame.refl _ _
    r9 := by rw [u3.gpr, o2.val, u3.syms, o2.syms]
    q := fun e he => by rw [u3.val e he]; exact (const_rows.1 e he).1
    rsi := g3 _ (by decide) (by decide)
    rdi := g3 _ (by decide) (by decide)
    rcx := by rw [g3 _ (by decide) (by decide)]; exact (add_ofNat_zero _).symm
    r11 := by rw [u3.gpr, o2.keep.gpr (by decide), o1.val]; exact (add_ofNat_zero _).symm
    fac := fun _ h => absurd h (Nat.not_lt_zero _)
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (fun j => NT k s₀ (s₀.gpr .rsi + BitVec.ofNat 64 (1024 * j)) j 0) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => ns_step I hi h) h3) fun s4 h4 => ?_)
  refine WP.seq (WP.mono (mov_ok s4 .r11 .rdx) fun s5 o5 => ?_)
  have h5 : NT k s₀ (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * 0)) k 0 s5 := {
    toBase := h4.toBase.one o5 (by decide) (by decide)
    rsi := by rw [o5.keep.gpr (by decide)]; exact h4.rsi
    rdi := by rw [o5.keep.gpr (by decide)]; exact h4.rdi
    rcx := by rw [o5.keep.gpr (by decide)]; exact h4.rcx
    r11 := by rw [o5.val, h4.keep.gpr (by decide)]; exact (add_ofNat_zero _).symm
    fac := by rw [o5.mem]; exact h4.fac
    wor := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (fun j => NT k s₀ (s₀.gpr .rdx + BitVec.ofNat 64 (1024 * j)) k j) (fun _ _ _ _ o h => h.r10 o)
    (fun i hi s h => ne_step I hi h) h5) fun s6 h6 => ?_)
  refine WP.seq (WP.mono (pRows_ok (by decide) (by decide) z_rows.1 h6.r9 h6.q) fun s7 ⟨c7, k7, m7, y7, _⟩ => ?_)
  exact r10Loop_ok (by omega) (by omega) (ND k s₀) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => nd_step I hi h) {
    keep := (h6.keep.trans k7).mono (by decide)
    frame := by rw [m7]; exact h6.frame.sub fun r hr => ⟨r, List.mem_cons_of_mem _ hr, fun _ h => h⟩
    c := c7
    rsi := by rw [k7.gpr (by decide), h6.rsi, Nat.mul_zero, add_ofNat_zero]
    rdi := by rw [k7.gpr (by decide), h6.rdi, Nat.mul_zero, add_ofNat_zero]
    fac := by rw [m7]; exact h6.fac
    wor := by rw [m7]; exact h6.wor
    done := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-! ## A row of `ek` -/

/-- Registers `put12` and the loads before it change. -/
abbrev v01 : List XReg := [.xmm0, .xmm1]

theorem pk_v01 : ∀ r ∈ [XReg.xmm5, .xmm6, .xmm7, .xmm8, .xmm11, .xmm12, .xmm15], r ∉ v01 := by decide

/-- After `i` groups of the sum `F` of the polynomials at `p` and `q`, to `out`, from `σ`. -/
structure XI (σ : State) (p q out : Addr) (F : Poly) (i : Nat) (s : State) : Prop where
  keep : Keep [.rcx, .rdx, .rdi, .r11] σ s
  syms : s.syms = σ.syms
  vec : ∀ r, r ∉ v01 → ∀ e < 32, s.zword r e = σ.zword r e
  rdi : s.gpr .rdi = p + BitVec.ofNat 64 (64 * i)
  rdx : s.gpr .rdx = q + BitVec.ofNat 64 (64 * i)
  r11 : s.gpr .r11 = out + BitVec.ofNat 64 (48 * i)
  frame : Frame [⟨out, 384⟩] σ.mem s.mem
  bits : ∀ P < 384 * i, (s.mem (out + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8) = (F[P / 12]!).val.testBit (P % 12)

theorem XI.rcx {σ : State} {p q out : Addr} {F : Poly} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .rcx v s s') (h : XI σ p q out F i s) :
    XI σ p q out F i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  syms := o.syms.trans h.syms
  vec := fun r hr e he => by rw [o.zw]; exact h.vec r hr e he
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  bits := by rw [o.mem]; exact h.bits

section
variable {σ : State} {p q out : Addr} {S E : Poly} (hk : PK (κ 128) σ)
  (hS : ∀ e < 256, Rep 1 (wordAt σ.mem p e) S[e]!) (hE : ∀ e < 256, Rep 8 (wordAt σ.mem q e) E[e]!)
  (hp : Covers [pR p] (σ.rd ++ σ.wr)) (hq : Covers [pR q] (σ.rd ++ σ.wr)) (ho : Covers [⟨out, 384⟩] σ.wr)
  (dp : Region.Disjoint (pR p) ⟨out, 384⟩) (dq : Region.Disjoint (pR q) ⟨out, 384⟩)
include hk hS hE hp hq ho dp dq

theorem ek_step {i : Nat} (hi : i < 8) {s : State} (h : XI σ p q out (VG.Spec.MlKem.add S E) i s) :
    WP isa (.block ekStep) s fun s' => XI σ p q out (VG.Spec.MlKem.add S E) (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx := by
  have ea1 : s.ea (at_ .rdi 0) = p + BitVec.ofNat 64 (2 * (32 * i)) := by rw [ea_at, add_ofNat_zero, h.rdi, show 2 * (32 * i) = 64 * i by omega]
  have rr : ∀ {q : Addr}, Covers [pR q] (σ.rd ++ σ.wr) → InRegions (s.rd ++ s.wr) (q + BitVec.ofNat 64 (2 * (32 * i))) 64 := fun cq => by
    rw [h.keep.2.1, h.keep.2.2]
    exact cq _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩
  rw [show ekStep = ([.vmovdqu32Load .xmm0 (at_ .rdi 0)] : List Instr) ++ (([.vmovdqu32Load .xmm1 (at_ .rdx 0)] : List Instr) ++
    (([zb .vpaddw .xmm0 .xmm0 .xmm1] : List Instr) ++ (put12 .r11 ++ ([.alu .add .rdx (.imm 64), .alu .add .rdi (.imm 64)] : List Instr)))) from rfl]
  refine WP.block_append_iff.mpr (WP.mono (zload_ok (by rw [ea1]; exact rr hp)) fun s1 u1 => ?_)
  have ea2 : s1.ea (at_ .rdx 0) = q + BitVec.ofNat 64 (2 * (32 * i)) := by
    rw [ea_at, add_ofNat_zero, u1.gpr, h.rdx, show 2 * (32 * i) = 64 * i by omega]
  refine WP.block_append_iff.mpr (WP.mono (zload_ok (by rw [ea2, u1.rd, u1.wr]; exact rr hq)) fun s2 u2 => ?_)
  refine WP.block_append_iff.mpr (wp_zop (upd_addw s2 .xmm0 .xmm0 .xmm1) fun s3 u3 => WP.block_nil (WP.block_append_iff.mpr ?_))
  have S3 : Same v01 s s3 := ((u1.same.trans u2.same).trans u3.same).mono (by decide)
  have hout : (⟨out, 384⟩ : Region).Contains (out + BitVec.ofNat 64 (48 * i)) 48 := Offset.contains_base _ (by omega) (by omega)
  have V3 : ∀ r, r ∉ v01 → ∀ e < 32, s3.zword r e = σ.zword r e := fun r hr e he => by rw [S3.other r hr e he, h.vec r hr e he]
  refine WP.mono (put12_ok (o := .r11) (z := κ 128) (y := fun e => (VG.Spec.MlKem.add S E)[32 * i + e]!)
    (hk.of (fun r hr => V3 r (pk_v01 r hr)) (by rw [S3.gpr, h.keep.gpr (by decide)])) (fun e he => ?_) ?_) fun s4 P => ?_
  · have wf : ∀ {q : Addr}, Region.Disjoint (pR q) ⟨out, 384⟩ → wordAt s.mem q (32 * i + e) = wordAt σ.mem q (32 * i + e) := fun dq =>
      wordAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dq) (by omega)
    have := rep_add (hS (32 * i + e) (by omega)) (hE (32 * i + e) (by omega)) (by decide)
    rw [u3.val e he, u2.other _ (by decide) e he, u1.val e he, u2.val e he, ea1, ea2, u1.mem, wordAt_off, wordAt_off, wf dp, wf dq,
      VG.Proof.MlKem.add_get _ _ (by rw [VG.Proof.MlKem.n_eq]; omega)]
    exact this.2.2
  · rw [S3.gpr, S3.wr, h.r11, h.keep.2.2]
    exact (Covers.one ⟨_, List.mem_singleton_self _, hout⟩).trans ho
  have hr : s3.gpr .r11 = out + BitVec.ofNat 64 (48 * i) := by rw [S3.gpr, h.r11]
  have fP := P.frame
  have bP := P.bits
  rw [hr, S3.mem] at fP
  rw [hr] at bP
  refine WP.mono (add2_ok s4 .rdx .rdi (c := 64) (c' := 64) (by decide) (by decide)) fun s6 ⟨s5, o5, o6⟩ => ⟨?_, by
    rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), P.keep.gpr (by decide), S3.gpr]⟩
  exact {
    keep := ((((h.keep.trans (show Keep [] s s3 from ⟨fun r _ => by rw [S3.gpr], S3.rd, S3.wr⟩)).trans P.keep).trans o5.keep).trans o6.keep).mono (by decide)
    syms := by rw [o6.syms, o5.syms, P.syms, S3.syms]; exact h.syms
    vec := fun r hr e he => by rw [o6.zw, o5.zw, P.vec r hr e he, V3 r hr e he]
    rdi := by rw [o6.val, o5.keep.gpr (by decide), P.keep.gpr (by decide), S3.gpr, h.rdi]; exact ptr_step ..
    rdx := by rw [o6.keep.gpr (by decide), o5.val, P.keep.gpr (by decide), S3.gpr, h.rdx]; exact ptr_step ..
    r11 := by rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), P.ptr, hr]; exact ptr_step ..
    frame := by
      rw [o6.mem, o5.mem]
      exact h.frame.trans (fP.sub fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩)
    bits := by rw [o6.mem, o5.mem]; exact bits_next hi fP h.bits bP fun e he => zq_one_mul _ }

theorem ekLoop_ok (h1 : σ.gpr .rdi = p) (h2 : σ.gpr .rdx = q) (h3 : σ.gpr .r11 = out) :
    WP isa (rcxLoop 8 ekStep) σ (XI σ p q out (VG.Spec.MlKem.add S E) 8) :=
  rcxLoop_ok (by decide) (by decide) (XI σ p q out _) (fun _ _ _ _ o h => h.rcx o) (fun i hi s h => ek_step hk hS hE hp hq ho dp dq hi h) {
    keep := Keep.refl _ _
    syms := rfl
    vec := fun _ _ _ _ => rfl
    rdi := by rw [h1, Nat.mul_zero, add_ofNat_zero]
    rdx := by rw [h2, Nat.mul_zero, add_ofNat_zero]
    r11 := by rw [h3, Nat.mul_zero, add_ofNat_zero]
    frame := Frame.refl _ _
    bits := fun _ h => absurd h (Nat.not_lt_zero _) }

end

/-- The constants of `rowP`. -/
structure XC (s : State) : Prop where
  k : PK (κ 128) s
  sc : SumC s

/-- What `rowP` needs of memory: a row `a` at `A`, `ŝ` at `f`, `ê`'s polynomial `E` at `q`, the sum's place `p` and the output `o`. -/
structure XM (k : Nat) (A f q p o : Addr) (a ŝ : List Poly) (E : Poly) (s : State) : Prop where
  k1 : 1 ≤ k
  k4 : k ≤ 4
  la : a.length = k
  ls : ŝ.length = k
  aw : ∀ j < k, ∀ e < 256, (wordAt s.mem (A + BitVec.ofNat 64 (512 * j)) e).toNat = ((a[j]!)[e]!).val
  fw : ∀ j < k, Fac s.mem (f + BitVec.ofNat 64 (1024 * j)) ŝ[j]!
  ew : ∀ e < 256, Rep 8 (wordAt s.mem q e) E[e]!
  ca : Covers [⟨A, 512 * k⟩] (s.rd ++ s.wr)
  cf : Covers [⟨f, 1024 * k⟩] (s.rd ++ s.wr)
  cq : Covers [pR q] (s.rd ++ s.wr)
  cp : Covers [pR p] s.wr
  co : Covers [⟨o, 384⟩] s.wr
  ap : Region.Disjoint ⟨A, 512 * k⟩ (pR p)
  fp : Region.Disjoint ⟨f, 1024 * k⟩ (pR p)
  qp : Region.Disjoint (pR q) (pR p)
  po : Region.Disjoint (pR p) ⟨o, 384⟩
  qo : Region.Disjoint (pR q) ⟨o, 384⟩

/-- After a row. -/
structure XR (p o : Addr) (R : Poly) (s s' : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .rdi, .r11] s s'
  c : XC s'
  rdx : s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 512
  rdi : s'.gpr .rdi = p + BitVec.ofNat 64 512
  r11 : s'.gpr .r11 = o + BitVec.ofNat 64 384
  frame : Frame [pR p, ⟨o, 384⟩] s.mem s'.mem
  out : bytesAt s'.mem o 384 = Spec.MlKem.encode12 R

theorem rowP_ok {k : Nat} {A f q p o : Addr} {a ŝ : List Poly} {E : Poly} {s : State} (M : XM k A f q p o a ŝ E s) (c : XC s)
    (h1 : s.gpr .rsi = A) (h2 : s.gpr .r8 = f) (h3 : s.gpr .rdx = q) (h4 : s.gpr .rdi = p) (h5 : s.gpr .r11 = o) :
    WP isa (rowP k) s (XR p o (VG.Spec.MlKem.add (VG.Spec.MlKem.dot a ŝ) E) s) := by
  have := M.k1
  have := M.k4
  refine WP.seq ?_
  rw [row, ← List.append_nil (_ ++ sumOut .rdi)]
  refine WP.mono (rowLoop_ok (ld := fun j => [.vmovdqu32Load .xmm0 (ax .rsi (512 * j))]) (ex := []) (D := fun _ => q) (by omega) (by omega)
    (f := fun j => a[j]!) (g := fun j => ŝ[j]!) (acc := VG.Proof.MlKem.X86_64.dotP a ŝ)
    ⟨VG.Proof.MlKem.X86_64.dotP_zero _ _, fun j hj => VG.Proof.MlKem.X86_64.dotP_succ (by rw [M.la]; exact hj) (by rw [M.ls]; exact hj)⟩ h3 c.sc
    (by rw [h2]; exact M.fw) (fun j hj => by rw [h2, h4]; exact M.fp.sub_left (Offset.sub_base _ (by omega))) (by rw [h2]; exact M.cf) (by rw [h4]; exact M.cp)
    (fun b hb u r j hj => ?_) (fun _ _ u hu => WP.block_nil ⟨hu, Keep.refl _ _, rfl, fun _ _ => rfl, rfl⟩)) fun s1 r => ?_
  · have hf := r.frame
    rw [h4] at hf
    have hs : Region.Sub ⟨A + BitVec.ofNat 64 (512 * j), 512⟩ ⟨A, 512 * k⟩ := Offset.sub_base _ (by omega)
    refine ld16_ok hb r.rax (by rw [r.keep.gpr (by decide), h1]) ?_ fun e he => ?_
    · rw [r.keep.2.1, r.keep.2.2]
      exact (Covers.one ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega) (by omega)⟩).trans M.ca
    · rw [word_keep hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact M.ap.sub_left hs) he]
      exact M.aw j hj e he
  have hf := r.frame
  have hd := r.done
  rw [h4] at hf hd
  rw [VG.Proof.MlKem.X86_64.dotP_full M.la M.ls] at hd
  have z1 : ∀ r, r ∉ tmps → ∀ e < 32, s1.zword r e = s.zword r e := r.vec
  refine WP.mono (ekLoop_ok (S := VG.Spec.MlKem.dot a ŝ) (E := E) (c.k.of (fun r hr => z1 r ?_) (r.keep.gpr (by decide))) hd
    (wor_frame hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact M.qp) M.ew) ?_ ?_ ?_ M.po M.qo ((r.keep.gpr (by decide)).trans h4) r.rdx
    ((r.keep.gpr (by decide)).trans h5)) fun s2 X => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [r.keep.2.1, r.keep.2.2]; exact Covers.right M.cp
  · rw [r.keep.2.1, r.keep.2.2]; exact M.cq
  · rw [r.keep.2.2]; exact M.co
  have z2 : ∀ r, r ∉ tmps → ∀ e < 32, s2.zword r e = s.zword r e := fun r hr e he => by
    rw [X.vec r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)) e he, z1 r hr e he]
  exact {
    keep := (r.keep.trans X.keep).mono (by decide)
    c := ⟨c.k.of (fun r hr => z2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (by rw [X.keep.gpr (by decide), r.keep.gpr (by decide)]),
      ⟨fun e he => by rw [z2 _ (by decide) e he]; exact c.sc.c13 e he, fun d hd => by
        rw [z2 _ (by decide) _ (by omega), z2 _ (by decide) _ (by omega)]; exact c.sc.c14 d hd⟩⟩
    rdx := by rw [X.rdx, h3]
    rdi := X.rdi
    r11 := X.r11
    frame := (hf.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self .., fun _ h => h⟩).trans
      (X.frame.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ h => h⟩)
    out := e12_bytes X.bits }

theorem eRows_ok {s : State} : WP isa (.block eRows) s fun s' => XC s' ∧ Keep [.r9] s s' ∧ s'.mem = s.mem := by
  rw [show eRows = ([.leaSym .r9 zTbl] : List Instr) ++ ((([(.xmm15, 0), (.xmm13, 83), (.xmm14, 84)] : List (XReg × Nat)).map fun p => zrow p.1 p.2) ++
    pRows 9 10) from rfl]
  refine WP.block_append_iff.mpr (WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩)
  have o1 : One .r9 (s.syms zTbl) s (s.setReg .r9 (s.syms zTbl)) := one_of ..
  generalize s.setReg .r9 (s.syms zTbl) = s1 at o1
  have h9 : s1.gpr .r9 = s1.syms zTbl := by rw [o1.val, o1.syms]
  refine WP.block_append_iff.mpr (WP.mono (zrows_ok _ (by simp only [List.map_cons, List.map_nil]; decide) (fun p hp => ?_) h9) fun s2 ⟨u2, v2⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals
      dsimp only
      omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil] at v2 u2
  obtain ⟨v15, v13, v14⟩ := v2
  refine WP.mono (pRows_ok (by decide) (by decide) z_rows.2 (by rw [u2.gpr, u2.syms]; exact h9)
    fun e he => by rw [v15 e he]; exact (const_rows.1 e he).1) fun s3 ⟨c3, k3, m3, _, z3⟩ => ⟨⟨c3, fun e he => ?_, fun d hd => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [z3 _ (by decide) e he, v13 e he]; exact (const_rows.1 e he).2
  · rw [z3 _ (by decide) _ (by omega), v14 _ (by omega)]; exact (const_rows.2 d hd).1
  · rw [z3 _ (by decide) _ (by omega), v14 _ (by omega)]; exact (const_rows.2 d hd).2
  · exact ((o1.keep.trans (show Keep [] s1 s2 from ⟨fun r _ => by rw [u2.gpr], u2.rd, u2.wr⟩)).trans k3).mono (by decide)
  · rw [m3, u2.mem, o1.mem]

/-! ## Key generation -/

/-- `encodeVec` of `k` polynomials, from the encodings of each. -/
theorem encV_eq {k : Nat} {m : Mem} {p : Addr} {v : List Poly} (hv : v.length = k)
    (h : ∀ i < k, bytesAt m (p + BitVec.ofNat 64 (384 * i)) 384 = Spec.MlKem.encode12 v[i]!) :
    bytesAt m p (384 * k) = Spec.MlKem.encodeVec v := by
  rw [KpkeEnc.bytesAt_cat m p 384 _ k h, Spec.MlKem.encodeVec]
  have e : v = (List.range k).map fun i => v[i]! := by
    subst hv
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, getElem!_pos v n h1]
  calc _ = ((List.range k).map fun i => v[i]!).flatMap Spec.MlKem.encode12 := by rw [List.flatMap_map]
    _ = v.flatMap Spec.MlKem.encode12 := by rw [← e]

section
open KpkeKg (EP)
open VG.Spec.MlKem (ntt)
open VG.Proof.MlKem (vecAtW matAtW polyAtW vecAtW16_get vecAtW_length)

/-- `ŝ` and `ê`. -/
abbrev sH (L : Kem) (s : State) : List Poly := (vecAtW 16 s.mem (s.gpr .rcx) L.k).map ntt
abbrev eH (L : Kem) (s : State) : List Poly := (vecAtW 16 s.mem (s.gpr .rcx + BitVec.ofNat 64 (512 * L.k)) L.k).map ntt

theorem sH_get {L : Kem} {s : State} {j : Nat} (hj : j < L.k) : (sH L s)[j]! = ntt (rP s j) := EncMulY.vecAtW16_map_get _ _ hj

theorem eH_get {L : Kem} {s : State} {j : Nat} (hj : j < L.k) : (eH L s)[j]! = ntt (rP s (L.k + j)) := by
  rw [eH, EncMulY.vecAtW16_map_get _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem contains_pre (p : Addr) {n k : Nat} (h : n ≤ k) : (⟨p, k⟩ : Region).Contains p n := by
  have := Offset.contains_base p (d := 0) (n := n) (k := k) (by omega) (by decide)
  rwa [add_ofNat_zero] at this

/-- The scratch space's parts. -/
abbrev xF (s : State) : Addr := s.gpr .r8
abbrev xE (L : Kem) (s : State) (i : Nat) : Addr := s.gpr .r8 + BitVec.ofNat 64 (1024 * (L.k + i))

abbrev kgRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- Before the rows, in `σ`. -/
structure GS (L : Kem) (s₀ σ : State) : Prop where
  keep : Keep kgRegs s₀ σ
  frame : Frame [⟨s₀.gpr .rsi, 384 * L.k⟩, ⟨s₀.gpr .r8, kScrE⟩] s₀.mem σ.mem
  fac : ∀ j < L.k, Fac σ.mem (xF s₀ + BitVec.ofNat 64 (1024 * j)) (sH L s₀)[j]!
  wor : ∀ j < L.k, ∀ i < 256, Rep 8 (wordAt σ.mem (xE L s₀ j) i) ((eH L s₀)[j]!)[i]!
  dk : bytesAt σ.mem (s₀.gpr .rsi) (384 * L.k) = Spec.MlKem.encodeVec (sH L s₀)

/-- Row `i` of `t̂`. -/
abbrev tH (L : Kem) (s : State) (i : Nat) : Poly :=
  VG.Spec.MlKem.add (VG.Spec.MlKem.dot (vecAtW 16 s.mem (s.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))) L.k) (sH L s)) (eH L s)[i]!

/-- After `i` rows. -/
structure GR (L : Kem) (s₀ σ : State) (i : Nat) (s : State) : Prop where
  keep : Keep kgRegs s₀ s
  c : XC s
  rsi : s.gpr .rsi = s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))
  r8 : s.gpr .r8 = s₀.gpr .r8
  rdx : s.gpr .rdx = xE L s₀ i
  rdi : s.gpr .rdi = xE L s₀ L.k
  r11 : s.gpr .r11 = s₀.gpr .rdi + BitVec.ofNat 64 (384 * i)
  frame : Frame [pR (xE L s₀ L.k), ⟨s₀.gpr .rdi, 384 * L.k⟩] σ.mem s.mem
  done : ∀ i' < i, bytesAt s.mem (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i')) 384 = Spec.MlKem.encode12 (tH L s₀ i')

theorem GR.r10 {L : Kem} {s₀ σ : State} {i : Nat} {v : BitVec 64} {s s' : State} (o : One .r10 v s s') (h : GR L s₀ σ i s) : GR L s₀ σ i s' where
  keep := (h.keep.trans o.keep).mono (by decide)
  c := ⟨h.c.k.one o (by decide), h.c.sc.one o⟩
  rsi := by rw [o.keep.gpr (by decide)]; exact h.rsi
  r8 := by rw [o.keep.gpr (by decide)]; exact h.r8
  rdx := by rw [o.keep.gpr (by decide)]; exact h.rdx
  rdi := by rw [o.keep.gpr (by decide)]; exact h.rdi
  r11 := by rw [o.keep.gpr (by decide)]; exact h.r11
  frame := by rw [o.mem]; exact h.frame
  done := by rw [o.mem]; exact h.done

variable {L : Kem} {s₀ : State} (E : EP L s₀) (k1 : 1 ≤ L.k) (k4 : L.k ≤ 4)
include E k1 k4

theorem gp_start {s : State} (hc : s.gpr .rcx = s₀.gpr .rcx) (hd : s.gpr .rdi = s₀.gpr .rsi) (hs : s.gpr .rsi = s₀.gpr .r8)
    (hx : s.gpr .rdx = xE L s₀ 0) (hm : s.mem = s₀.mem) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) : NIn L.k s := by
  have ss : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, kScrE⟩ := Region.sub_prefix (by simp only [kScrE]; omega)
  have se : Region.Sub ⟨xE L s₀ 0, 1024 * L.k⟩ ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  have cs : Covers [⟨s₀.gpr .rcx, 1024 * L.k⟩] (s₀.rd ++ s₀.wr) := Covers.of_mem (by rw [E.rd, E.wr]; simp)
  exact {
    k1 := k1
    k4 := k4
    cr := by rw [hc, hrd, hwr]; exact cs
    cs := by
      rw [hs, hwr, E.wr]; exact cov_one (R := ⟨s₀.gpr .r8, kScrE⟩) (by simp) (contains_pre _ (by simp only [kScrE]; omega))
    ce := by
      rw [hx, hwr, E.wr]; exact cov_one (R := ⟨s₀.gpr .r8, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
    cd := by rw [hd, hwr, E.wr]; exact Covers.of_mem (by simp)
    rs := by rw [hc, hs]; exact E.sX.sub_right ss
    re := by rw [hc, hx]; exact E.sX.sub_right se
    se := by rw [hs, hx]; exact Offset.base_disjoint _ (by omega) (by omega)
    ds := by rw [hd, hs]; exact E.dX.sub_right ss
    de := by rw [hd, hx]; exact E.dX.sub_right se
    red := by rw [hc, hm]; exact E.redS }

omit E in
theorem gs_of {s σ : State} (K : Keep kgRegs s₀ s) (hc : s.gpr .rcx = s₀.gpr .rcx) (hd : s.gpr .rdi = s₀.gpr .rsi) (hs : s.gpr .rsi = s₀.gpr .r8)
    (hx : s.gpr .rdx = xE L s₀ 0) (hm : s.mem = s₀.mem) (D : ND L.k s L.k σ) : GS L s₀ σ := by
  have rp : ∀ N, rP s N = rP s₀ N := fun N => by rw [rP, rP, hc, hm]
  have ss : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, kScrE⟩ := Region.sub_prefix (by simp only [kScrE]; omega)
  have se : Region.Sub ⟨xE L s₀ 0, 1024 * L.k⟩ ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  have f := D.frame
  rw [hm, nW, hd, hs, hx] at f
  exact {
    keep := (K.trans D.keep).mono (by decide)
    frame := f.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ss⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), se⟩
    fac := fun j hj => by
      have := D.fac j hj
      rw [hs, rp] at this
      rw [sH_get hj]; exact this
    wor := fun j hj => by
      have := D.wor j hj
      rw [hx, rp, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at this
      rw [eH_get hj]; exact this
    dk := encV_eq (by rw [sH, List.length_map, vecAtW_length]) fun i hi => by
      have := D.done i hi
      rw [hd, rp] at this
      rw [sH_get hi]; exact this }

theorem gr_mem {σ s : State} {i : Nat} (hi : i < L.k) (G : GS L s₀ σ) (h : GR L s₀ σ i s) :
    XM L.k (s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))) (s₀.gpr .r8) (xE L s₀ i) (xE L s₀ L.k) (s₀.gpr .rdi + BitVec.ofNat 64 (384 * i))
      (vecAtW 16 s₀.mem (s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i))) L.k) (sH L s₀) (eH L s₀)[i]! s := by
  have hkk : L.k * i + L.k ≤ L.k * L.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have h16 : L.k * L.k ≤ 16 := Nat.mul_le_mul k4 k4
  have sA : Region.Sub ⟨s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i)), 512 * L.k⟩ ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩ := Offset.sub_base _ (by omega)
  have sP : Region.Sub (pR (xE L s₀ L.k)) ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  have sQ : Region.Sub (pR (xE L s₀ i)) ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  have sO : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * i), 384⟩ ⟨s₀.gpr .rdi, 384 * L.k⟩ := Offset.sub_base _ (by omega)
  have sF : Region.Sub ⟨s₀.gpr .r8, 1024 * L.k⟩ ⟨s₀.gpr .r8, kScrE⟩ := Region.sub_prefix (by simp only [kScrE]; omega)
  have fp : Region.Disjoint ⟨s₀.gpr .r8, 1024 * L.k⟩ (pR (xE L s₀ L.k)) := Offset.base_disjoint _ (by omega) (by omega)
  have qp : Region.Disjoint (pR (xE L s₀ i)) (pR (xE L s₀ L.k)) := Offset.disjoint _ (by omega) (by omega) (by omega)
  exact {
    k1 := k1
    k4 := k4
    la := vecAtW_length ..
    ls := by rw [sH, List.length_map, vecAtW_length]
    aw := fun j hj e he => by
      have sj : Region.Sub ⟨s₀.gpr .rdx + BitVec.ofNat 64 (512 * (L.k * i + j)), 512⟩ ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩ := Offset.sub_base _ (by omega)
      rw [vecAtW16_get _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, word_keep h.frame (fun r hr => ?_) he, word_keep G.frame (fun r hr => ?_) he]
      · exact VG.Proof.MlKem.polyIsW_toNat ⟨E.redA (L.k * i + j) (by omega), rfl⟩ he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact E.dA.symm.sub_left sj
        · exact E.aX.sub_left sj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (E.aX.sub_left sj).sub_right sP
        · exact E.cA.symm.sub_left sj
    fw := fun j hj => (G.fac j hj).frame h.frame fun r hr => by
      have sj : Region.Sub (pR (s₀.gpr .r8 + BitVec.ofNat 64 (1024 * j))) ⟨s₀.gpr .r8, 1024 * L.k⟩ := Offset.sub_base _ (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact fp.sub_left sj
      · exact E.cX.symm.sub_left fun x hx => sF x (sj x hx)
    ew := wor_frame h.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact qp
      · exact E.cX.symm.sub_left sQ) (G.wor i hi)
    ca := by
      rw [h.keep.2.1, E.rd]
      exact cov_one (R := ⟨s₀.gpr .rdx, 512 * (L.k * L.k)⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    cf := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .r8, kScrE⟩) (by simp) (contains_pre _ (by simp only [kScrE]; omega))
    cq := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .r8, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
    cp := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .r8, kScrE⟩) (by simp) (Offset.contains_base _ (by simp only [kScrE]; omega) (by omega))
    co := by
      rw [h.keep.2.2, E.wr]
      exact cov_one (R := ⟨s₀.gpr .rdi, 384 * L.k⟩) (by simp) (Offset.contains_base _ (by omega) (by omega))
    ap := (E.aX.sub_left sA).sub_right sP
    fp := fp
    qp := qp
    po := (E.cX.symm.sub_left sP).sub_right sO
    qo := (E.cX.symm.sub_left sQ).sub_right sO }

theorem gr_step {σ : State} {i : Nat} (hi : i < L.k) (G : GS L s₀ σ) {s : State} (h : GR L s₀ σ i s) :
    WP isa (.seq (rowP L.k) (.block [.alu .add .rdx (.imm 512), .alu .sub .rdi (.imm 512), .alu .add .rsi (.imm (BitVec.ofNat 32 (512 * L.k)))])) s fun s' =>
      GR L s₀ σ (i + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have sO : Region.Sub ⟨s₀.gpr .rdi + BitVec.ofNat 64 (384 * i), 384⟩ ⟨s₀.gpr .rdi, 384 * L.k⟩ := Offset.sub_base _ (by omega)
  have sP : Region.Sub (pR (xE L s₀ L.k)) ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  refine WP.seq (WP.mono (rowP_ok (gr_mem E k1 k4 hi G h) h.c h.rsi h.r8 h.rdx h.rdi h.r11) fun s1 R => ?_)
  refine (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdx (.imm 512)] : List Instr))).mpr (WP.mono (add_ok s1 .rdx (c := 512) (by decide)) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rdi (.imm 512)] : List Instr))).mpr (WP.mono (sub_ok s2 .rdi (c := 512) (by decide)) fun s3 o3 =>
    WP.mono (add_ok s3 .rsi (c := 512 * L.k) (by omega)) fun s4 o4 => ⟨?_, by
      rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), R.keep.gpr (by decide)]⟩))
  have m4 : s4.mem = s1.mem := by rw [o4.mem, o3.mem, o2.mem]
  exact {
    keep := ((((h.keep.trans R.keep).trans o2.keep).trans o3.keep).trans o4.keep).mono (by decide)
    c := ⟨((R.c.k.one o2 (by decide)).one o3 (by decide)).one o4 (by decide), ((R.c.sc.one o2).one o3).one o4⟩
    rsi := by rw [o4.val, o3.keep.gpr (by decide), o2.keep.gpr (by decide), R.keep.gpr (by decide), h.rsi, Nat.mul_succ L.k i, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    r8 := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), R.keep.gpr (by decide)]; exact h.r8
    rdx := by
      rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.val, R.rdx, h.rdx, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg (fun n => s₀.gpr .r8 + BitVec.ofNat 64 n) (by omega)
    rdi := by rw [o4.keep.gpr (by decide), o3.val, o2.keep.gpr (by decide), R.rdi, BitVec.add_sub_cancel]
    r11 := by rw [o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), R.r11]; exact ptr_step ..
    frame := by
      rw [m4]
      exact h.frame.trans (R.frame.sub fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), sO⟩)
    done := fun i' hi' => by
      rw [m4]
      by_cases e : i' = i
      · subst e; exact R.out
      · rw [bytesAt_frame R.frame (fun r hr => ?_) (by omega)]
        · exact h.done i' (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact (E.cX.sub_left (Offset.sub_base _ (by omega))).sub_right sP
          · exact Offset.disjoint _ (by omega) (by omega) (by omega) }

omit E k1 k4 in
theorem tH_get {i : Nat} (hi : i < L.k) :
    (VG.Spec.MlKem.addVec (VG.Spec.MlKem.mulMatVec (matAtW 16 s₀.mem (s₀.gpr .rdx) L.k) (sH L s₀)) (eH L s₀))[i]! = tH L s₀ i := by
  have hl : (VG.Spec.MlKem.addVec (VG.Spec.MlKem.mulMatVec (matAtW 16 s₀.mem (s₀.gpr .rdx) L.k) (sH L s₀)) (eH L s₀)).length = L.k := by
    simp [VG.Spec.MlKem.addVec, VG.Spec.MlKem.mulMatVec, matAtW, vecAtW]
  have he : (eH L s₀).length = L.k := by rw [eH, List.length_map, vecAtW_length]
  rw [getElem!_pos _ i (by omega)]
  simp only [VG.Spec.MlKem.addVec, VG.Spec.MlKem.mulMatVec, matAtW, List.getElem_zipWith, List.getElem_map, List.getElem_range, tH]
  rw [getElem!_pos _ i (by omega), show 32 * 16 * (L.k * i) = 512 * (L.k * i) by omega, List.getElem_map]

theorem wp_keygen : WP isa (keygen L.k) s₀ fun s' => gprPreserved s₀ s' ∧ (kpkeKgK L).post s₀ s' := by
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .rax .rdi) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s1 .rdi .rsi) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rsi (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s2 .rsi .r8) fun s3 o3 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s3 .r8 .rdx) fun s4 o4 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdx (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s4 .rdx .rsi) fun s5 o5 =>
    WP.mono (add_ok s5 .rdx (c := 1024 * L.k) (by omega)) fun s6 o6 => ?_)))))
  have K6 : Keep kgRegs s₀ s6 := (((((o1.keep.trans o2.keep).trans o3.keep).trans o4.keep).trans o5.keep).trans o6.keep).mono (by decide)
  have m6 : s6.mem = s₀.mem := by rw [o6.mem, o5.mem, o4.mem, o3.mem, o2.mem, o1.mem]
  have ax : s6.gpr .rax = s₀.gpr .rdi := by
    rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.val]
  have hd : s6.gpr .rdi = s₀.gpr .rsi := by
    rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.val, o1.keep.gpr (by decide)]
  have hs5 : s5.gpr .rsi = s₀.gpr .r8 := by
    rw [o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.val, o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  have hs : s6.gpr .rsi = s₀.gpr .r8 := by rw [o6.keep.gpr (by decide), hs5]
  have h8 : s6.gpr .r8 = s₀.gpr .rdx := by
    rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.val, o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  have hx : s6.gpr .rdx = xE L s₀ 0 := by rw [o6.val, o5.val, ← o5.keep.gpr (r := .rsi) (by decide), hs5, xE, Nat.add_zero]
  have hc : s6.gpr .rcx = s₀.gpr .rcx := by
    rw [o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  refine WP.seq (WP.mono (nttP_ok (gp_start E k1 k4 hc hd hs hx m6 K6.2.1 K6.2.2)) fun σ D => ?_)
  have G := gs_of k1 k4 K6 hc hd hs hx m6 D
  have dr : ∀ r, r ∉ nRegs → σ.gpr r = s6.gpr r := fun r hr => D.keep.gpr hr
  clear o1 o2 o3 o4 o5 o6 hs5
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rax)] : List Instr))).mpr (WP.mono (mov_ok σ .r11 .rax) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s1 .rdi .rsi) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.alu .add .rdi (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))).mpr
      (WP.mono (add_ok s2 .rdi (c := 1024 * L.k) (by omega)) fun s3 o3 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rax (.reg .rsi)] : List Instr))).mpr (WP.mono (mov_ok s3 .rax .rsi) fun s4 o4 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.alu .sub .rax (.imm (BitVec.ofNat 32 (1024 * L.k)))] : List Instr))).mpr
      (WP.mono (sub_ok s4 .rax (c := 1024 * L.k) (by omega)) fun s5 o5 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rsi (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s5 .rsi .r8) fun s6' o6 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rax)] : List Instr))).mpr (WP.mono (mov_ok s6' .r8 .rax) fun s7 o7 =>
    WP.mono eRows_ok fun s8 ⟨c8, k8, m8⟩ => ?_)))))))
  have si : σ.gpr .rsi = s₀.gpr .r8 + BitVec.ofNat 64 (1024 * L.k) := by rw [D.rsi, hs]
  have m8' : s8.mem = σ.mem := by rw [m8, o7.mem, o6.mem, o5.mem, o4.mem, o3.mem, o2.mem, o1.mem]
  have h0 : GR L s₀ σ 0 s8 := {
    keep := ((((((((G.keep.trans o1.keep).trans o2.keep).trans o3.keep).trans o4.keep).trans o5.keep).trans o6.keep).trans o7.keep).trans k8).mono (by decide)
    c := c8
    rsi := by
      rw [k8.gpr (by decide), o7.keep.gpr (by decide), o6.val, o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide),
        o1.keep.gpr (by decide), dr _ (by decide), h8, Nat.mul_zero, Nat.mul_zero, add_ofNat_zero]
    r8 := by
      rw [k8.gpr (by decide), o7.val, o6.keep.gpr (by decide), o5.val, o4.val, o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide), si,
        BitVec.add_sub_cancel]
    rdx := by
      rw [k8.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide),
        o2.keep.gpr (by decide), o1.keep.gpr (by decide), dr _ (by decide), hx]
    rdi := by
      rw [k8.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.val, o2.val,
        o1.keep.gpr (by decide), si, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    r11 := by
      rw [k8.gpr (by decide), o7.keep.gpr (by decide), o6.keep.gpr (by decide), o5.keep.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide),
        o2.keep.gpr (by decide), o1.val, dr _ (by decide), ax, Nat.mul_zero, add_ofNat_zero]
    frame := by rw [m8']; exact Frame.refl _ _
    done := fun _ h => absurd h (Nat.not_lt_zero _) }
  refine WP.seq (WP.mono (r10Loop_ok (by omega) (by omega) (GR L s₀ σ) (fun _ _ _ _ o h => h.r10 o) (fun i hi s h => gr_step E k1 k4 hi G h) h0) fun s9 h9 => ?_)
  have sP : Region.Sub (pR (xE L s₀ L.k)) ⟨s₀.gpr .r8, kScrE⟩ := Offset.sub_base _ (by simp only [kScrE]; omega)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => h9.keep.gpr ?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (h9.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
      (G.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.xX.sub_right sP
      · exact E.xC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.xD
      · exact E.xX
  · change bytesAt s9.mem _ _ = _
    exact encV_eq (by simp [VG.Spec.MlKem.addVec, VG.Spec.MlKem.mulMatVec, matAtW, vecAtW]) fun i hi => by
      rw [h9.done i hi]; exact congrArg _ (tH_get hi).symm
  · change bytesAt s9.mem _ _ = _
    rw [bytesAt_frame h9.frame (fun r hr => ?_) (by omega)]
    · exact G.dk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.dX.sub_right sP
      · exact E.cD.symm

end

/-! ## Key generation a row at a time -/

theorem rep_inj {b : Nat} {w : BitVec 16} {x y : Zq} (h : Rep b w x) (h' : Rep b w y) : x = y := by
  have hx : x.val < 3329 := VG.Proof.MlKem.val_lt _
  have hy : y.val < 3329 := VG.Proof.MlKem.val_lt _
  have h1 := h.2.2
  have h2 := h'.2.2
  exact Fin.ext (by omega)

theorem fac_inj {m : Mem} {p : Addr} {F G : Poly} (h : Fac m p F) (h' : Fac m p G) : F = G := by
  refine VG.Proof.MlKem.ext_getElem! fun i (hi : i < 256) => ?_
  have e : ∀ {H : Poly}, Fac m p H → Rep 1 (wordAt m p (256 + (i + 1 - 2 * (i % 2)))) (κ 131 * H[i]!) := fun h => by
    have := (h (i + 1 - 2 * (i % 2)) (by omega)).2
    rwa [show i + 1 - 2 * (i % 2) + 1 - 2 * ((i + 1 - 2 * (i % 2)) % 2) = i by omega] at this
  rw [← rI_mul F[i]!, ← rI_mul G[i]!, rep_inj (e h) (e h')]

theorem word_cong {m m' : Mem} {p : Addr} (h : ∀ i < 1024, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) {n : Nat} (hn : n < 512) :
    wordAt m' p n = wordAt m p n :=
  Mem.readW_congr fun i hi => by
    rw [wAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

/-- `ŝ` with its factor, and `ê` as words. -/
def kgRep : KgRep where
  S := Fac
  E m p f := ∀ e < 256, Rep 8 (wordAt m p e) f[e]!
  congS h hS i hi := by rw [word_cong h (by omega), word_cong h (by omega)]; exact hS i hi
  congE h hE e he := by rw [word_cong h (by omega)]; exact hE e he

theorem wp_kgNtt {k : Nat} {s₀ : State} (k1 : 1 ≤ k) (k4 : k ≤ 4) (hp : (kgNttK kgRep k).pre s₀) :
    WP isa (kgNtt k) s₀ fun s' => gprPreserved s₀ s' ∧ (kgNttK kgRep k).post s₀ s' := by
  have E := KgNtt.ep hp
  refine WP.seq (WP.mono (nttP_ok {
    k1 := k1
    k4 := k4
    cr := by rw [E.rd]; exact cov_one (R := ⟨s₀.gpr .rcx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cs := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rsi, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    ce := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rdx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cd := by rw [E.wr]; exact cov_one (R := ⟨s₀.gpr .rdi, 384 * k⟩) (by simp) (Region.contains_self _ _)
    rs := E.sR.symm
    re := E.eR.symm
    se := E.sE
    ds := E.dS
    de := E.dE
    red := E.red }) fun s D => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => D.keep.gpr ?_, ?_⟩, D.fac, D.wor, ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine D.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [E.xD, E.xS, E.xE]
  · exact encV_eq (by rw [List.length_map, vecAtW_length]) fun i hi => by
      rw [EncMulY.vecAtW16_map_get _ _ hi]; exact D.done i hi

theorem wp_kgRow {k : Nat} {s₀ : State} (k1 : 1 ≤ k) (k4 : k ≤ 4) (hp : (kgRowK kgRep k).pre s₀) :
    WP isa (kgRow k) s₀ fun s' => gprPreserved s₀ s' ∧ (kgRowK kgRep k).post s₀ s' := by
  obtain ⟨rd, wr, ka, ks, ke, kz, ae, az, se, sz, ez, xk, xa, xs, xe, xz, nk, na, ns, ne, nz, red, ⟨f, hf⟩, g, hg⟩ := hp
  have sP : Region.Sub (pR (s₀.gpr .r8)) ⟨s₀.gpr .r8, 4096⟩ := Region.sub_prefix (by decide)
  refine WP.seq ?_
  refine (WP.block_append_iff (M := isa) (l₁ := ([.mov .r11 (.reg .rdi)] : List Instr))).mpr (WP.mono (mov_ok s₀ .r11 .rdi) fun s1 o1 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdi (.reg .r8)] : List Instr))).mpr (WP.mono (mov_ok s1 .rdi .r8) fun s2 o2 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .r8 (.reg .rdx)] : List Instr))).mpr (WP.mono (mov_ok s2 .r8 .rdx) fun s3 o3 =>
    (WP.block_append_iff (M := isa) (l₁ := ([.mov .rdx (.reg .rcx)] : List Instr))).mpr (WP.mono (mov_ok s3 .rdx .rcx) fun s4 o4 =>
    WP.mono eRows_ok fun s ⟨c, k5, m5⟩ => ?_))))
  have K : Keep [.rdi, .rdx, .r8, .r9, .r11] s₀ s := ((((o1.keep.trans o2.keep).trans o3.keep).trans o4.keep).trans k5).mono (by decide)
  have hm : s.mem = s₀.mem := by rw [m5, o4.mem, o3.mem, o2.mem, o1.mem]
  have h11 : s.gpr .r11 = s₀.gpr .rdi := by
    rw [k5.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.val]
  have hdi : s.gpr .rdi = s₀.gpr .r8 := by
    rw [k5.gpr (by decide), o4.keep.gpr (by decide), o3.keep.gpr (by decide), o2.val, o1.keep.gpr (by decide)]
  have h8 : s.gpr .r8 = s₀.gpr .rdx := by
    rw [k5.gpr (by decide), o4.keep.gpr (by decide), o3.val, o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  have hdx : s.gpr .rdx = s₀.gpr .rcx := by
    rw [k5.gpr (by decide), o4.val, o3.keep.gpr (by decide), o2.keep.gpr (by decide), o1.keep.gpr (by decide)]
  refine WP.seq (WP.mono (rowP_ok (a := vecAtW 16 s₀.mem (s₀.gpr .rsi) k) (ŝ := (List.range k).map f) (E := g) {
    k1 := k1
    k4 := k4
    la := vecAtW_length ..
    ls := by rw [List.length_map, List.length_range]
    aw := fun j hj e he => by
      rw [hm, vecAtW16_get _ _ hj]
      exact VG.Proof.MlKem.polyIsW_toNat ⟨red j hj, rfl⟩ he
    fw := fun j hj => by
      rw [hm, show ((List.range k).map f)[j]! = f j by simp [hj]]
      exact hf j hj
    ew := by rw [hm]; exact hg
    ca := by rw [K.2.1, rd]; exact cov_one (R := ⟨s₀.gpr .rsi, 512 * k⟩) (by simp) (Region.contains_self _ _)
    cf := by rw [K.2.1, rd]; exact cov_one (R := ⟨s₀.gpr .rdx, 1024 * k⟩) (by simp) (Region.contains_self _ _)
    cq := by rw [K.2.2, wr]; exact cov_one (R := ⟨s₀.gpr .rcx, 1024⟩) (by simp) (Region.contains_self _ _)
    cp := by rw [K.2.2, wr]; exact cov_one (R := ⟨s₀.gpr .r8, 4096⟩) (by simp) (contains_pre _ (by decide))
    co := by rw [K.2.2, wr]; exact cov_one (R := ⟨s₀.gpr .rdi, 384⟩) (by simp) (Region.contains_self _ _)
    ap := az.sub_right sP
    fp := sz.sub_right sP
    qp := ez.sub_right sP
    po := kz.symm.sub_left sP
    qo := ke.symm } c (by rw [K.gpr (by decide)]) h8 hdx hdi h11) fun s' R => ?_)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨⟨fun r hr => (K.trans R.keep).gpr ?_, ?_⟩, fun f' g' hf' hg' => ?_⟩⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine Eq.trans (R.frame.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)) (by rw [hm])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [xz.sub_right sP, xk]
  · rw [show (List.range k).map f' = (List.range k).map f from List.map_congr_left fun j hj =>
      fac_inj (hf' j (List.mem_range.mp hj)) (hf j (List.mem_range.mp hj)),
      show g' = g from VG.Proof.MlKem.ext_getElem! fun i hi => rep_inj (hg' i hi) (hg i hi)]
    exact R.out

end VG.Proof.MlKem.X86_64.Z
