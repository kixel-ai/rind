module

public import VerifiedGarbage.Proof.Bignum.X86_64.Exp
import VerifiedGarbage.Proof.Bignum.X86_64.Copy
public import VerifiedGarbage.Impl.Rsa.X86_64
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.Math
public import VerifiedGarbage.Proof.Bignum.Words
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Bignum.EvenLast`, which this module and modules that import it used -/

section

/-!
# An odd exponent less one, byte by byte

`vg_rsa_public_precomputed_checked` exponentiates by `e - 1` for an odd
`e`, reading the bytes of `e` with bit 0 of the last one cleared
(`evenLast`), then multiplies by the input once more.
-/

@[expose] public section

namespace VG.Proof.Bignum

/-- `bs` with bit 0 of its last byte cleared. -/
def evenLast (bs : List Byte) : List Byte :=
  bs.mapIdx fun i b => if i + 1 = bs.length then b &&& 0xFE else b

theorem evenLast_length (bs : List Byte) : (evenLast bs).length = bs.length :=
  List.length_mapIdx

theorem evenLast_getElem (bs : List Byte) {i : Nat} (h : i < bs.length) :
    (evenLast bs)[i]'(by rw [evenLast_length]; exact h) =
      if i + 1 = bs.length then bs[i] &&& 0xFE else bs[i] :=
  List.getElem_mapIdx ..

/-- Clearing bit 0 of a byte subtracts its parity. -/
theorem clear0_toNat : ∀ b : Byte, (b &&& 0xFE).toNat + b.toNat % 2 = b.toNat := by decide

/-- The prefixes but the whole are unchanged. -/
theorem pre_evenLast (bs : List Byte) {i : Nat} (hi : i < bs.length) : pre (evenLast bs) i = pre bs i := by
  unfold pre
  congr 1
  apply List.ext_getElem (by simp only [List.length_take, evenLast_length])
  intro j h₁ h₂
  simp only [List.length_take] at h₁
  rw [List.getElem_take, List.getElem_take, evenLast_getElem bs (by omega_using [hi, h₁])]
  simp only [show j + 1 ≠ bs.length by omega_using [hi, h₁], ↓reduceIte]

/-- `evenLast bs` is `bs` less one, for `bs` of an odd number. -/
theorem os2ip_evenLast {bs : List Byte} (hodd : Spec.Rsa.os2ip bs % 2 = 1) :
    Spec.Rsa.os2ip (evenLast bs) + 1 = Spec.Rsa.os2ip bs := by
  have hL : 0 < bs.length := by
    rcases bs with _ | ⟨b, bs⟩
    · exact absurd hodd (by decide)
    · exact Nat.succ_pos _
  have hl : bs.length - 1 < bs.length := by omega_using [hL]
  have e₁ := pre_succ bs hl
  have e₂ : Spec.Rsa.os2ip (evenLast bs) = 256 * pre bs (bs.length - 1) + (bs[bs.length - 1] &&& 0xFE).toNat := by
    have h₁ : Spec.Rsa.os2ip (evenLast bs) = pre (evenLast bs) (bs.length - 1 + 1) := by
      rw [Nat.sub_add_cancel hL, ← evenLast_length, pre_len]
    rw [h₁, pre_succ (evenLast bs) (by rw [evenLast_length]; exact hl), pre_evenLast bs hl, evenLast_getElem bs hl]
    simp only [show bs.length - 1 + 1 = bs.length by omega_using [hL], ↓reduceIte]
  rw [Nat.sub_add_cancel hL, pre_len] at e₁
  have hc := clear0_toNat bs[bs.length - 1]
  rw [e₁] at hodd
  omega_using [hodd, e₁, e₂, hc]

end VG.Proof.Bignum

end

end

/-!
# `vg_rsa_public_precomputed` on x86-64: the exponentiation

The exponentiation of `vg_rsa_public_precomputed` starts at the first set bit
of `e`: until then `Y` is not used (`YSt`); at that bit `Y := X`, and after
it each bit squares `Y` and multiplies it by `X` if set (`pExpBit_ok`, over
the bits and bytes of `e` in `pExpLoop_ok`), which are read with bit 0 of
the last cleared (`evenLast`): the exponent is `e - 1` for an odd `e`.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64
open VG.Impl.Rsa.X86_64.Precomputed
open VG.Proof.MlKem.X86_64

variable {M : Mont}

/-- Whether the exponentiation started, into ZF. -/
theorem startedTest_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N x E : Nat}
    (hg : Good t B Z w minv) (hZ : slot w 8 ≤ Z) (hy : YSt t.mem B w N x E) :
    WP isa (.block startedTest) t fun t' => t'.zf = some (decide (E = 0)) ∧ t'.mem = t.mem ∧ Keep [.rax] t t' := by
  have hn := hg.scr.nowrap
  have hl : InRegions (t.rd ++ t.wr) (off B (8 * sStarted)) 8 :=
    hg.scr.ld (by have := hdr_lt_slot w 8 (show sStarted < 32 by decide); omega_using [hZ, this])
  refine WP.mono (WP.keep [.rax] (Q := fun t' => t'.zf = some (decide (E = 0)) ∧ t'.mem = t.mem) (by
    unfold startedTest
    xrun [State.ea, hdr, hg.rdi, hdrOff, hl, hy.started, started_test]) rfl)
    fun t' ⟨⟨hz, hm⟩, k⟩ => ⟨hz, hm, k⟩

/-- `start`: `Y := X`, and the exponentiation started. -/
theorem start_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X : Nat}
    (hc : ExpCtx t B Z w minv N X) (hZ : slot w 8 ≤ Z) (hw : 1 ≤ w) (hw' : w < 2 ^ 31) :
    WP isa start t fun t' => ExpCtx t' B Z w minv N X ∧ wv t'.mem B (slot w aY) w = X ∧
      word t'.mem B (8 * sStarted) = 1 ∧ Frm B (startRanges w) t.mem t'.mem ∧ Keep mmRegs t t' := by
  have hs := hc.good.scr
  have hn := hs.nowrap
  have hn' : B.toNat + slot w 8 ≤ 2 ^ 64 := by omega_using [hZ, hn]
  have hX := slot_le (w := w) (show aXm < 8 by decide)
  have hY := slot_le (w := w) (show aY < 8 by decide)
  have hXY : slot w aXm + 8 * (w + 2) ≤ slot w aY := by unfold slot aXm aY; omega_using []
  have hYs := hdr_lt_slot w aY (show sStarted < 32 by decide)
  have hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun i hi =>
    hs.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  unfold start
  refine WP.seq (WP.mono (WP.keep [.r12, .rsi, .rbx] (Q := fun t₁ => t₁.gpr .r12 = BitVec.ofNat 64 w ∧
      t₁.gpr .rsi = off B (slot w aXm) ∧ t₁.gpr .rbx = off B (slot w aY) ∧ t₁.mem = t.mem) (by
    xrun [State.ea, hdr, hc.good.rdi, hdrOff, hl sW (by decide), hl (sArr aXm) (by decide),
      hl (sArr aY) (by decide), hc.good.hdr.hw, hc.good.hdr.harr aXm (by decide),
      hc.good.hdr.harr aY (by decide)]) rfl)
    fun t₁ ⟨⟨h12, hsi, hbx, hm₁⟩, k₁⟩ => ?_)
  refine WP.seq (WP.mono (copyWords_ok hsi hbx h12 hw hw' (by omega_using [hn', hY])
    (fun j hj => by rw [k₁.2.1, k₁.2.2]; exact hs.ld (by omega_using [hZ, hY, hXY, hj]))
    (fun j hj => by rw [k₁.2.2]; exact hs.st (by omega_using [hZ, hY, hj]))
    (fun j hj b hb => Or.inl
        (by rw [ofs_off B (d := slot w aXm + 8 * j) (i := b) (by omega_using [hn', hY, hXY, hj, hb])]; omega_using [hXY, hj, hb])))
    fun t₂ ⟨hv₂, _, ho₂, k₂⟩ => ?_)
  rw [hm₁, hc.x] at hv₂
  rw [hm₁] at ho₂
  have k12 := k₁.trans k₂
  have ha₂ : Arrays B w [aAcc, aTmp, aY] t.mem t₂.mem :=
    Arrays.of_outside (j := aY) (by simp) ho₂ (Nat.le_refl _) (by omega_using [])
  have hc₂ : ExpCtx t₂ B Z w minv N X := hc.of_arrays ⟨hs.congr k12.2.2,
    (k12.gpr (by decide)).trans hc.good.rdi, ha₂.hdr hc.good.hdr⟩ hZ hw ha₂
  refine WP.mono (WP.keep [.rax] (Q := fun t' => t'.mem = t₂.mem.writeW (off B (8 * sStarted))
      (BitVec.setWidth 64 (1 : BitVec 32))) (by
    xrun [State.ea, hdr, hc₂.good.rdi, hdrOff,
      hc₂.good.scr.st (d := 8 * sStarted) (by have := hdr_lt_slot w 8 (show sStarted < 32 by decide); omega_using [hZ, this])])
    rfl) fun t' ⟨hm', k'⟩ => ?_
  refine ⟨ExpCtx.store hc₂ hZ (i := sStarted) (by decide) (by decide) hm' k'.2.2
    ((k'.gpr (by decide)).trans hc₂.good.rdi), ?_, by rw [hm', word_writeW_self]; rfl, ?_,
    (k12.trans k').mono (by decide)⟩
  · rw [hm', hdrStore_wv (i := sStarted) (j := aY) _ _ _ (by decide) (by decide) hn']; exact hv₂
  · rw [hm']
    exact (Frm.of_outside (ho₂.mono (o' := slot w aY) (n' := 8 * (w + 2)) (Nat.le_refl _) (by omega_using []))
      (by simp [startRanges])).trans
      (Frm.of_outside (writeW_outside _ B _ (d := 8 * sStarted) (by omega_using [hn', hY, hYs])) (by simp [startRanges]))

theorem ExpCtx.mem {t t' : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X : Nat}
    (hc : ExpCtx t B Z w minv N X) (hm : t'.mem = t.mem) {regs : List Reg} (k : Keep regs t t')
    (hr : .rdi ∉ regs) : ExpCtx t' B Z w minv N X :=
  ⟨⟨hc.good.scr.congr k.2.2, (k.gpr hr).trans hc.good.rdi, hm ▸ hc.good.hdr⟩, hm ▸ hc.n, hm ▸ hc.inv, hm ▸ hc.x⟩

/-- `Y := Y²` once started. -/
theorem pSq_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x E : Nat}
    (hc : ExpCtx t B Z w minv N X) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hy : YSt t.mem B w N x E) (hz : t.zf = some (decide (E = 0))) :
    WP isa (.ite .ne (M.mm aY aY aY) (.block [])) t fun t' => ExpCtx t' B Z w minv N X ∧
      YSt t'.mem B w N x (2 * E) ∧ Arrays B w [aAcc, aTmp, aY] t.mem t'.mem ∧ Keep mmRegs t t' := by
  rcases hy with ⟨h0, hs0⟩ | ⟨h0, hs1, Y, hY, hYN, hYc⟩
  · refine WP.ite false (by simp [eval, hz, h0]) (by simp) (fun _ => WP.block_nil ⟨hc, ?_,
      fun _ _ => rfl, Keep.refl _ _⟩)
    exact .inl ⟨by omega_using [h0], hs0⟩
  · refine WP.ite true (by simp [eval, hz, h0]) (fun _ => ?_) (by simp)
    refine WP.mono (M.mm_ok (o := aY) (a := aY) (b := aY) hc.good hZ hw hw' (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hc.inv
      (by rw [hc.n, hY]; exact hYN)) fun t₂ ⟨hg₂, hlt₂, hmm₂, ha₂, k₂⟩ => ?_
    rw [hc.n] at hlt₂
    rw [hc.n, hY] at hmm₂
    exact ⟨hc.of_arrays hg₂ hZ (by omega_using [hw]) ha₂, .inr ⟨by omega_using [h0], by rw [ha₂.hslot (by decide)]; exact hs1,
      _, rfl, hlt₂, VG.Proof.Bignum.mont_sq hR hYc hmm₂⟩, ha₂, k₂⟩

/-- If the bit is set, `Y := Y X` once started, or `Y := X` and started. -/
theorem pMul_ok {t₃ : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x E V : Nat}
    (hc₃ : ExpCtx t₃ B Z w minv N X) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N) (hXc : X % N = x * 2 ^ (64 * w) % N)
    (hy₃ : YSt t₃.mem B w N x (2 * E)) (hz₃ : t₃.zf = some (decide (V / 128 % 2 = 0))) :
    WP isa (.ite .ne (.seq (.block startedTest) (.ite .ne (M.mm aY aY aXm) start)) (.block [])) t₃
      fun t₄ => ExpCtx t₄ B Z w minv N X ∧ YSt t₄.mem B w N x (2 * E + V / 128 % 2) ∧
        Frm B (pBitRanges w) t₃.mem t₄.mem ∧ (∀ k < 32, k ≠ sStarted → word t₄.mem B (8 * k) = word t₃.mem B (8 * k)) ∧
        Keep mmRegs t₃ t₄ := by
  have hn := hc₃.good.scr.nowrap
  have h8 : 256 ≤ slot w 0 := by unfold slot hdrBytes; omega_using []
  by_cases hbit : V / 128 % 2 = 0
  · refine WP.ite false (by simp [eval, hz₃, hbit]) (by simp) (fun _ => WP.block_nil ⟨hc₃, ?_,
      Frm.refl _ _ _, fun _ _ _ => rfl, Keep.refl _ _⟩)
    rw [hbit, Nat.add_zero]; exact hy₃
  · refine WP.ite true (by simp [eval, hz₃, hbit]) (fun _ => ?_) (by simp)
    rw [show V / 128 % 2 = 1 by omega_using [hbit]]
    refine WP.seq (WP.mono (startedTest_ok hc₃.good hZ hy₃) fun t₄ ⟨hz₄, hm₄, k₄⟩ => ?_)
    have hc₄ := hc₃.mem hm₄ k₄ (by decide)
    rcases hy₃ with ⟨h0, hs0⟩ | ⟨h0, hs1, Y, hY, hYN, hYc⟩
    · refine WP.ite false (by simp [eval, hz₄, h0]) (by simp) (fun _ => ?_)
      refine WP.mono (start_ok hc₄ hZ (by omega_using [hw]) hw') fun t₅ ⟨hc₅, hv₅, hs₅, hf₅, k₅⟩ => ?_
      refine ⟨hc₅, .inr ⟨by omega_using [], hs₅, X, hv₅, hXN, by rw [show 2 * E + 1 = 1 by omega_using [h0], Nat.pow_one]; exact hXc⟩,
        by rw [← hm₄]; exact hf₅.mono (startRanges_sub w), fun k hk hk' => ?_, (k₄.trans k₅).mono (by decide)⟩
      rw [hf₅.word_eq (fun r hr => by
        simp only [startRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        have := hdr_lt_slot w aY hk
        rcases hr with rfl | rfl
        · omega_using [this]
        · simp only [sStarted, sFn] at hk' ⊢; omega_using [hk']) (by omega_using [hk]), hm₄]
    · refine WP.ite true (by simp [eval, hz₄, h0]) (fun _ => ?_) (by simp)
      refine WP.mono (M.mm_ok (o := aY) (a := aY) (b := aXm) hc₄.good hZ hw hw' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hc₄.inv
        (by rw [hc₄.x, hc₄.n]; exact hXN)) fun t₅ ⟨hg₅, hlt₅, hmm₅, ha₅, k₅⟩ => ?_
      rw [hc₄.n] at hlt₅
      rw [hc₄.n, hc₄.x, hm₄, hY] at hmm₅
      refine ⟨hc₄.of_arrays hg₅ hZ (by omega_using [hw]) ha₅, .inr ⟨by omega_using [], by rw [ha₅.hslot (by decide), hm₄]; exact hs1,
        _, rfl, hlt₅, VG.Proof.Bignum.mont_mulx hR hYc hXc hmm₅⟩,
        by rw [← hm₄]; exact Frm.of_arrays ha₅ (by simp [pBitRanges, bitRanges]),
        fun k hk _ => by rw [ha₅.hslot hk, hm₄], (k₄.trans k₅).mono (by decide)⟩

/-- One bit of `e`: `YSt` for the prefix `E` becomes `YSt` for `2 E + bit`,
for the bit at the top of the byte `V / 128 mod 2`; `V` doubles and the bit
count `b` drops. -/
theorem pExpBit_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x E V b : Nat}
    (hc : ExpCtx t B Z w minv N X) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N) (hXc : X % N = x * 2 ^ (64 * w) % N)
    (hy : YSt t.mem B w N x E)
    (hV : word t.mem B (8 * sV) = BitVec.ofNat 64 V) (hV' : V < 2 ^ 62)
    (hb : word t.mem B (8 * sBit) = BitVec.ofNat 64 b) (hb1 : 1 ≤ b) (hb' : b < 2 ^ 31) :
    WP isa (Precomputed.expBit M.mm) t fun t' => ExpCtx t' B Z w minv N X ∧ YSt t'.mem B w N x (2 * E + V / 128 % 2) ∧
      word t'.mem B (8 * sV) = BitVec.ofNat 64 (V + V) ∧ word t'.mem B (8 * sBit) = BitVec.ofNat 64 (b - 1) ∧
      t'.zf = some (decide (b - 1 = 0)) ∧ Frm B (pBitRanges w) t.mem t'.mem ∧ Keep mmRegs t t' := by
  have hn := hc.good.scr.nowrap
  have hn' : B.toNat + slot w 8 ≤ 2 ^ 64 := by omega_using [hZ, hn]
  have eV : sV = 25 := rfl
  have eB : sBit = 24 := rfl
  have eS : sStarted = 27 := rfl
  have h8 : 256 ≤ slot w 0 := by unfold slot hdrBytes; omega_using []
  unfold Precomputed.expBit
  -- Whether started.
  refine WP.seq (WP.mono (startedTest_ok hc.good hZ hy) fun t₁ ⟨hz₁, hm₁, k₁⟩ => ?_)
  have hc₁ := hc.mem hm₁ k₁ (by decide)
  -- `Y := Y²` if started.
  refine WP.seq (WP.mono (pSq_ok (x := x) hc₁ hZ hw hw' hR (by rw [hm₁]; exact hy) hz₁) fun t₂ ⟨hc₂, hy₂, ha₂, k₂⟩ => ?_)
  have hV₂ : word t₂.mem B (8 * sV) = BitVec.ofNat 64 V := by rw [ha₂.hslot (by decide), hm₁]; exact hV
  have hb₂ : word t₂.mem B (8 * sBit) = BitVec.ofNat 64 b := by rw [ha₂.hslot (by decide), hm₁]; exact hb
  have hl₂ : ∀ i < 32, InRegions (t₂.rd ++ t₂.wr) (off B (8 * i)) 8 := fun i hi =>
    hc₂.good.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  -- The bit, into ZF.
  refine WP.seq (WP.mono (WP.keep [.rax] (Q := fun t₃ => t₃.zf = some (decide (V / 128 % 2 = 0)) ∧
      t₃.mem = t₂.mem) (by
    unfold bitTest
    xrun [State.ea, hdr, hc₂.good.rdi, hdrOff, hl₂ sV (by decide), hV₂, bit7 V (by omega_using [hV'])]) rfl)
    fun t₃ ⟨⟨hz₃, hm₃⟩, k₃⟩ => ?_)
  have hc₃ := hc₂.mem hm₃ k₃ (by decide)
  have hy₃ : YSt t₃.mem B w N x (2 * E) := by rw [hm₃]; exact hy₂
  -- If the bit is set: `Y := Y X` if started, `Y := X` and started if not.
  refine WP.seq (WP.mono (pMul_ok hc₃ hZ hw hw' hR hXN hXc hy₃ hz₃) fun t₄ ⟨hc₄, hy₄, hf₄, hh₄, k₄⟩ => ?_)
  -- The next bit.
  have hV₄ : word t₄.mem B (8 * sV) = BitVec.ofNat 64 V := by
    rw [hh₄ sV (by decide) (by decide), hm₃]; exact hV₂
  have hb₄ : word t₄.mem B (8 * sBit) = BitVec.ofNat 64 b := by
    rw [hh₄ sBit (by decide) (by decide), hm₃]; exact hb₂
  have hl₄ : ∀ i < 32, InRegions (t₄.rd ++ t₄.wr) (off B (8 * i)) 8 := fun i hi =>
    hc₄.good.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hs₄ : ∀ i < 32, InRegions t₄.wr (off B (8 * i)) 8 := fun i hi =>
    hc₄.good.scr.st (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hV₄' : (t₄.mem.writeW (off B (8 * sV)) (BitVec.ofNat 64 (V + V))).readW (off B (8 * sBit)) 64 =
      BitVec.ofNat 64 b := by
    rw [← hb₄]; exact (writeW_outside _ B _ (by omega_using [eV])).word (by unfold sV sBit sFn; omega_using []) (by omega_using [eB])
  refine WP.mono (WP.keep [.rax] (Q := fun t' => t'.mem = (t₄.mem.writeW (off B (8 * sV))
      (BitVec.ofNat 64 (V + V))).writeW (off B (8 * sBit)) (BitVec.ofNat 64 (b - 1)) ∧
      t'.zf = some (decide (b - 1 = 0))) (by
    unfold bitNext
    xrun [State.ea, hdr, hc₄.good.rdi, hdrOff, hl₄ sV (by decide), hs₄ sV (by decide), hV₄, hV₄',
      hs₄ sBit (by decide), hl₄ sBit (by decide), ← BitVec.ofNat_add,
      ofNat64_pred hb1 (by omega_using [hb']), ofNat64_beq_zero (show b - 1 < 2 ^ 64 by omega_using [hb'])]) rfl)
    fun t' ⟨⟨hm', hz'⟩, k'⟩ => ?_
  have o1 := writeW_outside t₄.mem B (BitVec.ofNat 64 (V + V)) (d := 8 * sV) (by unfold sV sFn; omega_using [])
  have o2 := writeW_outside (t₄.mem.writeW (off B (8 * sV)) (BitVec.ofNat 64 (V + V))) B
    (BitVec.ofNat 64 (b - 1)) (d := 8 * sBit) (by omega_using [eB])
  have hkeep : ∀ j < 8, wv t'.mem B (slot w j) w = wv t₄.mem B (slot w j) w := fun j hj => by
    rw [hm', o2.wv (by have := hdr_lt_slot w j (show sBit < 32 by decide); omega_using [this])
      (by have := slot_le (w := w) hj; omega_using [hn', this]),
      o1.wv (by have := hdr_lt_slot w j (show sV < 32 by decide); omega_using [this])
      (by have := slot_le (w := w) hj; omega_using [hn', this])]
  have hw0 : word t'.mem B (slot w aN) = word t₄.mem B (slot w aN) := by
    have := slot_le (w := w) (show aN < 8 by decide)
    rw [hm', o2.word (by have := hdr_lt_slot w aN (show sBit < 32 by decide); omega_using [this]) (by omega_using [hn', this]),
      o1.word (by have := hdr_lt_slot w aN (show sV < 32 by decide); omega_using [this]) (by omega_using [hn', this])]
  have hst' : word t'.mem B (8 * sStarted) = word t₄.mem B (8 * sStarted) := by
    rw [hm', hdrStore_hdr (i := sBit) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := sV) _ _ _ (by decide) (by decide) (by decide)]
  have hgood : Good t' B Z w minv := ⟨hc₄.good.scr.congr k'.2.2, (k'.gpr (by decide)).trans hc₄.good.rdi,
    by rw [hm']; exact Hdr.store (Hdr.store hc₄.good.hdr (by decide) (by decide) _) (by decide) (by decide) _⟩
  refine ⟨⟨hgood, by rw [hkeep aN (by decide)]; exact hc₄.n, by rw [hw0]; exact hc₄.inv,
    by rw [hkeep aXm (by decide)]; exact hc₄.x⟩, YSt.congr hy₄ hst' (hkeep aY (by decide)), ?_, ?_, hz', ?_,
    ((((k₁.trans k₂).trans k₃).trans k₄).trans k').mono (by decide)⟩
  · rw [hm', o2.word (by unfold sV sBit sFn; omega_using []) (by omega_using [eV]), word_writeW_self]
  · rw [hm', word_writeW_self]
  · rw [hm']
    exact ((((by rw [hm₁]; exact Frm.refl _ _ _ : Frm B (pBitRanges w) t.mem t₁.mem).trans
      (Frm.of_arrays ha₂ (by simp [pBitRanges, bitRanges]))).trans (by rw [hm₃]; exact Frm.refl _ _ _)).trans hf₄).trans
      ((Frm.of_outside o1 (by simp [pBitRanges, bitRanges])).trans (Frm.of_outside o2 (by simp [pBitRanges, bitRanges])))

/-! ## The bits of a byte -/

/-- After `j` bits of the byte `v` from `t₀`, after the prefix `E`. -/
structure PBitInv (t₀ : State) (B : Addr) (Z w : Nat) (minv : BitVec 64) (N X x E v : Nat) (j : Nat)
    (t : State) : Prop where
  ctx : ExpCtx t B Z w minv N X
  y : YSt t.mem B w N x (E * 2 ^ j + v / 2 ^ (8 - j))
  v : word t.mem B (8 * sV) = BitVec.ofNat 64 (v * 2 ^ j)
  b : word t.mem B (8 * sBit) = BitVec.ofNat 64 (8 - j)
  frm : Frm B (pBitRanges w) t₀.mem t.mem
  keep : Keep mmRegs t₀ t

/-- Bit `j` of the byte `v`. -/
theorem pBitStep_ok {t s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x E v : Nat}
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N) (hXc : X % N = x * 2 ^ (64 * w) % N)
    (hv : v < 256) {j : Nat} (hj : j < 8) (hI : PBitInv t B Z w minv N X x E v j s) :
    WP isa (Precomputed.expBit M.mm) s fun s' => s'.zf = some (decide (j + 1 = 8)) ∧
      PBitInv t B Z w minv N X x E v (j + 1) s' := by
  have hp : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hj])
  refine WP.mono (pExpBit_ok hI.ctx hZ hw hw' hR hXN hXc hI.y hI.v
    (by have := Nat.mul_le_mul_left v hp; omega_using [hv, this]) hI.b (by omega_using [hj]) (by omega_using []))
    fun s' ⟨hc', hy', hV', hb', hz', hfr', k'⟩ => ⟨?_, ⟨hc', ?_, ?_, ?_,
      hI.frm.trans hfr', (hI.keep.trans k').mono (by decide)⟩⟩
  · rw [hz']; congr 1; exact decide_eq_decide.mpr (by omega_using [hj])
  · rwa [show 2 * (E * 2 ^ j + v / 2 ^ (8 - j)) + v * 2 ^ j / 128 % 2 =
      E * 2 ^ (j + 1) + v / 2 ^ (8 - (j + 1)) by
        rw [Nat.mul_add, Nat.add_assoc, bit_step (by omega_using [hj]), show 7 - j = 8 - (j + 1) by omega_using [],
          Nat.pow_succ, Nat.mul_comm 2 (E * 2 ^ j), Nat.mul_assoc]] at hy'
  · rw [hV', ← Nat.two_mul, Nat.pow_succ]; congr 1; rw [Nat.mul_comm, Nat.mul_assoc]
  · rw [hb']; congr 1

theorem pBits_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x E v : Nat}
    (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N) (hXc : X % N = x * 2 ^ (64 * w) % N)
    (hv : v < 256) (h0 : PBitInv t B Z w minv N X x E v 0 t) :
    WP isa (.loop (Precomputed.expBit M.mm) .ne) t (PBitInv t B Z w minv N X x E v 8) :=
  wp_upto (a := 0) (N := 8) (by decide) (PBitInv t B Z w minv N X x E v)
    (fun _ _ hj _ hI => pBitStep_ok hZ hw hw' hR hXN hXc hv hj hI) (fun _ h => h) h0

/-! ## The bytes -/

/-- After `i` bytes of `e` (`L` bytes `eb` at `ep`) from `t₀`. -/
structure PByteInv (t₀ : State) (B : Addr) (Z w : Nat) (minv : BitVec 64) (N X x : Nat) (ep : Addr)
    (L : Nat) (eb : List Byte) (i : Nat) (t : State) : Prop where
  ctx : ExpCtx t B Z w minv N X
  y : YSt t.mem B w N x (pre eb i)
  idx : word t.mem B (8 * sI) = BitVec.ofNat 64 i
  e : word t.mem B (8 * sE) = ep
  len : word t.mem B (8 * sElen) = BitVec.ofNat 64 L
  frm : Frm B (pExpRanges w) t₀.mem t.mem
  keep : Keep mmRegs t₀ t

/-- `byteHead`'s loads: `e` and the byte index. -/
theorem pByteHead1_ok {t₀ t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x : Nat} {ep : Addr}
    {L : Nat} {eb : List Byte} {i : Nat} (hZ : slot w 8 ≤ Z) (hI : PByteInv t₀ B Z w minv N X x ep L eb i t) :
    WP isa (.block [.mov .rax (.mem (hdr sE)), .mov .rcx (.mem (hdr sI))]) t fun t₁ =>
      t₁.gpr .rax = ep ∧ t₁.gpr .rcx = BitVec.ofNat 64 i ∧ PByteInv t₀ B Z w minv N X x ep L eb i t₁ := by
  have hc := hI.ctx
  have hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun i hi =>
    hc.good.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  refine WP.mono (WP.keep [.rax, .rcx] (Q := fun t₁ => t₁.gpr .rax = ep ∧ t₁.gpr .rcx = BitVec.ofNat 64 i ∧
      t₁.mem = t.mem) (by
    xrun [State.ea, hdr, hc.good.rdi, hdrOff, hl sE (by decide), hl sI (by decide), hI.e, hI.idx]) rfl)
    fun t₁ ⟨⟨h1, h2, hm⟩, k⟩ => ⟨h1, h2, ?_⟩
  exact ⟨hc.mem hm k (by decide), hm ▸ hI.y, hm ▸ hI.idx, hm ▸ hI.e, hm ▸ hI.len, hm ▸ hI.frm,
    (hI.keep.trans k).mono (by decide)⟩

theorem clear0_mask : ∀ b : Byte, BitVec.setWidth 64 b &&&
    (0#64 - BitVec.setWidth 64 (BitVec.ofBool true) - 1) = BitVec.setWidth 64 (b &&& 0xFE) := by decide

theorem keep_mask : ∀ b : Byte, BitVec.setWidth 64 b &&&
    (0#64 - BitVec.setWidth 64 (BitVec.ofBool false) - 1) = BitVec.setWidth 64 b := by decide

/-- `byteHeadEven`'s mask of byte `i` of `L`: bit 0 cleared if it is the last. -/
theorem evenLast_mask {eb : List Byte} {i L : Nat} (hL : eb.length = L) (hL' : L < 2 ^ 31) (hi : i < L) :
    BitVec.setWidth 64 (eb[i]'(by omega_using [hL, hi])) &&&
      (0#64 - BitVec.setWidth 64
        (BitVec.ofBool (decide ((BitVec.ofNat 64 i + 1 - BitVec.ofNat 64 L).toNat < BitVec.toNat (1 : BitVec 64)))) - 1) =
      BitVec.setWidth 64 ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])) := by
  have hd : decide ((BitVec.ofNat 64 i + 1 - BitVec.ofNat 64 L).toNat < BitVec.toNat (1 : BitVec 64)) =
      decide (i + 1 = eb.length) := by
    apply decide_eq_decide.mpr
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
    omega_using [hL, hL', hi]
  rw [hd, evenLast_getElem eb (by omega_using [hL, hi])]
  by_cases h : i + 1 = eb.length
  · simp only [h, decide_true, ↓reduceIte]; exact clear0_mask _
  · simp only [h, decide_false, ↓reduceIte]; exact keep_mask _

theorem byteHeadEven_eq : byteHeadEven = ([.mov .rax (.mem (hdr sE)), .mov .rcx (.mem (hdr sI))] : List Instr) ++
    ([.movzx8 .rax { base := .rax, index := some .rcx }, .alu .add .rcx (.imm 1),
      .alu .sub .rcx (.mem (hdr sElen)), .alu .cmp .rcx (.imm 1), .alu .sbb .rcx (.reg .rcx),
      .alu .sub .rcx (.imm 1), .alu .and .rax (.reg .rcx), .store (hdr sV) .rax, .mov32 .rax (.imm 8),
      .store (hdr sBit) .rax] : List Instr) := rfl

/-- `byteHeadEven`'s byte of `e`, bit 0 cleared if it is the last, into
`sV`, and the bit count 8: the start of the bits. -/
theorem pByteHead2_ok {t₀ t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x : Nat} {ep : Addr}
    {L : Nat} {eb : List Byte} {i : Nat} (hZ : slot w 8 ≤ Z) (hL : eb.length = L) (hL' : L < 2 ^ 31) (hi : i < L)
    (hrd : ∀ i < L, InRegions (t₀.rd ++ t₀.wr) (ep + BitVec.ofNat 64 i) 1)
    (hbytes : ∀ i (h : i < L), t₀.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h]))
    (hout : ∀ i < L, Z ≤ ofs B (ep + BitVec.ofNat 64 i))
    (hI : PByteInv t₀ B Z w minv N X x ep L (evenLast eb) i t) (hax : t.gpr .rax = ep)
    (hcx : t.gpr .rcx = BitVec.ofNat 64 i) :
    WP isa (.block [.movzx8 .rax { base := .rax, index := some .rcx }, .alu .add .rcx (.imm 1),
      .alu .sub .rcx (.mem (hdr sElen)), .alu .cmp .rcx (.imm 1), .alu .sbb .rcx (.reg .rcx),
      .alu .sub .rcx (.imm 1), .alu .and .rax (.reg .rcx), .store (hdr sV) .rax, .mov32 .rax (.imm 8),
      .store (hdr sBit) .rax]) t fun t₁ =>
      t₁.mem = (t.mem.writeW (off B (8 * sV)) (((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).setWidth 64)).writeW (off B (8 * sBit))
        (BitVec.setWidth 64 (8 : BitVec 32)) ∧ Keep [.rax, .rcx] t t₁ ∧
      PBitInv t₁ B Z w minv N X x (pre (evenLast eb) i) ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).toNat 0 t₁ := by
  have hc := hI.ctx
  have hn := hc.good.scr.nowrap
  have hn' : B.toNat + slot w 8 ≤ 2 ^ 64 := by omega_using [hZ, hn]
  have hs : ∀ i < 32, InRegions t.wr (off B (8 * i)) 8 := fun i hi =>
    hc.good.scr.st (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun i hi =>
    hc.good.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hrdi : InRegions (t.rd ++ t.wr) (ep + BitVec.ofNat 64 i) 1 := by
    rw [hI.keep.2.1, hI.keep.2.2]; exact hrd i hi
  have hbi : t.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, hi]) := by
    rw [hI.frm _ fun r hr => Or.inr (by have := pExpRanges_le w r hr; have := hout i hi; omega_arith)]
    exact hbytes i hi
  refine WP.mono (WP.keep [.rax, .rcx] (Q := fun t₁ => t₁.mem = (t.mem.writeW (off B (8 * sV))
      (((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).setWidth 64)).writeW (off B (8 * sBit)) (BitVec.setWidth 64 (8 : BitVec 32))) (by
    xrun [State.ea, hdr, hc.good.rdi, hdrOff, hax, hcx, byteRead, hrdi, hbi, hs sV (by decide),
      hs sBit (by decide), hl sElen (by decide), hI.len, evenLast_mask hL hL' hi]) rfl)
    fun t₁ ⟨hm₁, k₁⟩ => ⟨hm₁, k₁, ?_⟩
  have hc₁ : ExpCtx t₁ B Z w minv N X := ⟨⟨hc.good.scr.congr k₁.2.2, (k₁.gpr (by decide)).trans hc.good.rdi,
    by rw [hm₁]; exact Hdr.store (Hdr.store hc.good.hdr (by decide) (by decide) _) (by decide) (by decide) _⟩,
    by rw [hm₁, hdrStore_wv (i := sBit) (j := aN) _ _ _ (by decide) (by decide) hn',
      hdrStore_wv (i := sV) (j := aN) _ _ _ (by decide) (by decide) hn']; exact hc.n,
    by rw [hm₁, hdrStore_word (i := sBit) (j := aN) _ _ _ (by decide) (by decide) hn',
      hdrStore_word (i := sV) (j := aN) _ _ _ (by decide) (by decide) hn']; exact hc.inv,
    by rw [hm₁, hdrStore_wv (i := sBit) (j := aXm) _ _ _ (by decide) (by decide) hn',
      hdrStore_wv (i := sV) (j := aXm) _ _ _ (by decide) (by decide) hn']; exact hc.x⟩
  have hv : ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).toNat < 256 :=
    ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).isLt
  refine ⟨hc₁, ?_, ?_, ?_, Frm.refl _ _ _, Keep.refl _ _⟩
  · rw [Nat.pow_zero, Nat.mul_one, Nat.sub_zero, Nat.div_eq_of_lt (show _ < 2 ^ 8 from hv), Nat.add_zero]
    exact YSt.congr hI.y (by rw [hm₁, hdrStore_hdr (i := sBit) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := sV) _ _ _ (by decide) (by decide) (by decide)])
      (by rw [hm₁, hdrStore_wv (i := sBit) (j := aY) _ _ _ (by decide) (by decide) hn',
        hdrStore_wv (i := sV) (j := aY) _ _ _ (by decide) (by decide) hn'])
  · rw [hm₁, hdrStore_hdr (i := sBit) (k := sV) _ _ _ (by decide) (by decide) (by decide),
      word_writeW_self, setWidth_byte]
  · rw [hm₁, word_writeW_self]; rfl

/-- One byte of `e`: its eight bits, then the next byte. -/
theorem pByte_ok {t₀ t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x : Nat} {ep : Addr} {L : Nat}
    {eb : List Byte} {i : Nat} (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N) (hXc : X % N = x * 2 ^ (64 * w) % N)
    (hL : eb.length = L) (hL' : L < 2 ^ 31) (hi : i < L)
    (hrd : ∀ i < L, InRegions (t₀.rd ++ t₀.wr) (ep + BitVec.ofNat 64 i) 1)
    (hbytes : ∀ i (h : i < L), t₀.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h]))
    (hout : ∀ i < L, Z ≤ ofs B (ep + BitVec.ofNat 64 i))
    (hI : PByteInv t₀ B Z w minv N X x ep L (evenLast eb) i t) :
    WP isa (.seq (.block byteHeadEven) (.seq (.loop (Precomputed.expBit M.mm) .ne) (.block byteNext))) t fun t' =>
      t'.zf = some (decide (i + 1 = L)) ∧ PByteInv t₀ B Z w minv N X x ep L (evenLast eb) (i + 1) t' := by
  have hn := hI.ctx.good.scr.nowrap
  have hn' : B.toNat + slot w 8 ≤ 2 ^ 64 := by omega_using [hZ, hn]
  rw [byteHeadEven_eq]
  refine WP.seq ((WP.block_append_iff).mpr (WP.mono (pByteHead1_ok hZ hI) fun tₐ ⟨hax, hcx, hIₐ⟩ =>
    WP.mono (pByteHead2_ok hZ hL hL' hi hrd hbytes hout hIₐ hax hcx) fun t₁ ⟨hm₁, k₁, hB0⟩ => ?_))
  have hv : ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).toNat < 256 :=
    ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).isLt
  refine WP.seq (WP.mono (pBits_ok hZ hw hw' hR hXN hXc hv hB0) fun t₂ h₂ => ?_)
  -- The next byte.
  have hc₂ := h₂.ctx
  have hl₂ : ∀ i < 32, InRegions (t₂.rd ++ t₂.wr) (off B (8 * i)) 8 := fun i hi =>
    hc₂.good.scr.ld (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hs₂ : ∀ i < 32, InRegions t₂.wr (off B (8 * i)) 8 := fun i hi =>
    hc₂.good.scr.st (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  have hh₂ : ∀ k < 32, k ≠ sV → k ≠ sBit → k ≠ sStarted → word t₂.mem B (8 * k) = word tₐ.mem B (8 * k) :=
    fun k hk h1 h2 h3 => by
      rw [h₂.frm.word_eq (pBitRanges_hdr w hk h1 h2 h3) (by omega_using [hk]), hm₁,
        hdrStore_hdr (i := sBit) _ _ _ (by decide) hk (Ne.symm h2),
        hdrStore_hdr (i := sV) _ _ _ (by decide) hk (Ne.symm h1)]
  have hidx₂ := (hh₂ sI (by decide) (by decide) (by decide) (by decide)).trans hIₐ.idx
  have he₂ := (hh₂ sE (by decide) (by decide) (by decide) (by decide)).trans hIₐ.e
  have hlen₂ := (hh₂ sElen (by decide) (by decide) (by decide) (by decide)).trans hIₐ.len
  have hlen₂' : (t₂.mem.writeW (off B (8 * sI)) (BitVec.ofNat 64 (i + 1))).readW (off B (8 * sElen)) 64 =
      BitVec.ofNat 64 L := by
    rw [← hlen₂]; exact hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)
  refine WP.mono (WP.keep [.rax] (Q := fun t' => t'.mem = t₂.mem.writeW (off B (8 * sI))
      (BitVec.ofNat 64 (i + 1)) ∧ t'.zf = some (decide (i + 1 = L))) (by
    unfold byteNext
    xrun [State.ea, hdr, hc₂.good.rdi, hdrOff, hl₂ sI (by decide), hs₂ sI (by decide), hidx₂,
      ofNat_add_one, hl₂ sElen (by decide), hlen₂', ofNat_sub_beq (show i + 1 < 2 ^ 64 by omega_using [hL', hi])
      (show L < 2 ^ 64 by omega_using [hL'])]) rfl)
    fun t' ⟨⟨hm', hz'⟩, k'⟩ => ⟨hz', ?_⟩
  refine ⟨ExpCtx.store hc₂ hZ (i := sI) (by decide) (by decide) hm' k'.2.2 ((k'.gpr (by decide)).trans
    hc₂.good.rdi), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hy := h₂.y
    rw [show pre (evenLast eb) i * 2 ^ 8 + ((evenLast eb)[i]'(by rw [evenLast_length]; omega_using [hL, hi])).toNat /
        2 ^ (8 - 8) = pre (evenLast eb) (i + 1) by
      rw [pre_succ (evenLast eb) (by rw [evenLast_length]; omega_using [hL, hi])]; omega_using []] at hy
    exact YSt.congr hy (by rw [hm', hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)])
      (by rw [hm', hdrStore_wv (i := sI) (j := aY) _ _ _ (by decide) (by decide) hn'])
  · rw [hm', word_writeW_self]
  · rw [hm', hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)]; exact he₂
  · rw [hm', hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)]; exact hlen₂
  · have f₁ : Frm B (pExpRanges w) tₐ.mem t₁.mem := by
      rw [hm₁]
      exact (Frm.of_outside (writeW_outside tₐ.mem B _ (d := 8 * sV) (by unfold sV sFn; omega_using []))
        (by simp [pExpRanges, pBitRanges, bitRanges])).trans
        (Frm.of_outside (writeW_outside _ B _ (d := 8 * sBit) (by unfold sBit sFn; omega_using []))
          (by simp [pExpRanges, pBitRanges, bitRanges]))
    have f₃ : Frm B (pExpRanges w) t₂.mem t'.mem := by
      rw [hm']; exact Frm.of_outside (writeW_outside _ B _ (d := 8 * sI) (by unfold sI sFn; omega_using []))
        (by simp [pExpRanges])
    exact ((hIₐ.frm.trans f₁).trans (h₂.frm.mono (pBitRanges_sub w))).trans f₃
  · exact (((hIₐ.keep.trans k₁).trans h₂.keep).trans k').mono (by decide)

/-- The loop's start: byte index 0, not started. -/
theorem pExpInit_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x : Nat} {ep : Addr}
    {L : Nat} {eb : List Byte} (hc : ExpCtx t B Z w minv N X) (hZ : slot w 8 ≤ Z)
    (he : word t.mem B (8 * sE) = ep) (hlen : word t.mem B (8 * sElen) = BitVec.ofNat 64 L) :
    WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (hdr sI) .rax, .store (hdr sStarted) .rax]) t
      (PByteInv t B Z w minv N X x ep L eb 0) := by
  have hn := hc.good.scr.nowrap
  have hn' : B.toNat + slot w 8 ≤ 2 ^ 64 := by omega_using [hZ, hn]
  have hst : ∀ i < 32, InRegions t.wr (off B (8 * i)) 8 := fun i hi =>
    hc.good.scr.st (by have := hdr_lt_slot w 8 hi; omega_using [hZ, this])
  refine WP.mono (WP.keep [.rax] (Q := fun t₁ => t₁.mem = (t.mem.writeW (off B (8 * sI))
      (BitVec.setWidth 64 (0 : BitVec 32))).writeW (off B (8 * sStarted)) (BitVec.setWidth 64 (0 : BitVec 32))) (by
    xrun [State.ea, hdr, hc.good.rdi, hdrOff, hst sI (by decide), hst sStarted (by decide)]) rfl)
    fun t₁ ⟨hm₁, k₁⟩ => ?_
  have hc₁ : ExpCtx t₁ B Z w minv N X := ⟨⟨hc.good.scr.congr k₁.2.2, (k₁.gpr (by decide)).trans hc.good.rdi,
    by rw [hm₁]; exact Hdr.store (Hdr.store hc.good.hdr (by decide) (by decide) _) (by decide) (by decide) _⟩,
    by rw [hm₁, hdrStore_wv (i := sStarted) (j := aN) _ _ _ (by decide) (by decide) hn',
      hdrStore_wv (i := sI) (j := aN) _ _ _ (by decide) (by decide) hn']; exact hc.n,
    by rw [hm₁, hdrStore_word (i := sStarted) (j := aN) _ _ _ (by decide) (by decide) hn',
      hdrStore_word (i := sI) (j := aN) _ _ _ (by decide) (by decide) hn']; exact hc.inv,
    by rw [hm₁, hdrStore_wv (i := sStarted) (j := aXm) _ _ _ (by decide) (by decide) hn',
      hdrStore_wv (i := sI) (j := aXm) _ _ _ (by decide) (by decide) hn']; exact hc.x⟩
  refine ⟨hc₁, .inl ⟨pre_zero eb, by rw [hm₁, word_writeW_self]; rfl⟩, ?_, ?_, ?_, ?_, k₁.mono (by decide)⟩
  · rw [hm₁, hdrStore_hdr (i := sStarted) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]; rfl
  · rw [hm₁, hdrStore_hdr (i := sStarted) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)]; exact he
  · rw [hm₁, hdrStore_hdr (i := sStarted) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := sI) _ _ _ (by decide) (by decide) (by decide)]; exact hlen
  · rw [hm₁]
    exact (Frm.of_outside (writeW_outside _ B _ (d := 8 * sI) (by unfold sI sFn; omega_using [])) (by simp [pExpRanges])).trans
      (Frm.of_outside (writeW_outside _ B _ (d := 8 * sStarted) (by unfold sStarted sFn; omega_using []))
        (by simp [pExpRanges, pBitRanges]))

/-- The exponentiation: `YSt` for `e`, the `L` bytes `eb` at `ep`, outside the
working space. -/
theorem pExpLoop_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N X x : Nat} {ep : Addr}
    {L : Nat} {eb : List Byte} (hc : ExpCtx t B Z w minv N X) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w)
    (hw' : w < 2 ^ 31) (hR : Nat.Coprime (2 ^ (64 * w)) N) (hXN : X < N)
    (hXc : X % N = x * 2 ^ (64 * w) % N)
    (he : word t.mem B (8 * sE) = ep) (hlen : word t.mem B (8 * sElen) = BitVec.ofNat 64 L)
    (hL : eb.length = L) (hL1 : 1 ≤ L) (hL' : L < 2 ^ 31)
    (hrd : ∀ i < L, InRegions (t.rd ++ t.wr) (ep + BitVec.ofNat 64 i) 1)
    (hbytes : ∀ i (h : i < L), t.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h]))
    (hout : ∀ i < L, Z ≤ ofs B (ep + BitVec.ofNat 64 i)) :
    WP isa (Precomputed.expLoop M.mm) t fun t' => ExpCtx t' B Z w minv N X ∧
      YSt t'.mem B w N x (Spec.Rsa.os2ip (evenLast eb)) ∧ Frm B (pExpRanges w) t.mem t'.mem ∧ Keep mmRegs t t' := by
  unfold Precomputed.expLoop
  refine WP.seq (WP.mono (pExpInit_ok (x := x) (eb := evenLast eb) hc hZ he hlen) fun t₁ h₁ => ?_)
  refine wp_upto (a := 0) (N := L) (by omega_using [hL1]) (PByteInv t B Z w minv N X x ep L (evenLast eb))
    (fun i _ hi s hI => pByte_ok hZ hw hw' hR hXN hXc hL hL' hi hrd hbytes hout hI)
    (fun s hI => ?_) h₁
  exact ⟨hI.ctx, by rw [← pre_len, evenLast_length, hL]; exact hI.y, hI.frm, hI.keep⟩

end VG.Proof.Bignum.X86_64
