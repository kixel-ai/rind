module
public import VerifiedGarbage.Impl.Rsa.X86_64.CheckKey
public import VerifiedGarbage.Proof.Rsa.X86_64.KeyCtx
public import VerifiedGarbage.Proof.Rsa.X86_64.KeyWord
import VerifiedGarbage.Proof.Rsa.X86_64.KeyPhases
import VerifiedGarbage.Proof.Bignum.X86_64.PubOut
import VerifiedGarbage.Proof.Rsa.KeyParts
import VerifiedGarbage.Proof.Bignum.X86_64.R2
import VerifiedGarbage.Proof.Rsa.X86_64.KeyWide
import VerifiedGarbage.Proof.Rsa.X86_64.CrtKeyPhases
import VerifiedGarbage.Proof.Rsa.X86_64.KeySteps
import VerifiedGarbage.Proof.Rsa.Octets

/-! ### `Rsa.X86_64.KeyMod`, which only this module used -/

section

/-!
# `vg_rsa_check_key` on x86-64: the checks modulo `X - 1`

`modChecks sX sXlen sDX sYlen` for the prime `X` and its exponent `dX`: `sMask`
and'ed with the masks of `dX < M`, `R₁ = 1` and `R₂ = 1`, for `M = X - 1`
(when `X > 0`). The first remainder is `e d mod M` when `X ≥ 2` and the
preceding checks establish `d < N = X Y`; the second is `e dX mod M`
when `X > 0` and `dX < M` (`modChecks_ok`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.Key

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Rsa.X86_64.CheckKey
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64.Public (aN aX aAcc aTmp aOne sMask)

theorem modChecks_ok {s t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {N : Nat}
    (h : KCtx s t B Z w minv N) {b : Bool} (hm : word t.mem B (8 * sMask) = mask b)
    {sX sXlen sDX : Nat} (hsX : sX < 32) (hsXl : sXlen < 32) (hsDX : sDX < 32)
    (nX : sX ≠ sMask) (nXl : sXlen ≠ sMask) (nDX : sDX ≠ sMask)
    {px pdx pd : Addr} {xb dxb db : List Byte}
    (hpx : word s.mem B (8 * sX) = px) (hxl : word s.mem B (8 * sXlen) = BitVec.ofNat 64 xb.length)
    (hpdx : word s.mem B (8 * sDX) = pdx) (hpd : word s.mem B (8 * sD) = pd)
    (hdl : word s.mem B (8 * sDlen) = BitVec.ofNat 64 db.length)
    (srcX : Src s B Z px xb) (srcDX : Src s B Z pdx dxb) (srcD : Src s B Z pd db)
    (hdxl : dxb.length = xb.length) (hx1 : 1 ≤ xb.length) (hxk : xb.length ≤ 8 * w)
    (hd1 : 1 ≤ db.length) (hdk : db.length ≤ 8 * w)
    (hev : (word s.mem B (8 * sEv)).toNat < 2 ^ 33)
    {sYlen Y L : Nat} (hsYl : sYlen < 32) (nYl : sYlen ≠ sMask)
    (hyl : word s.mem B (8 * sYlen) = BitVec.ofNat 64 L) (hyL : L ≤ 8 * w)
    (hy : Y < 2 ^ (64 * ((L + 7) / 8))) :
    WP isa (seqs (modChecks sX sXlen sDX sYlen)) t fun t' => KCtx s t' B Z w minv N ∧
      ∃ M R1 R2 : Nat, (0 < Spec.Rsa.os2ip xb → M = Spec.Rsa.os2ip xb - 1) ∧
        (2 ≤ Spec.Rsa.os2ip xb → Spec.Rsa.os2ip db < N → Spec.Rsa.os2ip xb * Y = N → R1 = (word s.mem B (8 * sEv)).toNat * Spec.Rsa.os2ip db % M) ∧
        (0 < Spec.Rsa.os2ip xb → Spec.Rsa.os2ip dxb < M → R2 = (word s.mem B (8 * sEv)).toNat * Spec.Rsa.os2ip dxb % M) ∧
        word t'.mem B (8 * sMask) =
          mask (b && decide (Spec.Rsa.os2ip dxb < M) && decide (R1 = 1) && decide (R2 = 1)) := by
  have hn := h.good.scr.nowrap
  have hZ := h.hZ
  have := h.w2
  simp only [modChecks, List.append_assoc]
  refine wsa (by simp [loadNum]) (by simp [decM]) (WP.mono (loadK h (j := aM) (by decide) (by decide)
    (by decide) hsX hsXl nX nXl hpx hxl srcX hx1 hxk) fun t₁ ⟨h₁, v₁, a₁⟩ => ?_)
  refine wsa (by simp [decM]) (by simp [loadNum]) (WP.mono (decK h₁) fun t₂ ⟨h₂, v₂, a₂⟩ => ?_)
  rw [v₁] at v₂
  -- `M`, from here on.
  refine wsa (by simp [loadNum]) (by simp [ltMask]) (WP.mono (loadK h₂ (j := aX) (by decide) (by decide)
    (by decide) hsDX hsXl nDX nXl hpdx (by rw [hdxl]; exact hxl) srcDX (by omega_arith) (by omega_arith))
    fun t₃ ⟨h₃, v₃, a₃⟩ => ?_)
  obtain M₃ : wv t₃.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := Arrays.wv_other a₃ (by decide) (by decide) hZ hn
  refine wsa (by simp [ltMask]) (by simp [loadNum]) (WP.mono (ltK h₃ (a := aX) (b := aM) (by decide) (by decide))
    fun t₄ ⟨h₄, m₄, o₄⟩ => ?_)
  rw [v₃, M₃, Arrays.mask_eq a₃ hn hZ, Arrays.mask_eq a₂ hn hZ, Arrays.mask_eq a₁ hn hZ, hm, mask_and'] at m₄
  obtain M₄ : wv t₄.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Outside.wv_arr o₄ (by decide) hZ hn (by omega_arith), M₃]
  refine wsa (by simp [loadNum]) (by simp [mulEWide]) (WP.mono (loadK h₄ (j := aX) (by decide) (by decide)
    (by decide) (show sD < 32 by decide) (show sDlen < 32 by decide) (by decide) (by decide) hpd hdl srcD hd1 hdk)
    fun t₅ ⟨h₅, v₅, a₅⟩ => ?_)
  obtain M₅ : wv t₅.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Arrays.wv_other a₅ (by decide) (by decide) hZ hn, M₄]
  refine wsa (by simp [mulEWide]) (by simp [Impl.Rsa.X86_64.CheckCrtKey.reduceTop]) (WP.mono (mulEWideK h₅) fun t₆ ⟨h₆, v₆, a₆⟩ => ?_)
  obtain M₆ : wv t₆.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Arrays.wv_other a₆ (by decide) (by decide) hZ hn, M₅]
  refine wsa (by simp [Impl.Rsa.X86_64.CheckCrtKey.reduceTop]) (by simp [eqOne])
    (WP.mono (reduceTopK h₆ (sl := sXlen) (top := topD sYlen) (L := xb.length)
      (c := (L + 7) / 8 + 1) (Nx := 2 * w + 4) hsXl nXl hxl hx1 hxk
      (fun t' hg hh => topD_ok hg hZ hsYl
        (by rw [hh _ hsYl, h₆.hdr _ hsYl nYl]; exact hyl) (by omega_arith))
      (by omega_arith) (by omega_arith) (by omega_arith)) fun t₇ ⟨h₇, v₇, a₇⟩ => ?_)
  rw [M₆, v₆, v₅] at v₇
  obtain M₇ : wv t₇.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Arrays.wv_other a₇ (by decide) (by decide) hZ hn, M₆]
  refine wsa (by simp [eqOne]) (by simp [loadNum]) (WP.mono (eqOneK h₇) fun t₈ ⟨h₈, m₈, o₈⟩ => ?_)
  rw [Arrays.mask_eq a₇ hn hZ, Arrays.mask_eq a₆ hn hZ, Arrays.mask_eq a₅ hn hZ, m₄, mask_and'] at m₈
  obtain M₈ : wv t₈.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Outside.wv_arr o₈ (by decide) hZ hn (by omega_arith), M₇]
  refine wsa (by simp [loadNum]) (by simp [mulE]) (WP.mono (loadK h₈ (j := aX) (by decide) (by decide)
    (by decide) hsDX hsXl nDX nXl hpdx (by rw [hdxl]; exact hxl) srcDX (by omega_arith) (by omega_arith))
    fun t₉ ⟨h₉, v₉, a₉⟩ => ?_)
  obtain M₉ : wv t₉.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Arrays.wv_other a₉ (by decide) (by decide) hZ hn, M₈]
  refine wsa (by simp [mulE]) (by simp [Impl.Rsa.X86_64.CheckCrtKey.reduceTop]) (WP.mono (mulEK h₉) fun t₁₀ ⟨h₁₀, v₁₀, a₁₀⟩ => ?_)
  obtain M₁₀ : wv t₁₀.mem B (slot w aM) w = wv t₂.mem B (slot w aM) w := by
    rw [Arrays.wv_other a₁₀ (by decide) (by decide) hZ hn, M₉]
  refine wsa (by simp [Impl.Rsa.X86_64.CheckCrtKey.reduceTop]) (by simp [eqOne])
    (WP.mono (reduceTopK h₁₀ (sl := sXlen) (top := Impl.Rsa.X86_64.CheckCrtKey.topE)
      (L := xb.length) (c := 1) (Nx := w + 2) hsXl nXl hxl hx1 hxk
      (fun t' _ _ => topE_ok t') (Nat.le_refl _) (by omega_arith) (by omega_arith)) fun t₁₁ ⟨h₁₁, v₁₁, a₁₁⟩ => ?_)
  rw [M₁₀, v₁₀, v₉] at v₁₁
  refine WP.mono (eqOneK h₁₁) fun t₁₂ ⟨h₁₂, m₁₂, _⟩ => ⟨h₁₂, wv t₂.mem B (slot w aM) w, wv t₇.mem B (slot w aR) w,
    wv t₁₁.mem B (slot w aR) w, fun hx => by have := v₂ hx; omega_arith, ?_, ?_, ?_⟩
  · intro hx hd hpq
    obtain eM := v₂ (by omega_arith)
    obtain hM : wv t₂.mem B (slot w aM) w < 2 ^ (64 * ((xb.length + 7) / 8)) := by
      have := Proof.Rsa.lt_of_os2ip xb
      have := pow_len_le xb.length
      omega_arith
    refine v₇ hM (by omega_arith) (top_lt' ?_)
    rw [show (L + 7) / 8 + 1 + (2 * w + 4 - ((L + 7) / 8 + 1)) = 2 * w + 4 by omega_arith, v₆, v₅]
    rw [show wv t₂.mem B (slot w aM) w = Spec.Rsa.os2ip xb - 1 by omega_arith]
    exact fullExp_bound hev hx (by rw [hpq]; exact hd) hy
  · intro hx hlt
    obtain eM := v₂ hx
    obtain hM : wv t₂.mem B (slot w aM) w < 2 ^ (64 * ((xb.length + 7) / 8)) := by
      have := Proof.Rsa.lt_of_os2ip xb
      have := pow_len_le xb.length
      omega_arith
    refine v₁₁ hM (by omega_arith) (top_lt ?_)
    rw [show 1 + (w + 2 - 1) = w + 2 by omega_arith, v₁₀, v₉]
    calc (word s.mem B (8 * sEv)).toNat * Spec.Rsa.os2ip dxb
        ≤ (word s.mem B (8 * sEv)).toNat * wv t₂.mem B (slot w aM) w := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
      _ < 2 ^ (64 * 1) * wv t₂.mem B (slot w aM) w :=
          Nat.mul_lt_mul_of_pos_right (by omega_arith) (by omega_arith)
  · rw [m₁₂, Arrays.mask_eq a₁₁ hn hZ, Arrays.mask_eq a₁₀ hn hZ, Arrays.mask_eq a₉ hn hZ, m₈, mask_and']

end VG.Proof.Rsa.X86_64.Key

end

end


/-!
# `vg_rsa_check_key` on x86-64: the checks

`main`, from the header `entry` leaves, for a valid modulus and exponent:
the workspace (`setupK_ok`), then each check, and'ed into `sMask`; it
returns `keyValid` as 1 or 0 (`main_ok`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.Key

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Rsa.X86_64.CheckKey
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64.Public (aN aX aAcc aTmp aOne sMask sN sK exit)

/-- What `main` starts from: the header `entry` leaves, `e`'s value in
`sEv`, and the byte strings outside the working space. -/
structure MainPre (s : State) (B : Addr) (Z k : Nat) (np pd pp pq pdp pdq pqi : Addr)
    (nb db pb qb dpb dqb qib : List Byte) (ev : Nat) : Prop where
  scr : Scr s B Z
  rdi : s.gpr .rdi = B
  zk : 128 * k ≤ Z
  k1 : 64 ≤ k
  k2 : k ≤ 1024
  nl : nb.length = k
  dl1 : 1 ≤ db.length
  dl2 : db.length ≤ k
  pl1 : 1 ≤ pb.length
  pl2 : pb.length < k
  ql1 : 1 ≤ qb.length
  ql2 : qb.length < k
  dpl : dpb.length = pb.length
  qil : qib.length = pb.length
  dql : dqb.length = qb.length
  hK : word s.mem B (8 * sK) = BitVec.ofNat 64 k
  hN : word s.mem B (8 * sN) = np
  hD : word s.mem B (8 * sD) = pd
  hDl : word s.mem B (8 * sDlen) = BitVec.ofNat 64 db.length
  hP : word s.mem B (8 * sP) = pp
  hPl : word s.mem B (8 * sPlen) = BitVec.ofNat 64 pb.length
  hQ : word s.mem B (8 * sQ) = pq
  hQl : word s.mem B (8 * sQlen) = BitVec.ofNat 64 qb.length
  hDP : word s.mem B (8 * sDP) = pdp
  hDQ : word s.mem B (8 * sDQ) = pdq
  hQI : word s.mem B (8 * sQI) = pqi
  hEv : (word s.mem B (8 * sEv)).toNat = ev
  srN : Src s B Z np nb
  srD : Src s B Z pd db
  srP : Src s B Z pp pb
  srQ : Src s B Z pq qb
  srDP : Src s B Z pdp dpb
  srDQ : Src s B Z pdq dqb
  srQI : Src s B Z pqi qib
  mv : Spec.Rsa.modulusValid (Spec.Rsa.os2ip nb) k = true

/-- The header slots `main`'s setup writes: `w`, the arrays' bases and
`sMask`. -/
def setupSlot (i : Nat) : Bool := i == sW || (8 ≤ i && i < 16) || i == sMask || i == Impl.Rsa.X86_64.Keys.sStride

theorem setupSlot_false : ∀ i < 32, setupSlot i = false → i ≠ 6 ∧ (i < 8 ∨ 16 ≤ i) ∧ i ≠ 22 ∧ i ≠ 28 := by
  decide

theorem stride_bv (w : Nat) :
    BitVec.ofNat 64 w + 2#64 + (BitVec.ofNat 64 w + 2#64) + (BitVec.ofNat 64 w + 2#64 + (BitVec.ofNat 64 w + 2#64)) +
      (BitVec.ofNat 64 w + 2#64 + (BitVec.ofNat 64 w + 2#64) + (BitVec.ofNat 64 w + 2#64 + (BitVec.ofNat 64 w + 2#64))) =
      BitVec.ofNat 64 (8 * (w + 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_arith

/-- The setup: `w`, the bases, `n`, the number 1 and `sMask` all ones. -/
theorem setupK_ok {s : State} {B : Addr} {Z k : Nat} {np pd pp pq pdp pdq pqi : Addr}
    {nb db pb qb dpb dqb qib : List Byte} {ev : Nat}
    (hp : MainPre s B Z k np pd pp pq pdp pdq pqi nb db pb qb dpb dqb qib ev) :
    WP isa (seqs [.block VG.Impl.Rsa.X86_64.head, loadBE, .block [.mov32 .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx)], setWord aOne .rcx,
        .block maskInit]) s fun t =>
      ∃ minv, KCtx t t B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb) ∧ word t.mem B (8 * sMask) = mask true ∧
        word t.mem B (8 * Impl.Rsa.X86_64.Keys.sStride) = BitVec.ofNat 64 (8 * ((k + 7) / 8 + 2)) ∧
        (∀ i < 32, setupSlot i = false → word t.mem B (8 * i) = word s.mem B (8 * i)) ∧
        InScr B Z s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Keep mmRegs s t := by
  have hs := hp.scr
  have hn := hs.nowrap
  have := hp.k1
  have := hp.k2
  obtain hZ : slot ((k + 7) / 8) 8 ≤ Z := by have := hp.zk; unfold slot hdrBytes; omega_arith
  obtain h8 := hdr_lt_slot ((k + 7) / 8) 0 (show 31 < 32 by decide)
  obtain h0 := slot_le (w := (k + 7) / 8) (show 0 < 8 by decide)
  have eW : sW = 6 := rfl
  have eA : sArr 0 = 8 := rfl
  have eM : sMask = 22 := rfl
  have eI : sMinv = 7 := rfl
  obtain hsl : ∀ r ∈ [(8 * sW, 8), (8 * sArr 0, 64)], r.1 + r.2 ≤ Z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simp only [eW, eA] <;> omega_arith
  obtain hfw : ∀ i, i ≠ 6 → (i < 8 ∨ 16 ≤ i) → ∀ r ∈ [(8 * sW, 8), (8 * sArr 0, 64)],
      8 * i + 8 ≤ r.1 ∨ r.1 + r.2 ≤ 8 * i := by
    intro i h6 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simp only [eW, eA] <;> omega_arith
  refine WP.seq (WP.mono (setupHead_ok hs hp.rdi hZ (by omega_arith) hp.hK hp.hN)
    fun t₁ ⟨h12, hcx, hsi, hbx, hW₁, hb₁, hf₁, k₁⟩ => ?_)
  obtain hs₁ := hs.congr k₁.2.2
  obtain in₁ : InScr B Z s.mem t₁.mem := InScr.of_frm hf₁ hsl
  refine WP.seq (WP.mono (loadArr_ok hs₁ (j := aN) (by decide) hZ (hp.srN.congrK in₁ k₁) hp.nl (by omega_arith)
    (by omega_arith) hsi hcx hbx) fun t₂ ⟨hv₂, ha₂, k₂⟩ => ?_)
  obtain hs₂ := hs₁.congr k₂.2.2
  obtain hdi₂ : t₂.gpr .rdi = B := (k₂.gpr (by decide)).trans ((k₁.gpr (by decide)).trans hp.rdi)
  refine WP.seq (WP.mono (WP.keep [.rdx, .rcx] (Q := fun t => t.gpr .rdx = 1 ∧
      t.gpr .rcx = BitVec.ofNat 64 0 ∧ t.mem = t₂.mem) (by xrun []) rfl)
    fun t₃ ⟨⟨hdx₃, hcx₃, hm₃⟩, k₃⟩ => ?_)
  obtain hH : Hdr t₃.mem B ((k + 7) / 8) (word s.mem B (8 * sMinv)) :=
    ⟨by rw [hm₃, ha₂.hslot (by decide)]; exact hW₁,
      by rw [hm₃, ha₂.hslot (by decide), hf₁.word_eq (hfw sMinv (by decide) (by decide)) (by omega_arith)],
      fun j hj => by rw [hm₃, ha₂.hslot (by unfold sArr; omega_arith)]; exact hb₁ j hj⟩
  obtain hs₃ := hs₂.congr k₃.2.2
  obtain h12₃ : t₃.gpr .r12 = BitVec.ofNat 64 ((k + 7) / 8) :=
    (k₃.gpr (by decide)).trans ((k₂.gpr (by decide)).trans h12)
  obtain hdi₃ : t₃.gpr .rdi = B := (k₃.gpr (by decide)).trans hdi₂
  refine WP.seq (WP.mono (setWord_ok hs₃ hdi₃ hH hZ h12₃ (by omega_arith) (by omega_arith) (o := aOne) (by decide)
    (ri := .rcx) (by decide) (i := 0) (by omega_arith) hcx₃) fun t₄ ⟨hone, ho₄, k₄⟩ => ?_)
  obtain hs₄ := hs₃.congr k₄.2.2
  obtain hdi₄ : t₄.gpr .rdi = B := (k₄.gpr (by decide)).trans hdi₃
  obtain ha₄ : Arrays B ((k + 7) / 8) [aOne] t₃.mem t₄.mem :=
    Arrays.of_outside (List.mem_singleton_self _) ho₄ (Nat.le_refl _) (Nat.le_refl _)
  obtain hW₄ : word t₄.mem B (8 * sW) = BitVec.ofNat 64 ((k + 7) / 8) := (ha₄.hdr hH).hw
  have eS : Impl.Rsa.X86_64.Keys.sStride = 28 := rfl
  rw [show maskInit = strideInit ++ maskSet from rfl]
  refine WP.block_append_iff.mpr (WP.mono (WP.keep [.rax] (Q := fun t => t.mem =
      t₄.mem.writeW (off B (8 * Impl.Rsa.X86_64.Keys.sStride)) (BitVec.ofNat 64 (8 * ((k + 7) / 8 + 2)))) (by
    xrun [strideInit, State.ea, hdr, hdi₄, hdrOff, hs₄.ld (d := 8 * sW) (by omega_arith), hW₄,
      hs₄.st (d := 8 * Impl.Rsa.X86_64.Keys.sStride) (by rw [eS]; omega_arith)]
    exact congrArg _ (stride_bv _)) rfl) fun t₅ ⟨hm₅, k₅'⟩ => ?_)
  obtain hs₅ := hs₄.congr k₅'.2.2
  obtain hdi₅ : t₅.gpr .rdi = B := (k₅'.gpr (by decide)).trans hdi₄
  refine WP.mono (WP.keep [.rax] (Q := fun t => t.mem = t₅.mem.writeW (off B (8 * sMask)) (mask true)) (by
    xrun [maskSet, State.ea, hdr, hdi₅, hdrOff, hs₅.st (d := 8 * sMask) (by omega_arith)]
    exact congrArg _ (by decide)) rfl) fun t ⟨hm, k₅⟩ => ?_
  obtain hn' : B.toNat + slot ((k + 7) / 8) 8 ≤ 2 ^ 64 := by omega_arith
  obtain hoS : Outside B (8 * Impl.Rsa.X86_64.Keys.sStride) 8 t₄.mem t₅.mem := by
    rw [hm₅]; exact writeW_outside _ B _ (by rw [eS]; omega_arith)
  obtain ho₅ : Outside B (8 * sMask) 8 t₅.mem t.mem := by rw [hm]; exact writeW_outside _ B _ (by omega_arith)
  obtain kk : Keep mmRegs s t := (((((k₁.trans k₂).trans k₃).trans k₄).trans k₅').trans k₅).mono (by decide)
  obtain hSl : ∀ j < 8, ∀ k' ≤ (k + 7) / 8 + 2, wv t₅.mem B (slot ((k + 7) / 8) j) k' = wv t₄.mem B (slot ((k + 7) / 8) j) k' :=
    fun j hj k' hk' => hoS.wv (Or.inr (by have := hdr_lt_slot ((k + 7) / 8) j (show 28 < 32 by decide); rw [eS]; omega_arith))
      (by have := slot_le (w := (k + 7) / 8) hj; omega_arith)
  obtain hH₅ : Hdr t.mem B ((k + 7) / 8) (word s.mem B (8 * sMinv)) := by
    rw [hm, hm₅]
    exact Hdr.store (Hdr.store (ha₄.hdr hH) (i := Impl.Rsa.X86_64.Keys.sStride) (by decide) (by decide) _)
      (i := sMask) (by decide) (by decide) _
  refine ⟨word s.mem B (8 * sMinv), ⟨⟨hs₅.congr k₅.2.2, (k₅.gpr (by decide)).trans hdi₅, hH₅⟩,
    hZ, by omega_arith, by omega_arith, fun _ _ _ => rfl, InScr.refl _ _ _, rfl, rfl, ?_, ?_, Keep.refl _ _⟩,
    by rw [hm, word_writeW_self],
    by rw [hm, hdrStore_hdr _ _ _ (by decide) (by decide) (by decide), hm₅, word_writeW_self],
    fun i hi hsi => ?_,
    ((((in₁.trans (InScr.of_arrays ha₂ hZ (by decide))).trans (by rw [hm₃]; exact InScr.refl _ _ _)).trans
      (InScr.of_arrays ha₄ hZ (by decide))).trans (InScr.of_outside hoS (by rw [eS]; omega_arith))).trans
      (InScr.of_outside ho₅ (by omega_arith)),
    kk.2.1, kk.2.2, kk⟩
  · rw [Outside.wv_arr ho₅ (by decide) hZ hn (by omega_arith), hSl _ (by decide) _ (by omega_arith),
      ha₄.wv_of_not_mem (by decide) (by decide) hn', hm₃]
    exact hv₂
  · rw [Outside.wv_arr ho₅ (by decide) hZ hn (by omega_arith), hSl _ (by decide) _ (by omega_arith), hone, hdx₃]; rfl
  · obtain ⟨h6, hr, h22, h28⟩ := setupSlot_false i hi hsi
    rw [hm, hdrStore_hdr _ _ _ (by decide) hi (by rw [eM]; omega_arith), hm₅,
      hdrStore_hdr _ _ _ (by decide) hi (by rw [eS]; omega_arith), ha₄.hslot hi, hm₃, ha₂.hslot hi,
      hf₁.word_eq (hfw i h6 hr) (by omega_arith)]

/-- The result: `sMask`'s low bit, and the saved registers restored. -/
theorem outK_ok {t : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hg : Good t B Z w minv)
    (hZ : slot w 8 ≤ Z) {c : Bool} (hM : word t.mem B (8 * sMask) = mask c) :
    WP isa (.block (([.mov .rax (.mem (hdr sMask)), .alu .and .rax (.imm 1)] : List Instr) ++ exit)) t
      fun t' => t'.gpr .rax = BitVec.ofNat 64 c.toNat ∧
        (∀ i < 6, t'.gpr (saved.getD i .rax) = word t.mem B (8 * i)) ∧ t'.mem = t.mem ∧ Keep mmRegs t t' := by
  have hn := hg.scr.nowrap
  obtain hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off B (8 * i)) 8 := fun i hi =>
    hg.scr.ld (by have := hdr_lt_slot w 8 hi; omega_arith)
  rw [exit_eq]
  refine WP.mono (WP.keep [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] (Q := fun t' =>
      t'.gpr .rax = BitVec.ofNat 64 c.toNat ∧ t'.gpr .rbx = word t.mem B (8 * 0) ∧
      t'.gpr .rbp = word t.mem B (8 * 1) ∧ t'.gpr .r12 = word t.mem B (8 * 2) ∧
      t'.gpr .r13 = word t.mem B (8 * 3) ∧ t'.gpr .r14 = word t.mem B (8 * 4) ∧
      t'.gpr .r15 = word t.mem B (8 * 5) ∧ t'.mem = t.mem) (by
    simp only [List.cons_append, List.nil_append]
    xrun [State.ea, hdr, hg.rdi, hdrOff, hl sMask (by decide), hM, mask_and1,
      hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), hl 4 (by decide),
      hl 5 (by decide)]) rfl)
    fun t' ⟨⟨hax, h0, h1, h2, h3, h4, h5, hm⟩, k⟩ => ⟨hax, ?_, hm, k.mono (by decide)⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega_arith) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem main_eq : main = seqs (([.block VG.Impl.Rsa.X86_64.head, loadBE,
    .block [.mov32 .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx)], setWord aOne .rcx, .block maskInit] : List (Prog isa)) ++
    ((loadNum aX sD sDlen ++ ltMask aX aN) ++
    ((loadNum aX sP sPlen ++ loadNum aR sQ sQlen ++ mulPQ ++ VG.Impl.Rsa.X86_64.Crt.eqCheck) ++
    ([.seq (.block guard) (.ite .e (seqs wordChecks) (seqs bitChecks)),
      .block (([.mov .rax (.mem (hdr sMask)), .alu .and .rax (.imm 1)] : List Instr) ++ exit)] : List (Prog isa))))) := by
  simp only [main, List.append_assoc]

/-- The checks after `p q = n`, with bit-serial remainders: `keyValid`
from the mask so far. -/
theorem bitChecks_ok {s t : State} {B : Addr} {Z k : Nat} {np pd pp pq pdp pdq pqi : Addr}
    {nb db pb qb dpb dqb qib : List Byte} {ev : Nat}
    (hp : MainPre s B Z k np pd pp pq pdp pdq pqi nb db pb qb dpb dqb qib ev)
    (he : Spec.Rsa.exponentValid ev = true) {t₀ : State} {minv : BitVec 64}
    (hw : ∀ i < 32, setupSlot i = false → word t₀.mem B (8 * i) = word s.mem B (8 * i))
    (sr : ∀ {p : Addr} {bs : List Byte}, Src s B Z p bs → Src t₀ B Z p bs)
    (hE : (word t₀.mem B (8 * sEv)).toNat = ev)
    (h₂ : KCtx t₀ t B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb))
    (m₂ : word t.mem B (8 * sMask) = mask (true && decide (Spec.Rsa.os2ip db < Spec.Rsa.os2ip nb) &&
      decide (Spec.Rsa.os2ip pb * Spec.Rsa.os2ip qb = Spec.Rsa.os2ip nb))) :
    WP isa (seqs bitChecks) t fun t' => KCtx t₀ t' B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb) ∧
      word t'.mem B (8 * sMask) = mask (Spec.Rsa.keyValid k (Spec.Rsa.os2ip nb) ev (Spec.Rsa.os2ip db)
        (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) (Spec.Rsa.os2ip dpb) (Spec.Rsa.os2ip dqb) (Spec.Rsa.os2ip qib)) := by
  have := hp.k1
  have := hp.k2
  have := hp.pl2
  have := hp.ql2
  have := hp.dl2
  obtain hk8 : k ≤ 8 * ((k + 7) / 8) := by omega_arith
  unfold bitChecks
  simp only [List.append_assoc]
  refine wsa (by simp [modChecks, loadNum]) (by simp [modChecks, loadNum]) (WP.mono (modChecks_ok h₂ m₂
    (sX := sP) (sXlen := sPlen) (sDX := sDP) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hw sP (by decide) (by decide)]; exact hp.hP) (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl)
    (by rw [hw sDP (by decide) (by decide)]; exact hp.hDP) (by rw [hw sD (by decide) (by decide)]; exact hp.hD)
    (by rw [hw sDlen (by decide) (by decide)]; exact hp.hDl) (sr hp.srP) (sr hp.srDP) (sr hp.srD) hp.dpl hp.pl1
    (by omega_arith) hp.dl1 (by omega_arith) (by rw [hE]; simp only [Spec.Rsa.exponentValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he; exact he.2)
    (Y := Spec.Rsa.os2ip qb) (sYlen := sQlen) (by decide) (by decide)
    (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl) (by omega_arith)
    (Nat.lt_of_lt_of_le (lt_of_os2ip qb) (pow_len_le qb.length))) fun t₃ ⟨h₃, Mp, Rp1, Rp2, eMp, eR1, eR2, m₃⟩ => ?_)
  refine wsa (by simp [modChecks, loadNum]) (by simp [loadNum]) (WP.mono (modChecks_ok h₃ m₃
    (sX := sQ) (sXlen := sQlen) (sDX := sDQ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hw sQ (by decide) (by decide)]; exact hp.hQ) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (by rw [hw sDQ (by decide) (by decide)]; exact hp.hDQ) (by rw [hw sD (by decide) (by decide)]; exact hp.hD)
    (by rw [hw sDlen (by decide) (by decide)]; exact hp.hDl) (sr hp.srQ) (sr hp.srDQ) (sr hp.srD) hp.dql hp.ql1
    (by omega_arith) hp.dl1 (by omega_arith) (by rw [hE]; simp only [Spec.Rsa.exponentValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he; exact he.2)
    (Y := Spec.Rsa.os2ip pb) (sYlen := sPlen) (by decide) (by decide)
    (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl) (by omega_arith)
    (Nat.lt_of_lt_of_le (lt_of_os2ip pb) (pow_len_le pb.length))) fun t₄ ⟨h₄, Mq, Rq1, Rq2, eMq, eQ1, eQ2, m₄⟩ => ?_)
  refine WP.mono (crtQInv_ok h₄ m₄
    (by rw [hw sP (by decide) (by decide)]; exact hp.hP) (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl)
    (by rw [hw sQ (by decide) (by decide)]; exact hp.hQ) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (by rw [hw sQI (by decide) (by decide)]; exact hp.hQI) (sr hp.srP) (sr hp.srQ) (sr hp.srQI) hp.qil
    hp.pl1 (by omega_arith) hp.ql1 (by omega_arith)) fun t₅ ⟨h₅, Rpq, eR, m₅⟩ => ⟨h₅, ?_⟩
  rw [hE] at eR1 eR2 eQ1 eQ2
  rw [m₅, keyValid_bounded_parts hp.mv he
    (Nat.lt_of_lt_of_le (lt_of_os2ip pb) (Nat.pow_le_pow_right (by decide) (by omega_arith)))
    (Nat.lt_of_lt_of_le (lt_of_os2ip qb) (Nat.pow_le_pow_right (by decide) (by omega_arith)))
    eMp eMq eR1 eR2 eQ1 eQ2 eR]
  rfl

/-- The checks after `p q = n`, with word-level remainders, under the
guard: `keyValid` from the mask so far. -/
theorem wordChecks_ok {s t : State} {B : Addr} {Z k : Nat} {np pd pp pq pdp pdq pqi : Addr}
    {nb db pb qb dpb dqb qib : List Byte} {ev : Nat}
    (hp : MainPre s B Z k np pd pp pq pdp pdq pqi nb db pb qb dpb dqb qib ev)
    (he : Spec.Rsa.exponentValid ev = true) {t₀ : State} {minv : BitVec 64}
    (hw : ∀ i < 32, setupSlot i = false → word t₀.mem B (8 * i) = word s.mem B (8 * i))
    (sr : ∀ {p : Addr} {bs : List Byte}, Src s B Z p bs → Src t₀ B Z p bs)
    (hE : (word t₀.mem B (8 * sEv)).toNat = ev) (r : WRoom t₀ B Z ((k + 7) / 8))
    (hg : WordDivide.guardVal ((k + 7) / 8) k pb.length qb.length (nb[0]'(by have := hp.nl; have := hp.k1; omega_arith)) = 0)
    (h₂ : KCtx t₀ t B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb))
    (m₂ : word t.mem B (8 * sMask) = mask (true && decide (Spec.Rsa.os2ip db < Spec.Rsa.os2ip nb) &&
      decide (Spec.Rsa.os2ip pb * Spec.Rsa.os2ip qb = Spec.Rsa.os2ip nb))) :
    WP isa (seqs wordChecks) t fun t' => KCtx t₀ t' B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb) ∧
      word t'.mem B (8 * sMask) = mask (Spec.Rsa.keyValid k (Spec.Rsa.os2ip nb) ev (Spec.Rsa.os2ip db)
        (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) (Spec.Rsa.os2ip dpb) (Spec.Rsa.os2ip dqb) (Spec.Rsa.os2ip qib)) := by
  have := hp.k1
  have := hp.k2
  have := hp.pl2
  have := hp.ql2
  have := hp.dl2
  obtain hk8 : k ≤ 8 * ((k + 7) / 8) := by omega_arith
  obtain hev : (word t₀.mem B (8 * sEv)).toNat < 2 ^ 33 := by
    rw [hE]; simp only [Spec.Rsa.exponentValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he; exact he.2
  obtain ⟨hw2g, hwkg, hpk, hpq, -⟩ := WordDivide.guard_zero (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) hg
  unfold wordChecks
  simp only [List.append_assoc]
  refine wsa (by simp [wordMod, loadNum]) (by simp [wordMod, loadNum]) (WP.mono (wordModK h₂ r m₂
    (sX := sP) (sXlen := sPlen) (sDX := sDP) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hw sP (by decide) (by decide)]; exact hp.hP) (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl)
    (by rw [hw sDP (by decide) (by decide)]; exact hp.hDP) (by rw [hw sD (by decide) (by decide)]; exact hp.hD)
    (by rw [hw sDlen (by decide) (by decide)]; exact hp.hDl) (sr hp.srP) (sr hp.srDP) (sr hp.srD) hp.dpl hp.pl1
    (by omega_arith) hp.dl1 (by omega_arith) hev) fun t₃ ⟨h₃, Mp, Yp, Rp2, eMp, eY1, eR2, m₃⟩ => ?_)
  refine wsa (by simp [wordMod, loadNum]) (by simp [wordQInv, loadNum]) (WP.mono (wordModK h₃ r m₃
    (sX := sQ) (sXlen := sQlen) (sDX := sDQ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hw sQ (by decide) (by decide)]; exact hp.hQ) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (by rw [hw sDQ (by decide) (by decide)]; exact hp.hDQ) (by rw [hw sD (by decide) (by decide)]; exact hp.hD)
    (by rw [hw sDlen (by decide) (by decide)]; exact hp.hDl) (sr hp.srQ) (sr hp.srDQ) (sr hp.srD) hp.dql hp.ql1
    (by omega_arith) hp.dl1 (by omega_arith) hev) fun t₄ ⟨h₄, Mq, Yq, Rq2, eMq, eY2, eQ2, m₄⟩ => ?_)
  refine WP.mono (wordQInvK h₄ r m₄
    (by rw [hw sP (by decide) (by decide)]; exact hp.hP) (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl)
    (by rw [hw sQ (by decide) (by decide)]; exact hp.hQ) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (by rw [hw sQI (by decide) (by decide)]; exact hp.hQI) (sr hp.srP) (sr hp.srQ) (sr hp.srQI) hp.qil
    hp.pl1 (by omega_arith) hp.ql1 (by omega_arith)) fun t₅ ⟨h₅, R, eR, m₅⟩ => ⟨h₅, ?_⟩
  rw [hE] at eR2 eQ2
  rw [m₅, keyValid_word (b := 64 * ((k + 7) / 8 / 2)) hp.mv he
    (Nat.lt_of_lt_of_le (lt_of_os2ip pb) (Nat.pow_le_pow_right (by decide) (by omega_arith)))
    (Nat.lt_of_lt_of_le (lt_of_os2ip qb) (Nat.pow_le_pow_right (by decide) (by omega_arith)))
    eMp eMq (factors_guard hp.nl (by omega_arith) (by omega_arith) rfl hp.pl2 hp.ql2 hg) eY1 eY2 eR2 eQ2
    eR]

/-- `main`: `keyValid` returned as 1 or 0, and the saved registers
restored. -/
theorem main_ok {s : State} {B : Addr} {Z k : Nat} {np pd pp pq pdp pdq pqi : Addr}
    {nb db pb qb dpb dqb qib : List Byte} {ev : Nat}
    (hp : MainPre s B Z k np pd pp pq pdp pdq pqi nb db pb qb dpb dqb qib ev)
    (he : Spec.Rsa.exponentValid ev = true) :
    WP isa main s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (Spec.Rsa.keyValid k (Spec.Rsa.os2ip nb) ev (Spec.Rsa.os2ip db)
        (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) (Spec.Rsa.os2ip dpb) (Spec.Rsa.os2ip dqb)
        (Spec.Rsa.os2ip qib)).toNat ∧
      (∀ i < 6, t.gpr (saved.getD i .rax) = word s.mem B (8 * i)) ∧
      InScr B Z s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Keep mmRegs s t := by
  have := hp.k1
  have := hp.k2
  have := hp.pl2
  have := hp.ql2
  have := hp.dl2
  obtain hk8 : k ≤ 8 * ((k + 7) / 8) := by omega_arith
  rw [main_eq]
  refine wsa (by simp) (by simp [loadNum]) (WP.mono (setupK_ok hp)
    fun t₀ ⟨minv, h₀, m₀, hS₀, hw, in₀, rd₀, wr₀, k₀⟩ => ?_)
  obtain sr : ∀ {p : Addr} {bs : List Byte}, Src s B Z p bs → Src t₀ B Z p bs := fun h => h.congr in₀ rd₀ wr₀
  obtain hE : (word t₀.mem B (8 * sEv)).toNat = ev := by rw [hw sEv (by decide) (by decide)]; exact hp.hEv
  obtain r : WRoom t₀ B Z ((k + 7) / 8) :=
    ⟨hS₀, by have := hp.zk; simp only [slot, hdrBytes]; omega_arith, by omega_arith, by omega_arith⟩
  refine wsa (by simp [loadNum]) (by simp [loadNum]) (WP.mono (dLtN_ok h₀ m₀
    (by rw [hw sD (by decide) (by decide)]; exact hp.hD) (by rw [hw sDlen (by decide) (by decide)]; exact hp.hDl)
    (sr hp.srD) hp.dl1 (by omega_arith)) fun t₁ ⟨h₁, m₁⟩ => ?_)
  refine wsa (by simp [loadNum]) (by simp) (WP.mono (pqN_ok h₁ m₁
    (by rw [hw sP (by decide) (by decide)]; exact hp.hP) (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl)
    (by rw [hw sQ (by decide) (by decide)]; exact hp.hQ) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (sr hp.srP) (sr hp.srQ) hp.pl1 (by omega_arith) hp.ql1 (by omega_arith)) fun t₂ ⟨h₂, m₂⟩ => ?_)
  obtain hnl : 0 < nb.length := by rw [hp.nl]; omega_arith
  refine WP.seq (WP.seq (WP.mono (guardK h₂ (k := k) (pl := pb.length) (ql := qb.length)
    (by rw [hw _ (by decide) (by decide)]; exact hp.hK) (by rw [hw _ (by decide) (by decide)]; exact hp.hN)
    (by rw [hw sPlen (by decide) (by decide)]; exact hp.hPl) (by rw [hw sQlen (by decide) (by decide)]; exact hp.hQl)
    (sr hp.srN) hnl) fun t₃ ⟨h₃, mm₃, hz₃⟩ => ?_))
  rw [← mm₃] at m₂
  refine WP.mono (Q := fun (t : State) => KCtx t₀ t B Z ((k + 7) / 8) minv (Spec.Rsa.os2ip nb) ∧
      word t.mem B (8 * sMask) = mask (Spec.Rsa.keyValid k (Spec.Rsa.os2ip nb) ev (Spec.Rsa.os2ip db)
        (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) (Spec.Rsa.os2ip dpb) (Spec.Rsa.os2ip dqb) (Spec.Rsa.os2ip qib)))
    (WP.ite (WordDivide.guardVal ((k + 7) / 8) k pb.length qb.length (nb[0]'hnl) == 0) (by simp only [eval, hz₃]) (fun hb => wordChecks_ok hp he hw sr hE r
      (by simpa only [beq_iff_eq] using hb) h₃ m₂) (fun _ => bitChecks_ok hp he hw sr hE h₃ m₂))
    fun t₅ ⟨h₅, m₅⟩ => ?_
  refine WP.mono (outK_ok h₅.good h₅.hZ m₅) fun t ⟨hax, hsv, hm, kk⟩ =>
    ⟨hax, fun i hi => ?_, ?_, kk.2.1.trans (h₅.rd.trans rd₀), kk.2.2.trans (h₅.wr.trans wr₀),
      ((k₀.trans h₅.keep).trans kk).mono (by decide)⟩
  · rw [hsv i hi, h₅.hdr i (by omega_arith) (by unfold sMask sFn; omega_arith)]
    exact hw i (by omega_arith) (by revert hi; revert i; decide)
  · rw [hm]; exact in₀.trans h₅.ins

end VG.Proof.Rsa.X86_64.Key
