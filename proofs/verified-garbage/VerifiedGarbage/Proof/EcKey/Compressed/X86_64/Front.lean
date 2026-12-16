module

import VerifiedGarbage.Proof.EcKey.Validate.X86_64.Front
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdh.X86_64.Peer
import VerifiedGarbage.Proof.Ecdsa.X86_64.Scalar
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.EcKey.Compressed.X86_64
public import VerifiedGarbage.Proof.Ecdh.X86_64.Validate
public import VerifiedGarbage.Proof.Ecdh.X86_64.Check
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.X25519.X86_64.Step
public import VerifiedGarbage.Proof.Weierstrass.CheckPointContract
public import VerifiedGarbage.Proof.Weierstrass.InverseContract
public import VerifiedGarbage.Proof.Weierstrass.MulContract

/-! ### `EcKey.Compressed.X86_64.Setup`, which this module and modules that import it used -/

section

/-! # Compressed-point conversion: reuse the existing setup and checks -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

/-- The arguments after pointing signature setup at the public coordinate. -/
theorem args_ok (s : State) :
    WP isa (.block Impl.EcKey.Compressed.X86_64.args) s fun s' =>
      s'.gpr .r8 = s.gpr .rdx ∧ s'.gpr .r9 = s.gpr .rsi ∧
      s'.gpr .rcx = s.gpr .rsi + 1 ∧ s'.gpr .rsi = s.gpr .rsi + 1 ∧
      s'.gpr .rdx = s.gpr .rsi + 1 ∧ Keeps [.r8, .r9, .rcx, .rsi, .rdx] s s' := by
  apply WP.of_runBlock
  simp only [Impl.EcKey.Compressed.X86_64.args, runBlock_cons, runStep_some, runBlock_nil,
    exec, execAlu, readSrc, Option.map_some, Option.bind_some, RegUpd.gpr_setReg,
    RegUpd.gpr_arithFlags, ite_true, ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, rfl, rfl, rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1,
    hr.2.2.2.1, hr.2.2.2.2, ite_false]

end VG.Proof.EcKey.Compressed.X86_64

end

end

/-! # Reuse signature setup and ECDH's peer and point checks -/

@[expose] public section

namespace VG.Proof.EcKey.Compressed.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64

open VG.Impl.Ecdh.X86_64 (QY R2P BP QXM QYM W0 W1 W2 W3 PX PY)

/-- The encoded public point and the writable working space. -/
structure Pre (c : Cfg) (s : State) : Prop where
  pk : (⟨s.gpr .rsi, 1 + 2 * c.C.len⟩ : Region) ∈ s.rd ++ s.wr
  ws : (⟨s.gpr .rdx, size⟩ : Region) ∈ s.wr
  disjoint : Region.Disjoint ⟨s.gpr .rsi, 1 + 2 * c.C.len⟩ ⟨s.gpr .rdx, size⟩
  fit : (s.gpr .rdx).toNat + size ≤ 2 ^ 64

abbrev keyX (c : Cfg) (s : State) : Nat :=
  Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .rsi + 1) c.C.len)
abbrev keyY (c : Cfg) (s : State) : Nat :=
  Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .rsi + BitVec.ofNat 64 (1 + c.C.len)) c.C.len)
abbrev KeyOk (c : Cfg) (s : State) : Prop :=
  ((s.mem (s.gpr .rsi) = 4 ∧ keyX c s < c.C.p) ∧ keyY c s < c.C.p) ∧
    OnCurve c (Fin.ofNat c.C.p (keyX c s)) (Fin.ofNat c.C.p (keyY c s))

/-- A point-check result and the original callee-saved registers. -/
structure Front (c : Cfg) (s₀ : State) (g : Reg → BitVec 64) (s : State) : Prop where
  scr : Scr s (s₀.gpr .rdx) size
  saved : Spill.Saved s.mem (s₀.gpr .rdx) g Cfg.saved
  original : ∀ r ∈ Cfg.saved.map Prod.fst, g r = s₀.gpr r
  out : s.gpr .rsi = s₀.gpr .rdi
  x : sv c (s₀.gpr .rdx) s E = keyX c s₀
  y : sv c (s₀.gpr .rdx) s QY = keyY c s₀
  flag : word s.mem (s₀.gpr .rdx) (c.sl FLAG) = mask (KeyOk c s₀)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- The wrapper's setup and check, followed by any continuation. -/
theorem front_ok {c : Cfg} (hc : BaseCfgOk c) {s₀ : State} (hp : Pre c s₀)
    {rest : Prog isa} {Q : State → Prop}
    (h : ∀ g s, Front c s₀ g s → WP isa rest s Q) {flat : Bool} (hci : CheckInl c flat) :
    WP isa (.seq (.block Impl.EcKey.Compressed.X86_64.args)
      (.seq (.block (c.setupWith none))
      (.seq (.block (Impl.Ecdh.X86_64.Cfg.peer c))
      (.seq (Impl.Ecdh.X86_64.Cfg.check c flat).inline rest)))) s₀ Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  have := hc.len8; have := hc.len_lo; have := hc.len_hi
  refine WP.seq (WP.mono (args_ok s₀) fun s₁ ⟨r8, r9, rcx, rsi, rdx, k₁⟩ => ?_)
  have rw₁ : s₁.rd ++ s₁.wr = s₀.rd ++ s₀.wr := by rw [k₁.2.2.1, k₁.2.2.2]
  have hsp : SetupPre c s₁ := by
    have hin : ∀ e, e + 8 ≤ c.C.len →
        InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rsi + 1 + BitVec.ofNat 64 e) 8 := by
      intro e he
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
      exact ⟨_, hp.pk, Offset.contains_base _ (by omega_using [he]) (by omega_using [h7, this, he])⟩
    have hd : Region.Disjoint ⟨s₀.gpr .rsi + 1, c.C.len⟩ ⟨s₀.gpr .rdx, size⟩ :=
      hp.disjoint.sub_left (Offset.sub_base _ (d := 1) (by omega_using []))
    exact ⟨by rw [k₁.2.2.2, r8]; exact hp.ws,
      by rw [rcx, rw₁]; exact hin, by rw [rsi, rw₁]; exact hin,
      by rw [rdx, rw₁]; exact hin, by rw [rsi, r8]; exact hd,
      by rw [rdx, r8]; exact hd, by rw [rcx, r8]; exact hd, by rw [r8]; exact hp.fit⟩
  refine WP.seq (WP.mono (setup_ok hc (hs := none) (.inl rfl) hsp) fun s₂ S => ?_)
  rw [r8] at S
  have F₂ := VG.Proof.EcKey.Validate.X86_64.setup_fixed S
  have hn := S.scr.nowrap
  have out₂ : s₂.gpr .rsi = s₀.gpr .rdi := S.rsi.trans (k₁.1 _ (by decide))
  have hq₂ : s₂.gpr .r9 = s₀.gpr .rsi := (S.keep.gpr _ (by decide)).trans r9
  have rw₂ : s₂.rd ++ s₂.wr = s₀.rd ++ s₀.wr := by rw [S.keep.rd, S.keep.wr, rw₁]
  have W₂ : Outside (s₀.gpr .rdx) 0 size s₀.mem s₂.mem := by
    rw [← k₁.2.1]; exact S.unch.outside (by simp)
  have x₂ : sv c (s₀.gpr .rdx) s₂ E = keyX c s₀ := by
    rw [S.e, shAt_none, Nat.shiftRight_zero, rdx, k₁.2.1]
  refine WP.seq (WP.mono (peer_ok hc S.scr hq₂ (by rw [rw₂]; exact hp.pk) hp.disjoint)
    fun s₃ ⟨hs₃, k₃, U₃, r2₃, bp₃, y₃, f₃⟩ => ?_)
  have F₃ := F₂.unch h7 hn ((fixedOk_slW (l := [R2P, BP, QY]) (by decide)).append fixedOk_flag) U₃
  have e₃ : ∀ {i}, i < 45 → i ∉ [R2P, BP, QY] → i ≠ FLAG →
      sv c (s₀.gpr .rdx) s₃ i = sv c (s₀.gpr .rdx) s₂ i := fun hi hl hf =>
    sv_unch U₃ h7 hn hi (apart_append (apart_slW hl) (apart_flag h0 hf))
  have x₃ := (e₃ (i := E) (by decide) (by decide) (by decide)).trans x₂
  have y₃' : sv c (s₀.gpr .rdx) s₃ QY = keyY c s₀ := by
    rw [y₃, bytesAt_keep W₂ (hp.disjoint.sub_left (Offset.sub_base _ (by omega_using []))) (by omega_using [hsz]) (by omega_using [h7, this])]
  have lead₂ : s₂.mem (s₀.gpr .rsi) = s₀.mem (s₀.gpr .rsi) := by
    have e := keep_of_disjoint' W₂ hp.disjoint (by omega_using [hsz]) (i := 0) (by omega_using []) (by omega_using [h7, this])
    simpa only [BitVec.add_zero] using e
  have flag₃ : word s₃.mem (s₀.gpr .rdx) (c.sl FLAG) = mask (s₀.mem (s₀.gpr .rsi) = 4) := by
    rw [f₃, S.flag, BitVec.allOnes_and, lead₂]
  refine WP.seq (WP.mono (check_ok hc hs₃ F₃.mp F₃.ap r2₃ bp₃ flag₃ hci) fun s₄ C₄ => ?_)
  have F₄ := F₃.unch h7 hn ((fixedOk_slW (l := [QXM, QYM, TMP, W0, W1, W2, W3, PY])
    (by decide)).append fixedOk_flag) C₄.unch
  have e₄ : ∀ {i}, i < 45 → i ∉ [QXM, QYM, TMP, W0, W1, W2, W3, PY] → i ≠ FLAG →
      sv c (s₀.gpr .rdx) s₄ i = sv c (s₀.gpr .rdx) s₃ i := fun hi hl hf =>
    sv_unch C₄.unch h7 hn hi (apart_append (apart_slW hl) (apart_flag h0 hf))
  have out₄ : s₄.gpr .rsi = s₀.gpr .rdi := by
    rw [C₄.gpr _ (by
      simp only [checkClob, List.mem_append, not_or]
      exact ⟨rsi_not_clob _, by decide⟩), k₃.gpr _ (by decide), out₂]
  exact h s₁.gpr s₄ ⟨C₄.scr, F₄.saved, fun r hr => k₁.1 r (by revert r; decide),
    out₄, (e₄ (by decide) (by decide) (by decide)).trans x₃,
    (e₄ (by decide) (by decide) (by decide)).trans y₃',
    by simpa only [CheckOk, PeerOk, x₃, y₃', KeyOk] using C₄.flag,
    by rw [C₄.rd, k₃.rd, S.keep.rd, k₁.2.2.1], by rw [C₄.wr, k₃.wr, S.keep.wr, k₁.2.2.2]⟩

end VG.Proof.EcKey.Compressed.X86_64
