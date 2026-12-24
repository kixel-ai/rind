module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Weierstrass.AArch64.BytesLen
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Taint

import VerifiedGarbage.Proof.Framework.AArch64.Call

/-!
# ECDSA on AArch64: the setup

`Cfg.setupWith hs` saves `x19`–`x25` at the start of the working space
(`setupSaves_ok`), keeps `out` in `x20` and moves the working space's base
to `x0` (`setupMovs_ok`), reads `k`, `d` and the hash (`len` bytes each)
big-endian into their slots (`setupLoad_ok`, once each), shifts the slot
`hs` holding a hash (`setupShift_ok`), stores the constants
(`setupConsts_ok`, by induction on the list) and sets the flag to all ones:
`setup_ok`, the state `SetupPost` describes.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Ed25519.AArch64 (read_x)
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

/-! ## Saving the callee-saved registers -/

theorem setupSaved_lt : ∀ rd ∈ Cfg.saved, rd.2 + 8 ≤ 64 := by decide

theorem saves_expand : Cfg.saves.flatMap Interleave.expand = Spill.saveCode .x4 Cfg.saved := rfl

theorem setupSaves_ok {s : State} {base : Addr} (hb : s.gpr .x4 = base)
    (hw : (⟨base, size⟩ : Region) ∈ s.wr) :
    WP isa (.block Cfg.saves) s fun s' =>
      s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Outside base 0 64 s.mem s'.mem ∧
      Spill.Saved base s.gpr Cfg.saved s'.mem := by
  refine Interleave.WP.of_expand (saves_expand ▸
    WP.mono (Spill.save_wp (l := Cfg.saved) (by decide) fun p hp => ?_) fun s' h => ⟨h.gpr, h.rd, h.wr, h.sp, ?_, ?_⟩)
  · have := setupSaved_lt p hp
    have hsz : size = 8192 := rfl
    rw [hb]; exact ⟨_, hw, Offset.contains_base base (by omega_arith) (by omega_arith)⟩
  · rw [h.mem, hb]
    intro x hx
    refine Spill.saveMem_frame_base setupSaved_lt (by decide) _ _ _ x fun r hr hx' => ?_
    rw [List.mem_singleton.mp hr] at hx'
    simp only [Region.Contains, ofs] at hx hx'
    omega_arith
  · rw [h.mem, hb]; exact Spill.saveMem_saved (by decide) _ _ _

/-! ## `out` to `x20`, the working space to `x0` -/

theorem setupMovs_ok (s : State) :
    WP isa (.block ([.addImm .x .x20 .x0 0, .addImm .x .x0 .x4 0] : List Instr)) s fun s' =>
      s'.gpr .x20 = s.gpr .x0 ∧ s'.gpr .x0 = s.gpr .x4 ∧ KeepRegs [.x0, .x20] s s' ∧
      s'.mem = s.mem := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (0 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write, BitVec.setWidth_eq, BitVec.add_zero, reduceCtorEq, ite_false,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-! ## Reading `k`, `d` and the hash -/

/-- The `len` bytes at `p` (readable, outside the working space, and so
unchanged since `s`) to slot `i`. -/
theorem setupLoad_ok {c : Cfg} (hc : BaseCfgOk c) {s t : State} {base p : Addr} {src : Reg} {i : Nat}
    (hs : Scr t base size) (hsrc : src ≠ .x5) (hsrc' : src ≠ .x17) (hi : i < 45) (hp : t.gpr src = p)
    (hin : ∀ e, e + 8 ≤ c.C.len → InRegions (t.rd ++ t.wr) (p + BitVec.ofNat 64 e) 8)
    (hd : Region.Disjoint ⟨p, c.C.len⟩ ⟨base, size⟩) (ho : Outside base 0 size s.mem t.mem) :
    WP isa (.block (loadBytes c.C.len c.n (c.sl i) src)) t fun t' =>
      wordsVal t'.mem base (c.sl i) c.n = ofBytes (Spec.Ecdsa.bytesAt s.mem p c.C.len) ∧
      KeepRegs [.x5, .x17] t t' ∧ Outside base (c.sl i) (8 * c.n) t.mem t'.mem := by
  obtain hl := sl_le c hc.n10 hi
  have h7 := hc.n10
  have := hc.len_hi
  have hsz : size = 8192 := rfl
  refine WP.mono (loadBytes_ok hs hsrc hsrc' hl (sl_mod8 c i) hc.len8 hc.len_lo hc.len_hi (by omega_arith)
    (by rw [hp]; exact hin) (by rw [hp]; exact hd.sub_right (Offset.sub_base base hl)))
    fun t' ⟨e, k, O⟩ => ⟨?_, k, O⟩
  obtain hb : Spec.Ecdsa.bytesAt t.mem p c.C.len = Spec.Ecdsa.bytesAt s.mem p c.C.len :=
    List.map_congr_left fun j hj =>
      keep_of_disjoint' ho hd (by decide) (List.mem_range.mp hj) (by omega_arith)
  rw [e, hp, hb]

/-! ## The hash's shift -/

/-- The shift of slot `hs`, if any, by the bits of a hash that are not
`e`'s: only the slots of `k`, `d` and the hash change. -/
theorem setupShift_ok {c : Cfg} (hc : BaseCfgOk c) {hs : Option Nat} (hhs : ShiftOk hs) {t : State}
    {base : Addr} (hs' : Scr t base size) :
    WP isa (.block (c.shiftCode hs)) t fun t' =>
      wordsVal t'.mem base (c.sl K) c.n = wordsVal t.mem base (c.sl K) c.n >>> shAt c hs K ∧
      wordsVal t'.mem base (c.sl D) c.n = wordsVal t.mem base (c.sl D) c.n >>> shAt c hs D ∧
      wordsVal t'.mem base (c.sl E) c.n = wordsVal t.mem base (c.sl E) c.n >>> shAt c hs E ∧
      KeepRegs [.x1, .x2] t t' ∧ Outside base (c.sl K) (24 * c.n) t.mem t'.mem := by
  have hn := hs'.nowrap
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  obtain hKl := sl_le c h7 (i := K) (by decide)
  obtain hDl := sl_le c h7 (i := D) (by decide)
  obtain hEl := sl_le c h7 (i := E) (by decide)
  obtain hKD : c.sl D = c.sl K + 8 * c.n := by simp (disch := decide) only [sl_eq]; show _ = _ + 8 * c.n; simp only [D, K]; omega_arith
  obtain hKE : c.sl E = c.sl K + 16 * c.n := by simp (disch := decide) only [sl_eq]; show _ = _ + 16 * c.n; simp only [E, K]; omega_arith
  obtain nil : WP isa (.block ([] : List Instr)) t fun t' =>
      wordsVal t'.mem base (c.sl K) c.n = wordsVal t.mem base (c.sl K) c.n >>> 0 ∧
      wordsVal t'.mem base (c.sl D) c.n = wordsVal t.mem base (c.sl D) c.n >>> 0 ∧
      wordsVal t'.mem base (c.sl E) c.n = wordsVal t.mem base (c.sl E) c.n >>> 0 ∧
      KeepRegs [.x1, .x2] t t' ∧ Outside base (c.sl K) (24 * c.n) t.mem t'.mem :=
    WP.block_nil ⟨Nat.shiftRight_zero.symm, Nat.shiftRight_zero.symm, Nat.shiftRight_zero.symm,
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  rcases hhs with rfl | rfl | rfl
  · exact nil
  · by_cases h0 : c.sh = 0
    · simp only [Cfg.shiftCode, h0, ite_true]
      rw [shAt_self, h0, shAt_D_K, shAt_D_E]; exact nil
    · simp only [Cfg.shiftCode, h0, ite_false]
      refine WP.mono (shrWords_ok hs' hDl (sl_mod8 c D) (by omega_arith) hc.sh) fun t' ⟨e, k, O⟩ =>
        ⟨?_, ?_, ?_, k, O.mono (by omega_arith) (by omega_arith)⟩
      · rw [shAt_D_K, Nat.shiftRight_zero]; exact O.wordsVal (by omega_arith) (by omega_arith)
      · rw [shAt_self]; exact e
      · rw [shAt_D_E, Nat.shiftRight_zero]; exact O.wordsVal (by omega_arith) (by omega_arith)
  · by_cases h0 : c.sh = 0
    · simp only [Cfg.shiftCode, h0, ite_true]
      rw [shAt_self, h0, shAt_E_D, shAt_E_K]; exact nil
    · simp only [Cfg.shiftCode, h0, ite_false]
      refine WP.mono (shrWords_ok hs' hEl (sl_mod8 c E) (by omega_arith) hc.sh) fun t' ⟨e, k, O⟩ =>
        ⟨?_, ?_, ?_, k, O.mono (by omega_arith) (by omega_arith)⟩
      · rw [shAt_E_K, Nat.shiftRight_zero]; exact O.wordsVal (by omega_arith) (by omega_arith)
      · rw [shAt_E_D, Nat.shiftRight_zero]; exact O.wordsVal (by omega_arith) (by omega_arith)
      · rw [shAt_self]; exact e

/-! ## The constants -/

/-- The constants of `l`, apart slots below `17`, each in its slot; only their
slots change. -/
theorem setupConsts_ok {c : Cfg} (hc : BaseCfgOk c) {base : Addr} : ∀ (l : List (Nat × Nat)) {t : State},
    Scr t base size → (∀ ix ∈ l, ix.1 < 17 ∧ ix.2 < 2 ^ (64 * c.n)) → (l.map Prod.fst).Nodup →
    WP isa (.block (l.flatMap (fun (i, x) => setConst c.n (c.sl i) x))) t fun t' =>
      (∀ ix ∈ l, wordsVal t'.mem base (c.sl ix.1) c.n = ix.2) ∧ KeepRegs [.x1] t t' ∧
      Unch base (l.map fun ix => (c.sl ix.1, 8 * c.n)) t.mem t'.mem
  | [], _, _, _, _ => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Unch.refl _ _ _⟩
  | (i, x) :: l, t, hs, hb, hnd => by
    rw [List.flatMap_cons, WP.block_append_iff]
    obtain hi := hb (i, x) List.mem_cons_self
    obtain hl := sl_le c hc.n10 (i := i) (by omega_arith)
    have hsz : size = 8192 := rfl
    refine WP.mono (setConst_ok hs hl (sl_mod8 c i) hi.2) fun t₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [List.map_cons, List.nodup_cons] at hnd
    refine WP.mono (setupConsts_ok hc l hs₁ (fun ix h => hb ix (List.mem_cons_of_mem _ h)) hnd.2)
      fun t' ⟨e', k', U'⟩ => ⟨fun ix h => ?_, k₁.trans k',
        show Unch base ([(c.sl i, 8 * c.n)] ++ l.map fun ix => (c.sl ix.1, 8 * c.n)) t.mem t'.mem from
          O₁.unch.trans U'⟩
    rcases List.mem_cons.mp h with rfl | h
    · refine (U'.wordsVal (fun w hw => ?_) (by dsimp only; omega_arith)).trans e₁
      obtain ⟨jy, hjy, rfl⟩ := List.mem_map.mp hw
      obtain hj17 := (hb _ (List.mem_cons_of_mem _ hjy)).1
      exact sl_apart c (fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hjy)) (.inr (by omega_arith))
        (.inr (by omega_arith))
    · exact e' ix h

theorem consts_fst (c : Cfg) :
    c.consts.map Prod.fst = [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16] := rfl

theorem consts_ne_tmp (c : Cfg) : ∀ ix ∈ c.consts, ix.1 ≠ TMP := by
  intro ix hix
  have : ix.1 ∈ c.consts.map Prod.fst := List.mem_map_of_mem hix
  rw [consts_fst] at this
  revert this; generalize ix.1 = i; decide +revert

theorem consts_nodup (c : Cfg) : (c.consts.map Prod.fst).Nodup := by
  rw [consts_fst]; decide

theorem consts_bounds {c : Cfg} (hc : BaseCfgOk c) :
    ∀ ix ∈ c.consts, ix.1 < 17 ∧ ix.2 < 2 ^ (64 * c.n) := by
  intro ix h
  refine ⟨?_, ?_⟩
  · have := List.mem_map_of_mem (f := Prod.fst) h
    rw [consts_fst] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega_arith
  · have hp0 : 0 < c.C.p := by have := hc.p_ge; omega_arith
    obtain hn0 : 0 < c.C.n := by have := hc.n_ge; omega_arith
    obtain hR : 1 < 2 ^ (64 * c.n) := Nat.one_lt_two_pow (by have := hc.n0; omega_arith)
    obtain hm : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x =>
      Nat.lt_trans (Nat.mod_lt (x * c.R) hp0) hc.p_lt
    obtain hn : ∀ x, x % c.C.n < 2 ^ (64 * c.n) := fun x => Nat.lt_trans (Nat.mod_lt x hn0) hc.n_lt
    simp only [Cfg.consts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc.p_lt
    · exact hc.n_lt
    · exact Nat.lt_trans Nat.one_pos hR
    · exact hR
    · exact hm 1
    · exact hm _
    · exact hm _
    · exact hm _
    · exact hm _
    · exact hn _
    · exact hn _
    · exact Nat.lt_trans Nat.one_pos hR
    · exact hm 1
    · exact Nat.lt_trans Nat.one_pos hR

/-! ## The flag -/

theorem setupFlag_ok {c : Cfg} (hc : BaseCfgOk c) {t : State} {base : Addr} (hs : Scr t base size) :
    WP isa (.block (setConst 1 (c.sl FLAG) (2 ^ 64 - 1))) t fun t' =>
      word t'.mem base (c.sl FLAG) = BitVec.allOnes 64 ∧ KeepRegs [.x1] t t' ∧
      Outside base (c.sl FLAG) (8 * 1) t.mem t'.mem := by
  obtain hl := sl_le c hc.n10 (i := FLAG) (by decide)
  have := hc.n0
  refine WP.mono (setConst_ok hs (by omega_arith) (sl_mod8 c FLAG) (by decide)) fun t' ⟨e, k, O⟩ => ⟨?_, k, O⟩
  obtain e' : (word t'.mem base (c.sl FLAG)).toNat = 2 ^ 64 - 1 := by
    simp only [wordsVal, Nat.mul_zero, Nat.add_zero] at e
    exact e
  exact BitVec.eq_of_toNat_eq (by rw [e', BitVec.toNat_allOnes])

/-! ## The constants, each distinct word made once -/

private theorem stores_ok {base : Addr} {v : BitVec 64} : ∀ (os : List Nat) {t : State}, Scr t base size →
    t.gpr .x1 = v → (∀ o ∈ os, o + 8 ≤ size ∧ o % 8 = 0) →
    WP isa (.block (os.map (st .x1))) t fun t' => (∀ o ∈ os, word t'.mem base o = v) ∧ KeepRegs [] t t' ∧
      Unch base (os.map fun o => (o, 8)) t.mem t'.mem
  | [], _, _, _, _ => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Unch.refl _ _ _⟩
  | o :: os, t, hs, hv, hb => by
    have hsz : size = 8192 := rfl
    obtain ⟨ho, ho8⟩ := hb o List.mem_cons_self
    rw [List.map_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (st_out hs ho ho8 .x1) fun t₁ ⟨m₁, k₁, g₁⟩ => ?_
    rw [hv] at m₁
    have O₁ : Outside base o 8 t.mem t₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    refine WP.mono (stores_ok (v := v) os (hs.of_keepRegs k₁ (by decide)) (by rw [g₁, hv])
      fun o' h => hb o' (List.mem_cons_of_mem _ h)) fun t' ⟨w', k', U'⟩ => ⟨fun o' h => ?_, k₁.trans k',
        show Unch base ([(o, 8)] ++ os.map fun o => (o, 8)) t.mem t'.mem from O₁.unch.trans U'⟩
    by_cases hm : o' ∈ os
    · exact w' o' hm
    · obtain rfl : o' = o := (List.mem_cons.mp h).resolve_right hm
      rw [U'.word (fun w hw => ?_) (by omega_arith), m₁, word_writeW_self]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      have := (hb q (List.mem_cons_of_mem _ hq)).2
      have : q ≠ o' := fun e => hm (e ▸ hq)
      dsimp only; omega_arith

private theorem setWords_ok {base : Addr} : ∀ (f : Nat) (ws : List (Nat × BitVec 64)) {t : State}, ws.length ≤ f →
    Scr t base size → (∀ w ∈ ws, w.1 + 8 ≤ size ∧ w.1 % 8 = 0) → (∀ a ∈ ws, ∀ b ∈ ws, a.1 = b.1 → a.2 = b.2) →
    WP isa (.block (Cfg.setWords f ws)) t fun t' => (∀ w ∈ ws, word t'.mem base w.1 = w.2) ∧ KeepRegs [.x1] t t' ∧
      Unch base (ws.map fun w => (w.1, 8)) t.mem t'.mem
  | 0, [], _, _, _, _, _ | _ + 1, [], _, _, _, _, _ => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil,
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _⟩
  | 0, _ :: _, _, hl, _, _, _ => absurd hl (by simp)
  | f + 1, (o, v) :: ws, t, hl, hs, hb, hf => by
    have hsz : size = 8192 := rfl
    have hsub : ∀ {p : Nat × BitVec 64 → Bool}, ∀ w ∈ ws.filter p, w ∈ (o, v) :: ws :=
      fun w hw => List.mem_cons_of_mem _ (List.mem_filter.mp hw).1
    rw [Cfg.setWords, WP.block_append_iff]
    refine WP.mono (constShort_ok t .x1 v) fun t₁ ⟨v₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    have hos : ∀ q ∈ o :: (ws.filter (·.2 == v)).map (·.1), (q, v) ∈ (o, v) :: ws := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hw, e⟩ := List.mem_filter.mp hw
        rw [beq_iff_eq] at e
        exact List.mem_cons_of_mem _ (e ▸ hw)
    rw [WP.block_append_iff]
    refine WP.mono (stores_ok _ hs₁ v₁ fun q hq => hb _ (hos q hq)) fun t₂ ⟨w₂, k₂, U₂⟩ => ?_
    refine WP.mono (setWords_ok f (ws.filter (·.2 != v)) (Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_of_succ_le_succ hl)) (hs₁.of_keepRegs k₂ (by decide)) (fun w hw => hb w (hsub w hw))
      fun a ha b hb => hf a (hsub a ha) b (hsub b hb)) fun t' ⟨w', k', U'⟩ => ⟨fun w hw => ?_, ?_, ?_⟩
    · by_cases e : w.2 = v
      · have hq : w.1 ∈ o :: (ws.filter (·.2 == v)).map (·.1) := by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, by simpa using e⟩))
        have hw8 := hb w hw
        rw [U'.word (fun x hx => ?_) (by omega_arith), w₂ _ hq, e]
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hy8 := hb y (hsub y hy)
        have : w.1 ≠ y.1 := fun h => by
          have hne := (List.mem_filter.mp hy).2
          rw [bne_iff_ne] at hne
          exact hne ((hf w hw y (hsub y hy) h).symm.trans e)
        dsimp only; omega_arith
      · refine w' w (List.mem_filter.mpr ⟨(List.mem_cons.mp hw).resolve_left fun h => e (h ▸ rfl), by simpa using e⟩)
    · exact (Keeps.regs k₁).trans ((k₂.mono (by simp)).trans k')
    · rw [k₁.mem] at U₂
      refine (U₂.trans U').mono fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨_, hos q hq, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨y, hsub y hy, rfl⟩

private theorem fst_inj : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b
  | [], _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, hn, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · exact ea.trans eb.symm
    · exact absurd ((ea ▸ e : x.1 = b.1) ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd ((eb ▸ e.symm : x.1 = a.1) ▸ List.mem_map_of_mem ha') hn.1
    · exact fst_inj l hn.2 a ha' b hb' e

/-- What storing the constants leaves, of any code `cs`. -/
def ConstsCode (c : Cfg) (cs : List Instr) : Prop :=
  ∀ {base : Addr} {t : State}, Scr t base size → WP isa (.block cs) t fun t' =>
    (∀ ix ∈ c.consts, wordsVal t'.mem base (c.sl ix.1) c.n = ix.2) ∧ KeepRegs [.x1] t t' ∧
    Unch base (c.consts.map fun ix => (c.sl ix.1, 8 * c.n)) t.mem t'.mem

theorem setConsts_code {c : Cfg} (hc : BaseCfgOk c) :
    ConstsCode c (c.consts.flatMap fun (i, x) => setConst c.n (c.sl i) x) :=
  fun hs => setupConsts_ok hc c.consts hs (consts_bounds hc) (consts_nodup c)

theorem constCode_code {c : Cfg} (hc : BaseCfgOk c) : ConstsCode c c.constCode := by
  intro base t hs
  have hmem : ∀ {w : Nat × BitVec 64}, w ∈ c.constWords → ∃ ix ∈ c.consts, ∃ j < c.n,
      w = (c.sl ix.1 + 8 * j, BitVec.ofNat 64 (ix.2 >>> (64 * j))) := fun hw => by
    obtain ⟨ix, hix, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact ⟨ix, hix, j, List.mem_range.mp hj, rfl⟩
  refine WP.mono (setWords_ok _ c.constWords (Nat.le_refl _) hs (fun w hw => ?_) (fun a ha b hb e => ?_))
    fun t' ⟨w', k', U'⟩ => ⟨fun ix hix => ?_, k', fun x hx => U' x fun w hw => ?_⟩
  · obtain ⟨ix, hix, j, hj, rfl⟩ := hmem hw
    have := sl_le c hc.n10 (i := ix.1) (by have := (consts_bounds hc ix hix).1; omega_arith)
    have := sl_mod8 c ix.1
    dsimp only; omega_arith
  · obtain ⟨ix, hix, j, hj, rfl⟩ := hmem ha
    obtain ⟨iy, hiy, k, hk, rfl⟩ := hmem hb
    dsimp only at e ⊢
    obtain h17 := (consts_bounds hc ix hix).1
    obtain h17' := (consts_bounds hc iy hiy).1
    by_cases h : ix.1 = iy.1
    · obtain rfl : ix = iy := fst_inj _ (consts_nodup c) _ hix _ hiy h
      obtain rfl : j = k := by omega_arith
      rfl
    · have := sl_apart c h (.inr (by omega_arith)) (.inr (by omega_arith))
      omega_arith
  · refine wordsVal_of_shifts _ _ _ _ _ (consts_bounds hc ix hix).2 fun j hj => ?_
    exact w' (c.sl ix.1 + 8 * j, BitVec.ofNat 64 (ix.2 >>> (64 * j)))
      (List.mem_flatMap.mpr ⟨ix, hix, List.mem_map_of_mem (List.mem_range.mpr hj)⟩)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    obtain ⟨ix, hix, j, hj, rfl⟩ := hmem hy
    have := hx _ (List.mem_map_of_mem (f := fun ix => (c.sl ix.1, 8 * c.n)) hix)
    dsimp only at this ⊢; omega_arith

/-! ## The whole setup -/

theorem setupTail_eq (c : Cfg) (hs : Option Nat) (cs : List Instr) : c.setupTail hs cs =
    loadBytes c.C.len c.n (c.sl K) .x3 ++ (loadBytes c.C.len c.n (c.sl D) .x1 ++
    (loadBytes c.C.len c.n (c.sl E) .x2 ++ (c.shiftCode hs ++
    (cs ++
    setConst 1 (c.sl FLAG) (2 ^ 64 - 1))))) := by
  simp only [Cfg.setupTail, List.append_assoc]

theorem setup_eq (c : Cfg) (hs : Option Nat) : c.setupWith hs = Cfg.setupHead ++ c.setupTail hs := by
  simp only [Cfg.setupWith, Cfg.setupHead, Cfg.setupTail, List.append_assoc]

/-- What `setupTail` leaves, from the state `s₂` before it, with the arguments of `s`. -/
structure TailPost (c : Cfg) (hs : Option Nat) (s s₂ s' : State) : Prop where
  scr : Scr s' (s.gpr .x4) size
  keep : KeepRegs [.x1, .x2, .x5, .x17] s₂ s'
  out : Outside (s.gpr .x4) 64 (size - 64) s₂.mem s'.mem
  k : sv c (s.gpr .x4) s' K = ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .x3) c.C.len) >>> shAt c hs K
  d : sv c (s.gpr .x4) s' D = ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) c.C.len) >>> shAt c hs D
  e : sv c (s.gpr .x4) s' E = ofBytes (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) c.C.len) >>> shAt c hs E
  consts : ∀ ix ∈ c.consts, sv c (s.gpr .x4) s' ix.1 = ix.2
  flag : word s'.mem (s.gpr .x4) (c.sl FLAG) = BitVec.allOnes 64

theorem setupTail_ok {c : Cfg} (hc : BaseCfgOk c) {cs : List Instr} (hcs : ConstsCode c cs) {hs : Option Nat} (hhs : ShiftOk hs) {s s₂ : State}
    (hp : SetupPre c s) (hs₂ : Scr s₂ (s.gpr .x4) size) (G₂ : ∀ r ∈ [Reg.x1, .x2, .x3], s₂.gpr r = s.gpr r)
    (RD₂ : s₂.rd ++ s₂.wr = s.rd ++ s.wr) (O₂ : Outside (s.gpr .x4) 0 size s.mem s₂.mem) :
    WP isa (.block (c.setupTail hs cs)) s₂ (TailPost c hs s s₂) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  have hK : c.sl K = 64 + 8 * c.n * 31 := rfl
  have hD : c.sl D = 64 + 8 * c.n * 32 := rfl
  have hE : c.sl E = 64 + 8 * c.n * 33 := rfl
  have hF : c.sl FLAG = 64 + 8 * c.n * 44 := rfl
  have h17 : c.sl 17 = 64 + 8 * c.n * 17 := rfl
  rw [setupTail_eq]
  -- `k`
  rw [WP.block_append_iff]
  refine WP.mono (setupLoad_ok hc (s := s) hs₂ (by decide) (by decide) (i := K) (by decide)
    (G₂ _ (by simp)) (by rw [RD₂]; exact hp.k_in) hp.k_sc O₂)
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  -- `d`
  rw [WP.block_append_iff]
  refine WP.mono (setupLoad_ok hc (s := s) hs₃ (by decide) (by decide) (i := D) (by decide)
    (by rw [k₃.gpr _ (by decide)]; exact G₂ _ (by simp))
    (by rw [k₃.rd, k₃.wr, RD₂]; exact hp.d_in) hp.d_sc
    (O₂.trans (O₃.mono (Nat.zero_le _) (by omega_arith)))) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  -- the hash
  rw [WP.block_append_iff]
  refine WP.mono (setupLoad_ok hc (s := s) hs₄ (by decide) (by decide) (i := E) (by decide)
    (by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide)]; exact G₂ _ (by simp))
    (by rw [k₄.rd, k₄.wr, k₃.rd, k₃.wr, RD₂]; exact hp.digest_in) hp.digest_sc
    ((O₂.trans (O₃.mono (Nat.zero_le _) (by omega_arith))).trans (O₄.mono (Nat.zero_le _) (by omega_arith))))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  -- the shift
  rw [WP.block_append_iff]
  refine WP.mono (setupShift_ok hc hhs hs₅) fun sS ⟨fK, fD, fE, kS, OS⟩ => ?_
  obtain hsS := hs₅.of_keepRegs kS (by decide)
  -- the constants
  rw [WP.block_append_iff]
  refine WP.mono (hcs hsS) fun s₆ ⟨e₆, k₆, U₆⟩ => ?_
  obtain hs₆ := hsS.of_keepRegs k₆ (by decide)
  obtain O₆ : Outside (s.gpr .x4) (c.sl 0) (8 * c.n * 17) sS.mem s₆.mem := U₆.outside fun w hw => by
    obtain ⟨ix, hix, rfl⟩ := List.mem_map.mp hw
    have := sl_lt c (consts_bounds hc ix hix).1 (consts_ne_tmp c ix hix)
    obtain h0' : c.sl 0 = 64 := by simp (disch := decide) only [sl_eq]; omega_arith
    have : c.sl 0 ≤ c.sl ix.1 := by rw [h0', sl_eq c ix.1 (consts_ne_tmp c ix hix)]; omega_arith
    exact ⟨this, by omega_arith⟩
  obtain hsl0 : c.sl 0 = 64 := by simp (disch := decide) only [sl_eq]; omega_arith
  -- the flag
  refine WP.mono (setupFlag_ok hc hs₆) fun s' ⟨f', k', O'⟩ => ?_
  obtain K₃ : KeepRegs [.x1, .x2, .x5, .x17] s₂ s' :=
    ((((k₃.mono (by sub_regs)).trans (k₄.mono (by sub_regs))).trans (k₅.mono (by sub_regs))).trans
      (kS.mono (by sub_regs))).trans ((k₆.mono (by sub_regs)).trans (k'.mono (by sub_regs)))
  -- Everything after the moves writes only in `[64, size)`.
  obtain Ol : Outside (s.gpr .x4) 64 (size - 64) s₂.mem s'.mem :=
    (((((O₃.mono (by omega_arith) (by omega_arith)).trans (O₄.mono (by omega_arith) (by omega_arith))).trans
      (O₅.mono (by omega_arith) (by omega_arith))).trans (OS.mono (by omega_arith) (by omega_arith))).trans
      (O₆.mono (by omega_arith) (by omega_arith))).trans (O'.mono (by omega_arith) (by omega_arith))
  refine ⟨hs₆.of_keepRegs k' (by decide), K₃, Ol, ?_, ?_, ?_, fun ix hix => ?_, f'⟩
  · show wordsVal s'.mem _ _ _ = _
    rw [O'.wordsVal (by omega_arith) (by omega_arith), O₆.wordsVal (by omega_arith) (by omega_arith), fK,
      O₅.wordsVal (by omega_arith) (by omega_arith), O₄.wordsVal (by omega_arith) (by omega_arith), e₃]
  · show wordsVal s'.mem _ _ _ = _
    rw [O'.wordsVal (by omega_arith) (by omega_arith), O₆.wordsVal (by omega_arith) (by omega_arith), fD,
      O₅.wordsVal (by omega_arith) (by omega_arith), e₄]
  · show wordsVal s'.mem _ _ _ = _
    rw [O'.wordsVal (by omega_arith) (by omega_arith), O₆.wordsVal (by omega_arith) (by omega_arith), fE, e₅]
  · have := sl_lt c (consts_bounds hc ix hix).1 (consts_ne_tmp c ix hix)
    have := sl_le c hc.n10 (i := 17) (by decide)
    show wordsVal s'.mem _ _ _ = _
    rw [O'.wordsVal (by omega_arith) (by omega_arith), e₆ ix hix]

/-- The head. -/
private theorem setupHead_ok {c : Cfg} {s : State} (hp : SetupPre c s) :
    WP isa (.block Cfg.setupHead) s fun s₂ => Scr s₂ (s.gpr .x4) size ∧ s₂.gpr .x20 = s.gpr .x0 ∧
    KeepRegs [.x0, .x20] s s₂ ∧ Outside (s.gpr .x4) 0 64 s.mem s₂.mem ∧
    Spill.Saved (s.gpr .x4) s.gpr Cfg.saved s₂.mem := by
  have hsz : size = 8192 := rfl
  have hw : (⟨s.gpr .x4, size⟩ : Region) ∈ s.wr := hp.wr
  rw [show Cfg.setupHead = Cfg.saves ++
    ([.addImm .x .x20 .x0 0, .addImm .x .x0 .x4 0] : List Instr) from rfl, WP.block_append_iff]
  refine WP.mono (setupSaves_ok rfl hw) fun s₁ ⟨g₁, rd₁, wr₁, sp₁, O₁, sv₁⟩ => ?_
  refine WP.mono (setupMovs_ok s₁) fun s₂ ⟨x20₂, x0₂, k₂, m₂⟩ => ?_
  refine ⟨⟨by rw [x0₂, g₁], by rw [k₂.wr, wr₁]; exact hw, hp.sc_fit, by decide⟩, by rw [x20₂, g₁],
    ⟨fun r hr => by rw [k₂.gpr r hr, g₁], by rw [k₂.rd, rd₁], by rw [k₂.wr, wr₁], by rw [k₂.sp, sp₁]⟩,
    by rw [m₂]; exact O₁, fun rd hrd => ?_⟩
  exact (congrArg (fun m => Mem.readW m _ 64) m₂).trans (sv₁ rd hrd)

/-- What the setup leaves, from what its tail does after a state that differs from the head's
in the link registers alone. -/
private theorem setupPost_of {c : Cfg} (hc : BaseCfgOk c) {hs : Option Nat} {s s₂ t t' u : State} :
    s₂.gpr .x20 = s.gpr .x0 → KeepRegs [.x0, .x20] s s₂ →
    Outside (s.gpr .x4) 0 64 s.mem s₂.mem → Spill.Saved (s.gpr .x4) s.gpr Cfg.saved s₂.mem →
    KeepRegs linkRegs s₂ t → t.mem = s₂.mem → TailPost c hs s t t' → u.mem = t'.mem → u.rd = t'.rd → u.wr = t'.wr →
    u.sp = t'.sp → (∀ r, r ≠ .x30 → u.gpr r = t'.gpr r) → u.gpr .x30 = s.gpr .x30 →
    SetupPost c hs s (s.gpr .x4) u := by
  have h7 := hc.n10
  have hsz : size = 8192 := rfl
  intro x20 k₂ O₂ S₂ kt mt P um ur uw us ug u30
  have osz : Outside (s.gpr .x4) 0 size s.mem u.mem := by
    rw [um]
    exact (O₂.mono (Nat.le_refl _) (by omega_arith)).trans (mt ▸ P.out.mono (Nat.zero_le _) (by omega_arith))
  refine ⟨⟨(ug _ (by decide)).trans P.scr.x0, uw ▸ P.scr.wr, P.scr.nowrap, P.scr.enc⟩, ?_, ?_, osz.unch,
    fun rd hrd => ?_, ?_, ?_, ?_, fun ix hix => ?_, ?_⟩
  · rw [ug _ (by decide), P.keep.gpr _ (by decide), kt.gpr _ (by decide), x20]
  · refine ⟨fun r hr => ?_, by rw [ur, P.keep.rd, kt.rd, k₂.rd], by rw [uw, P.keep.wr, kt.wr, k₂.wr],
      by rw [us, P.keep.sp, kt.sp, k₂.sp]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    by_cases h30 : r = .x30
    · rw [h30, u30]
    · rw [ug r h30, P.keep.gpr r (by simp [hr]), kt.gpr r (by simp [linkRegs, hr, h30]), k₂.gpr r (by simp [hr])]
  · have := setupSaved_lt rd hrd
    rw [um]
    exact (P.out.word (d := rd.2) (by omega_arith) (by omega_arith)).trans
      ((congrArg (fun m => Mem.readW m _ 64) mt).trans (S₂ rd hrd))
  · show wordsVal u.mem _ _ _ = _; rw [um]; exact P.k
  · show wordsVal u.mem _ _ _ = _; rw [um]; exact P.d
  · show wordsVal u.mem _ _ _ = _; rw [um]; exact P.e
  · show wordsVal u.mem _ _ _ = _; rw [um]; exact P.consts ix hix
  · rw [um]; exact P.flag

/-- The setup in one block, its constants by `cs`. -/
theorem setupBlock_ok {c : Cfg} (hc : BaseCfgOk c) {cs : List Instr} (hcs : ConstsCode c cs) {hs : Option Nat} (hhs : ShiftOk hs) {s : State}
    (hp : SetupPre c s) :
    WP isa (.block (Cfg.setupHead ++ c.setupTail hs cs)) s (SetupPost c hs s (s.gpr .x4)) := by
  have hsz : size = 8192 := rfl
  rw [WP.block_append_iff]
  refine WP.mono (setupHead_ok hp) fun s₂ ⟨hs₂, x20, k₂, O₂, S₂⟩ => ?_
  refine WP.mono (setupTail_ok hc hcs hhs hp hs₂ (fun r hr => k₂.gpr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) (by rw [k₂.rd, k₂.wr])
    (O₂.mono (Nat.le_refl _) (by omega_arith))) fun s' P =>
    setupPost_of hc x20 k₂ O₂ S₂ ⟨fun _ _ => rfl, rfl, rfl, rfl⟩ rfl P rfl rfl rfl rfl (fun _ _ => rfl) (by
      rw [P.keep.gpr _ (by decide), k₂.gpr _ (by decide)])

theorem setupWith_ok {c : Cfg} (hc : BaseCfgOk c) {hs : Option Nat} (hhs : ShiftOk hs) {s : State}
    (hp : SetupPre c s) :
    WP isa (.block (c.setupWith hs)) s (SetupPost c hs s (s.gpr .x4)) := by
  rw [setup_eq c hs]
  exact setupBlock_ok hc (setConsts_code hc) hhs hp

/-- The setup in place (`Cfg.setupHere`). -/
theorem setupHere_ok {c : Cfg} (hc : BaseCfgOk c) {hs : Option Nat} (hhs : ShiftOk hs) {s : State}
    (hp : SetupPre c s) :
    WP isa (.block (c.setupHere hs)) s (SetupPost c hs s (s.gpr .x4)) :=
  setupBlock_ok hc (constCode_code hc) hhs hp

theorem setup_ok {c : Cfg} (hc : BaseCfgOk c) {hs : Option Nat} (hhs : ShiftOk hs) {s : State}
    (hp : SetupPre c s) :
    WP isa (c.setupP hs) s (SetupPost c hs s (s.gpr .x4)) := by
  have hsz : size = 8192 := rfl
  unfold Cfg.setupP
  split
  · exact setupWith_ok hc hhs hp
  · rename_i f _
    refine WP.seq (WP.mono (setupHead_ok hp) fun s₂ ⟨hs₂, x20, k₂, O₂, S₂⟩ => ?_)
    have kc : KeepRegs linkRegs s₂ s₂.callEntry := ⟨fun r hr => State.callEntry_gpr s₂ hr, rfl, rfl, rfl⟩
    obtain ⟨tr, t', et, P⟩ := setupTail_ok hc (constCode_code hc) hhs hp (hs₂.of_keepRegs kc (by decide)) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact (kc.gpr _ (by decide)).trans (k₂.gpr _ (by decide))) (by rw [kc.rd, kc.wr, k₂.rd, k₂.wr])
      (O₂.mono (Nat.le_refl _) (by omega_arith))
    have ret : isa.ret s₂.callEntry t' = some t' := by
      simp only [isa, VG.AArch64.ret, P.keep.gpr .x30 (by decide), ite_true]
    refine WP.seq (show WP isa (.call f (.block (c.setupTail hs c.constCode))) s₂ _ from
      ⟨_, t', Exec.call (call_callEntry s₂) et ret, ?_⟩)
    refine WP.mono (ld_ok P.scr (d := 56) (by omega_arith) (by decide) .x30) fun u ⟨l, ku, _⟩ => ?_
    refine setupPost_of hc x20 k₂ O₂ S₂ kc rfl P ku.mem ku.rd ku.wr ku.sp (fun r hr => ku.gpr r (by simpa using hr)) ?_
    rw [l]
    exact (P.out.word (d := 56) (by omega_arith) (by omega_arith)).trans (S₂ (.x30, 56) (by decide))

end VG.Proof.Ecdsa.AArch64
