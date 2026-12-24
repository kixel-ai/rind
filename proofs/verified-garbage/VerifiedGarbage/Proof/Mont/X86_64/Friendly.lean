module
public import VerifiedGarbage.Proof.Mont.X86_64.Row

import VerifiedGarbage.Proof.Mont.X86_64.Round
import VerifiedGarbage.Proof.Mont.X86_64.Blocks
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Mem

/-!
# Montgomery arithmetic on x86-64: the reduction for a friendly modulus

For `m ≡ -1 (mod 2⁶⁴)` (`Red.friendly ws`, `ws` the words of
`m' = (m + 1) / 2⁶⁴`), the reduction of a round adds `t₀ m'` to the words of
the window above `t₀` and clears `t₀`: `2⁶⁴ T' = T + t₀ m` (`redF_ok`), the
reduction by `u = t₀`. A word of `m'` is multiplied by `t₀` into `rdx:rax`
and added at its place, its carry up the window (`addProd_ok`, `adcZeros_ok`);
words of zero are skipped (`redWords_ok`). For P-256's `p`,
`m' = 2³² + 2¹²⁸ (2⁶⁴ − 2³² + 1)`, and `shiftRed` multiplies by it without
`mul`: `t₀ 2ᵏ` from two shifts (`shl_shr_split`), and `t₀ (2⁶⁴ − 2ᵏ + 1)` from
it by subtraction (`shiftProd_ok`), added in one carry chain (`add4_ok`,
`shiftRed_ok`); `redFriendly_ok` covers either.
-/

@[expose] public section

namespace VG.Proof.Mont.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono se0 add_carry adc_carry sub_borrow sbb_borrow
  toNat_ofBool)

theorem mov32zero_ok (s : State) (t : Reg) :
    WP isa (.block [.mov32 t (.imm 0)]) s fun s' => s'.gpr t = 0 ∧ s'.cf = s.cf ∧ Keeps [t] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
    State.setReg32, RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left',
    RegUpd.cf_setReg]
  refine ⟨rfl, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

/-- `adc r, 0`. -/
theorem adc0_ok (s : State) (r : Reg) {c : Bool} (hc : s.cf = some c) :
    WP isa (.block [.alu .adc r (.imm 0)]) s fun s' => ∃ c', s'.cf = some c' ∧
      (s'.gpr r).toNat + 2 ^ 64 * c'.toNat = (s.gpr r).toNat + c.toNat ∧ Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.map_some, hc, RegUpd.gpr_setReg, RegUpd.cf_setReg, RegUpd.cf_arithFlags, ite_true,
    Option.some.injEq, exists_eq_left', se0]
  refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl⟩
  · have hz : (0 : BitVec 64).toNat = 0 := rfl
    have := adc_carry (s.gpr r) 0 c
    rw [hz, Nat.add_zero] at this ⊢
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]

/-- The carry `c` up the words `rest`, if it does not overflow them. -/
theorem adcZeros_ok : ∀ (rest : List Reg) {s : State} {c : Bool}, s.cf = some c → rest.Nodup →
    regsVal s rest + c.toNat < 2 ^ (64 * rest.length) →
    WP isa (.block (rest.map fun r => Instr.alu .adc r (.imm 0))) s fun s' =>
      regsVal s' rest = regsVal s rest + c.toNat ∧ Keeps rest s s'
  | [], s, c, _, _, hb => WP.block_nil ⟨by
      simp only [regsVal, List.length_nil, Nat.mul_zero, Nat.pow_zero] at hb ⊢; omega_arith,
      fun _ _ => rfl, rfl, rfl, rfl⟩
  | r :: rest, s, c, hc, hnd, hb => by
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (adc0_ok s r hc) fun s₁ ⟨c', cf₁, e₁, k₁⟩ => ?_
    have hR : regsVal s₁ rest = regsVal s rest :=
      regsVal_congr fun q hq => k₁.1 q (by simp only [List.mem_singleton]; exact fun h => hr (h ▸ hq))
    have hb' : regsVal s₁ rest + c'.toNat < 2 ^ (64 * rest.length) := by
      have hX := (s.gpr r).isLt
      have hX₁ := (s₁.gpr r).isLt
      simp only [regsVal, List.length_cons, pow64_succ] at hb
      have : 2 ^ 64 * (regsVal s rest + c'.toNat) < 2 ^ 64 * 2 ^ (64 * rest.length) := by
        rw [Nat.mul_add]; omega_using [e₁, hb]
      rw [hR]; exact Nat.lt_of_mul_lt_mul_left this
    refine WP.mono (adcZeros_ok rest cf₁ hnd' hb') fun s₂ ⟨e₂, k₂⟩ => ⟨?_, ?_⟩
    · have g : s₂.gpr r = s₁.gpr r := k₂.1 r hr
      simp only [regsVal, g, e₂, hR]
      rw [Nat.mul_add]; omega_using [e₁]
    · exact (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))

/-- `rdx:rax = t₀ w`. -/
theorem mulImm_ok (s : State) {t0 : Reg} (w : BitVec 64) (h0 : t0 ≠ .rax) :
    WP isa (.block [.movImm64 .rax w, .mul t0]) s fun s' =>
      (s'.gpr .rax).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat = w.toNat * (s.gpr t0).toNat ∧
      Keeps [.rax, .rdx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execMul, RegUpd.gpr_setReg,
    RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, h0, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have := (w.toNat * (s.gpr t0).toNat).div_add_mod (2 ^ 64)
    have hlt : w.toNat * (s.gpr t0).toNat / 2 ^ 64 < 2 ^ 64 := by
      have := w.isLt; have := (s.gpr t0).isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt (by omega_arith) (by omega_arith))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega_using []
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]

/-- `t:t' += rdx:rax`, the carry out in `CF`. -/
theorem addPair_ok (s : State) {t t' : Reg} (htt : t ≠ t') (ht : t ≠ .rax ∧ t ≠ .rdx) :
    WP isa (.block [.alu .add t (.reg .rax), .alu .adc t' (.reg .rdx)]) s fun s' => ∃ c, s'.cf = some c ∧
      (s'.gpr t).toNat + 2 ^ 64 * (s'.gpr t').toNat + 2 ^ 128 * c.toNat =
        (s.gpr t).toNat + 2 ^ 64 * (s.gpr t').toNat + (s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat ∧
      Keeps [t, t'] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, RegUpd.cf_setReg,
    ite_true, ite_false, htt, Ne.symm htt, Ne.symm ht.2, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have e0 := add_carry (s.gpr t) (s.gpr .rax)
    have e1 := adc_carry (s.gpr t') (s.gpr .rdx) (decide (2 ^ 64 ≤ (s.gpr t).toNat + (s.gpr .rax).toNat))
    omega_using [e0, e1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- `ts += t₀ w`, if it does not overflow. -/
theorem addProd_ok (s : State) {t0 : Reg} (w : BitVec 64) {ts : List Reg} (hl : 2 ≤ ts.length)
    (hf : Fresh ts) (ht0 : t0 ∉ ts) (h0 : t0 ≠ .rax ∧ t0 ≠ .rdx)
    (hb : regsVal s ts + (s.gpr t0).toNat * w.toNat < 2 ^ (64 * ts.length)) :
    WP isa (.block (addProd t0 w ts)) s fun s' =>
      regsVal s' ts = regsVal s ts + (s.gpr t0).toNat * w.toNat ∧ Keeps (.rax :: .rdx :: ts) s s' := by
  match ts, hl, hf, ht0, hb with
  | t :: t' :: rest, _, hf, ht0, hb =>
    obtain ⟨htn, hta, -, htd, -, -⟩ := hf.head
    obtain ⟨htn', hta', -, htd', -, -⟩ := hf.tail.head
    have hnd := hf.tail.tail.1
    have htt : t ≠ t' := fun h => htn (h ▸ List.mem_cons_self ..)
    rw [addProd, WP.block_append_iff, show ([.movImm64 .rax w, .mul t0, .alu .add t (.reg .rax),
        .alu .adc t' (.reg .rdx)] : List Instr) = [.movImm64 .rax w, .mul t0] ++
        [.alu .add t (.reg .rax), .alu .adc t' (.reg .rdx)] from rfl, WP.block_append_iff]
    refine WP.mono (mulImm_ok s w h0.1) fun s₁ ⟨e₁, k₁⟩ => ?_
    refine WP.mono (addPair_ok s₁ htt ⟨hta, htd⟩) fun s₂ ⟨c, cf₂, e₂, k₂⟩ => ?_
    have g₁ : ∀ q, q ≠ .rax → q ≠ .rdx → s₁.gpr q = s.gpr q := fun q h1 h2 => k₁.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩)
    have hR : regsVal s₂ rest = regsVal s rest := regsVal_congr fun q hq => by
      have hq' := hf.2 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
      rw [k₂.1 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => htn (h ▸ List.mem_cons_of_mem _ hq), fun h => htn' (h ▸ hq)⟩),
        g₁ q hq'.1 hq'.2.2.1]
    rw [g₁ t hta htd, g₁ t' hta' htd'] at e₂
    rw [Nat.mul_comm w.toNat] at e₁
    simp only [regsVal, List.length_cons] at hb
    rw [show 64 * (rest.length + 1 + 1) = 128 + 64 * rest.length by omega_using [], Nat.pow_add] at hb
    generalize hA : 2 ^ (64 * rest.length) = A at hb
    generalize (s.gpr t0).toNat * w.toNat = P at hb e₁ ⊢
    have hb' : regsVal s₂ rest + c.toNat < 2 ^ (64 * rest.length) := by
      rw [hR, hA]
      have : 2 ^ 128 * (regsVal s rest + c.toNat) < 2 ^ 128 * A := by omega_using [e₂, hb, e₁]
      exact Nat.lt_of_mul_lt_mul_left this
    refine WP.mono (adcZeros_ok rest cf₂ hnd hb') fun s₃ ⟨e₃, k₃⟩ => ⟨?_, ?_⟩
    · have gt : s₃.gpr t = s₂.gpr t := k₃.1 t (fun h => htn (List.mem_cons_of_mem _ h))
      have gt' : s₃.gpr t' = s₂.gpr t' := k₃.1 t' (fun h => htn' h)
      simp only [regsVal, gt, gt', e₃, hR]
      omega_using [e₂, e₁]
    · exact ((k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))).trans (k₃.mono (by sub_regs))

/-- A word of `m'` other than zero, as the code multiplies by it. -/
theorem mword_lt {w : MWord} (h : w.ok = true) : w.val < 2 ^ 64 := by
  cases w with
  | zero => decide
  | one => decide
  | pow2 k =>
    simp only [MWord.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.pow_lt_pow_right (by decide) h.2
  | gen v => simpa [MWord.ok, MWord.val] using h

/-- `ts += t₀ m'` for the words `ws` of `m'`, if it does not overflow. -/
theorem redWords_ok (t0 : Reg) : ∀ (ws : List MWord) {s : State} {ts : List Reg},
    ws.length + 1 ≤ ts.length → Fresh ts → t0 ∉ ts → t0 ≠ .rax ∧ t0 ≠ .rdx → ws.all MWord.ok = true →
    regsVal s ts + (s.gpr t0).toNat * mwVal ws < 2 ^ (64 * ts.length) →
    WP isa (.block (redWords t0 ws ts)) s fun s' =>
      regsVal s' ts = regsVal s ts + (s.gpr t0).toNat * mwVal ws ∧ Keeps (.rax :: .rdx :: ts) s s'
  | [], s, _, _, _, _, _, _, _ => WP.block_nil ⟨by simp [mwVal], fun _ _ => rfl, rfl, rfl, rfl⟩
  | w :: ws, s, ts, hl, hf, ht0, h0, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hw := mword_lt hok.1
    match ts, hl, hf, ht0, hb with
    | t :: ts', hl, hf, ht0, hb =>
      have htn := hf.head.1
      have ht0' : t0 ∉ ts' := fun h => ht0 (List.mem_cons_of_mem _ h)
      have hT : t0 ≠ t := fun h => ht0 (h ▸ List.mem_cons_self ..)
      simp only [List.length_cons] at hl
      -- The first word.
      have hfirst : WP isa (.block (if w = .zero then [] else addProd t0 (BitVec.ofNat 64 w.val) (t :: ts'))) s
          fun s₁ => regsVal s₁ (t :: ts') = regsVal s (t :: ts') + (s.gpr t0).toNat * w.val ∧
            Keeps (.rax :: .rdx :: t :: ts') s s₁ := by
        split
        · rename_i hz
          subst hz
          exact WP.block_nil ⟨by simp [MWord.val], fun _ _ => rfl, rfl, rfl, rfl⟩
        · have hv : (BitVec.ofNat 64 w.val).toNat = w.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
          refine WP.mono (addProd_ok s _ (by simp only [List.length_cons]; omega_using [hl]) hf ht0 h0 ?_)
            fun s₁ ⟨e₁, k₁⟩ => ⟨by rw [e₁, hv], k₁⟩
          rw [hv]
          have : (s.gpr t0).toNat * w.val ≤ (s.gpr t0).toNat * mwVal (w :: ws) :=
            Nat.mul_le_mul_left _ (by simp only [mwVal]; omega_using [])
          omega_using [hb, this]
      rw [redWords, WP.block_append_iff]
      refine WP.mono hfirst fun s₁ ⟨e₁, k₁⟩ => ?_
      have g0 : s₁.gpr t0 = s.gpr t0 := k₁.1 t0 (by
        simp only [List.mem_cons, not_or]; exact ⟨h0.1, h0.2, hT, ht0'⟩)
      have hR := regsVal_lt s₁ [t]
      simp only [regsVal, List.length_cons, List.length_nil, Nat.mul_zero, Nat.add_zero] at e₁ hR hb
      rw [List.tail_cons]
      have hb' : regsVal s₁ ts' + (s₁.gpr t0).toNat * mwVal ws < 2 ^ (64 * ts'.length) := by
        rw [g0]
        rw [pow64_succ] at hb
        have hm : (s.gpr t0).toNat * mwVal (w :: ws) =
            (s.gpr t0).toNat * w.val + 2 ^ 64 * ((s.gpr t0).toNat * mwVal ws) := by
          simp only [mwVal, Nat.mul_add, Nat.mul_left_comm]
        rw [hm] at hb
        have : 2 ^ 64 * (regsVal s₁ ts' + (s.gpr t0).toNat * mwVal ws) < 2 ^ 64 * 2 ^ (64 * ts'.length) := by
          rw [Nat.mul_add]; omega_using [hb, e₁]
        exact Nat.lt_of_mul_lt_mul_left this
      refine WP.mono (redWords_ok t0 ws (s := s₁) (ts := ts') (by omega_using [hl]) hf.tail ht0' h0 hok.2 hb')
        fun s₂ ⟨e₂, k₂⟩ => ⟨?_, ?_⟩
      · have gt : s₂.gpr t = s₁.gpr t := k₂.1 t (by
          simp only [List.mem_cons, not_or]; exact ⟨hf.head.2.1, hf.head.2.2.2.1, htn⟩)
        simp only [regsVal, gt, e₂, g0]
        have hm : (s.gpr t0).toNat * mwVal (w :: ws) =
            (s.gpr t0).toNat * w.val + 2 ^ 64 * ((s.gpr t0).toNat * mwVal ws) := by
          simp only [mwVal, Nat.mul_add, Nat.mul_left_comm]
        rw [hm]
        omega_using [e₁]
      · exact (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))

/-! ### Without `mul`: `m' = 2ᵏ + 2¹²⁸ (2⁶⁴ − 2ᵏ + 1)` (`shiftRed`) -/

/-- `t 2ᵏ = (t << k) + 2⁶⁴ (t >> (64 − k))`. -/
theorem shl_shr_split (t : BitVec 64) {k : Nat} (hk : 0 < k ∧ k < 64) :
    (t <<< k).toNat + 2 ^ 64 * (t >>> (64 - k)).toNat = t.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega_using [hk]
  have hd : t.toNat * 2 ^ k / 2 ^ 64 = t.toNat / 2 ^ (64 - k) := by
    rw [h64, Nat.mul_comm t.toNat, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
  have := Nat.div_add_mod (t.toNat * 2 ^ k) (2 ^ 64)
  rw [hd] at this
  omega_using [this]

/-- `rdx:rax = t₀ 2ᵏ` and `rbp:rcx = t₀ (2⁶⁴ + 1) − t₀ 2ᵏ`, without `mul`. -/
theorem shiftProdS_ok (s : State) {t0 : Reg} {k : Nat} (hk : 0 < k ∧ k < 64)
    (h0 : t0 ≠ .rax ∧ t0 ≠ .rcx ∧ t0 ≠ .rdx ∧ t0 ≠ .rbp) :
    WP isa (.block (shiftProd false t0 k)) s fun s' =>
      (s'.gpr .rax).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat = (s.gpr t0).toNat * 2 ^ k ∧
      (s'.gpr .rcx).toNat + 2 ^ 64 * (s'.gpr .rbp).toNat + (s.gpr t0).toNat * 2 ^ k =
        (s.gpr t0).toNat * (2 ^ 64 + 1) ∧
      Keeps [.rax, .rdx, .rcx, .rbp] s s' := by
  obtain ⟨ha, hc, hd, -⟩ := h0
  have hs1 : 1 ≤ k ∧ k ≤ 63 := ⟨hk.1, by omega_using [hk]⟩
  have hs2 : 1 ≤ 64 - k ∧ 64 - k ≤ 63 := ⟨by omega_using [hs1], by omega_using [hs1]⟩
  apply WP.of_runBlock
  simp only [shiftProd, Bool.false_eq_true, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, execShift, execAlu, readSrc, hs1, hs2,
    and_self, ↓reduceIte, Option.bind_some, Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, RegUpd.cf_setReg, ha, hc, hd, reduceCtorEq, Option.some.injEq, exists_eq_left']
  generalize s.gpr t0 = t
  refine ⟨shl_shr_split t hk, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have e1 := sub_borrow t (t <<< k)
    have e2 := sbb_borrow t (t >>> (64 - k)) (decide (t.toNat < (t <<< k).toNat))
    have e3 := shl_shr_split t hk
    have hP : t.toNat * 2 ^ k ≤ 2 ^ 64 * t.toNat := by
      rw [Nat.mul_comm (2 ^ 64)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega_using [hs2]))
    have h1 := (t - (t <<< k)).isLt
    have h2 := (t - t >>> (64 - k) - (BitVec.ofBool (decide (t.toNat < (t <<< k).toNat))).setWidth 64).isLt
    generalize t.toNat * 2 ^ k = P at e3 hP ⊢
    revert e1 e2
    generalize decide (t.toNat < (t <<< k).toNat) = c
    generalize decide (t.toNat < (t >>> (64 - k)).toNat + c.toNat) = c'
    intro e1 e2
    cases c <;> cases c' <;> simp only [Bool.toNat_true, Bool.toNat_false] at e1 e2 ⊢ <;> omega_using [e3, e1, e2, hP]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1,
      hr.2.2.2, ite_false]

/-- `shiftProd` with `mulx`: the same words. -/
theorem shiftProdX_ok (s : State) {t0 : Reg} {k : Nat} (hk : 0 < k ∧ k < 64)
    (h0 : t0 ≠ .rax ∧ t0 ≠ .rcx ∧ t0 ≠ .rdx ∧ t0 ≠ .rbp) :
    WP isa (.block (shiftProd true t0 k)) s fun s' =>
      (s'.gpr .rax).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat = (s.gpr t0).toNat * 2 ^ k ∧
      (s'.gpr .rcx).toNat + 2 ^ 64 * (s'.gpr .rbp).toNat + (s.gpr t0).toNat * 2 ^ k =
        (s.gpr t0).toNat * (2 ^ 64 + 1) ∧
      Keeps [.rax, .rdx, .rcx, .rbp] s s' := by
  obtain ⟨-, hc, hd, hb⟩ := h0
  have hs1 : 1 ≤ k ∧ k ≤ 63 := ⟨hk.1, by omega_arith⟩
  have hs2 : 1 ≤ 64 - k ∧ 64 - k ≤ 63 := ⟨by omega_using [hs1], by omega_using [hs1]⟩
  apply WP.of_runBlock
  simp only [shiftProd, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, exec, execShift, execMulx,
    readSrc, hs1, hs2, and_self, Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    hc, hd, hb, reduceCtorEq, Option.some.injEq, exists_eq_left']
  generalize s.gpr t0 = t
  have hK : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega_using [hs2])
  have hK2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk.1
  have hv : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ k + 1)).toNat = 2 ^ 64 - 2 ^ k + 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hK2])
  refine ⟨shl_shr_split t hk, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := Nat.div_add_mod (t.toNat * (2 ^ 64 - 2 ^ k + 1)) (2 ^ 64)
    have hlt : t.toNat * (2 ^ 64 - 2 ^ k + 1) / 2 ^ 64 < 2 ^ 64 := by
      have := t.isLt
      apply Nat.div_lt_of_lt_mul
      calc t.toNat * (2 ^ 64 - 2 ^ k + 1) ≤ t.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega_using [hv])
        _ < 2 ^ 64 * 2 ^ 64 := by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos _)
    rw [Nat.mod_eq_of_lt hlt]
    rw [show t.toNat * (2 ^ 64 + 1) = t.toNat * (2 ^ 64 - 2 ^ k + 1) + t.toNat * 2 ^ k by
      rw [← Nat.mul_add]; congr 1; omega_using [hK]]
    omega_using []
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

theorem shiftProd_ok (x : Bool) (s : State) {t0 : Reg} {k : Nat} (hk : 0 < k ∧ k < 64)
    (h0 : t0 ≠ .rax ∧ t0 ≠ .rcx ∧ t0 ≠ .rdx ∧ t0 ≠ .rbp) :
    WP isa (.block (shiftProd x t0 k)) s fun s' =>
      (s'.gpr .rax).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat = (s.gpr t0).toNat * 2 ^ k ∧
      (s'.gpr .rcx).toNat + 2 ^ 64 * (s'.gpr .rbp).toNat + (s.gpr t0).toNat * 2 ^ k =
        (s.gpr t0).toNat * (2 ^ 64 + 1) ∧
      Keeps [.rax, .rdx, .rcx, .rbp] s s' := by
  cases x
  · exact shiftProdS_ok s hk h0
  · exact shiftProdX_ok s hk h0

/-- `w₁ w₂ w₃ w₄ += rax rdx rcx rbp`, the carry out in `CF`. -/
theorem add4_ok (s : State) {w1 w2 w3 w4 : Reg} (hf : Fresh [w1, w2, w3, w4]) :
    WP isa (.block [.alu .add w1 (.reg .rax), .alu .adc w2 (.reg .rdx), .alu .adc w3 (.reg .rcx),
      .alu .adc w4 (.reg .rbp)]) s fun s' => ∃ c, s'.cf = some c ∧
      regsVal s' [w1, w2, w3, w4] + 2 ^ 256 * c.toNat = regsVal s [w1, w2, w3, w4] +
        ((s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat + 2 ^ 128 * (s.gpr .rcx).toNat +
          2 ^ 192 * (s.gpr .rbp).toNat) ∧ Keeps [w1, w2, w3, w4] s s' := by
  obtain ⟨h1, -, c1, d1, b1, -⟩ := hf.head
  obtain ⟨h2, -, c2, -, b2, -⟩ := hf.tail.head
  obtain ⟨h3, -, -, -, b3, -⟩ := hf.tail.tail.head
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2 h3
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.map_some, regsVal, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
    RegUpd.cf_setReg, ↓reduceIte, Ne.symm d1, Ne.symm c1, Ne.symm c2, Ne.symm b1, Ne.symm b2, Ne.symm b3, h1.1, h1.2.1,
    h1.2.2, h2.1, h2.2, h3, Ne.symm h1.1, Ne.symm h1.2.1, Ne.symm h1.2.2, Ne.symm h2.1, Ne.symm h2.2,
    Ne.symm h3, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have e1 := add_carry (s.gpr w1) (s.gpr .rax)
    have e2 := adc_carry (s.gpr w2) (s.gpr .rdx) (decide (2 ^ 64 ≤ (s.gpr w1).toNat + (s.gpr .rax).toNat))
    generalize decide (2 ^ 64 ≤ (s.gpr w1).toNat + (s.gpr .rax).toNat) = c₁ at e1 e2 ⊢
    have e3 := adc_carry (s.gpr w3) (s.gpr .rcx) (decide (2 ^ 64 ≤ (s.gpr w2).toNat + (s.gpr .rdx).toNat + c₁.toNat))
    generalize decide (2 ^ 64 ≤ (s.gpr w2).toNat + (s.gpr .rdx).toNat + c₁.toNat) = c₂ at e2 e3 ⊢
    have e4 := adc_carry (s.gpr w4) (s.gpr .rbp) (decide (2 ^ 64 ≤ (s.gpr w3).toNat + (s.gpr .rcx).toNat + c₂.toNat))
    generalize decide (2 ^ 64 ≤ (s.gpr w3).toNat + (s.gpr .rcx).toNat + c₂.toNat) = c₃ at e3 e4 ⊢
    omega_using [e1, e2, e3, e4]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- `ts += t₀ (2ᵏ + 2¹²⁸ (2⁶⁴ − 2ᵏ + 1))`, if it does not overflow. -/
theorem shiftRed_ok (x : Bool) (s : State) {t0 : Reg} {k : Nat} (hk : 0 < k ∧ k < 64) {ts : List Reg}
    (hl : 4 ≤ ts.length) (hf : Fresh ts) (ht0 : t0 ∉ ts)
    (h0 : t0 ≠ .rax ∧ t0 ≠ .rcx ∧ t0 ≠ .rdx ∧ t0 ≠ .rbp)
    (hb : regsVal s ts + (s.gpr t0).toNat * (2 ^ k + 2 ^ 128 * (2 ^ 64 - 2 ^ k + 1)) <
      2 ^ (64 * ts.length)) :
    WP isa (.block (shiftRed x t0 k ts)) s fun s' =>
      regsVal s' ts = regsVal s ts + (s.gpr t0).toNat * (2 ^ k + 2 ^ 128 * (2 ^ 64 - 2 ^ k + 1)) ∧
        Keeps (.rax :: .rcx :: .rdx :: .rbp :: ts) s s' := by
  obtain ⟨w1, w2, w3, w4, rest, rfl⟩ : ∃ w1 w2 w3 w4 rest, ts = w1 :: w2 :: w3 :: w4 :: rest := by
    match ts, hl with
    | w1 :: w2 :: w3 :: w4 :: rest, _ => exact ⟨w1, w2, w3, w4, rest, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h => simp at h
  have hf4 : Fresh [w1, w2, w3, w4] := ⟨(List.sublist_append_left [w1, w2, w3, w4] rest).nodup hf.1,
    fun q hq => hf.2 q (List.mem_append_left rest hq)⟩
  have hnd : rest.Nodup := (List.sublist_append_right [w1, w2, w3, w4] rest).nodup hf.1
  have hout : ∀ q ∈ rest, q ≠ w1 ∧ q ≠ w2 ∧ q ≠ w3 ∧ q ≠ w4 := fun q hq => by
    have n1 := hf.head.1
    have n2 := hf.tail.head.1
    have n3 := hf.tail.tail.head.1
    have n4 := hf.tail.tail.tail.head.1
    simp only [List.mem_cons, not_or] at n1 n2 n3
    exact ⟨fun h => n1.2.2.2 (h ▸ hq), fun h => n2.2.2 (h ▸ hq), fun h => n3.2 (h ▸ hq),
      fun h => n4 (h ▸ hq)⟩
  rw [shiftRed, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (shiftProd_ok x s hk h0) fun s₁ ⟨e₁, f₁, k₁⟩ => ?_
  refine WP.mono (add4_ok s₁ hf4) fun s₂ ⟨c, cf₂, e₂, k₂⟩ => ?_
  have g₁ : ∀ q, q ≠ .rax → q ≠ .rdx → q ≠ .rcx → q ≠ .rbp → s₁.gpr q = s.gpr q :=
    fun q h1 h2 h3 h4 => k₁.1 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2, h3, h4⟩)
  have hW : regsVal s₁ [w1, w2, w3, w4] = regsVal s [w1, w2, w3, w4] := regsVal_congr fun q hq => by
    have := hf4.2 q hq; exact g₁ q this.1 this.2.2.1 this.2.1 this.2.2.2.1
  have hR : regsVal s₂ rest = regsVal s rest := regsVal_congr fun q hq => by
    have hq' := hf.2 q (by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hq))))
    rw [k₂.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hout q hq),
      g₁ q hq'.1 hq'.2.2.1 hq'.2.1 hq'.2.2.2.1]
  have hsplit : ∀ (t : State), regsVal t (w1 :: w2 :: w3 :: w4 :: rest) =
      regsVal t [w1, w2, w3, w4] + 2 ^ 256 * regsVal t rest := fun t => by
    simp only [regsVal]; omega_using []
  generalize hx : (s.gpr t0).toNat = x at hb e₁ f₁ ⊢
  rw [hsplit] at hb
  simp only [List.length_cons] at hb
  rw [show 64 * (rest.length + 1 + 1 + 1 + 1) = 256 + 64 * rest.length by omega_using [], Nat.pow_add] at hb
  have hK : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega_using [hk])
  have hm : x * (2 ^ k + 2 ^ 128 * (2 ^ 64 - 2 ^ k + 1)) =
      x * 2 ^ k + 2 ^ 128 * (x * (2 ^ 64 + 1) - x * 2 ^ k) := by
    rw [show 2 ^ 64 - 2 ^ k + 1 = (2 ^ 64 + 1) - 2 ^ k by omega_using [hK], Nat.mul_add,
      Nat.mul_left_comm x (2 ^ 128), Nat.mul_sub]
  rw [hm] at hb ⊢
  generalize x * 2 ^ k = P at hb e₁ f₁ ⊢
  generalize x * (2 ^ 64 + 1) = Q at hb f₁ ⊢
  generalize hA : 2 ^ (64 * rest.length) = A at hb
  have hb' : regsVal s₂ rest + c.toNat < 2 ^ (64 * rest.length) := by
    rw [hR, hA]
    have hlt := regsVal_lt s [w1, w2, w3, w4]
    simp only [List.length_cons, List.length_nil] at hlt
    have : 2 ^ 256 * (regsVal s rest + c.toNat) < 2 ^ 256 * A := by
      rw [hW] at e₂; omega_using [e₂, e₁, f₁, hb]
    exact Nat.lt_of_mul_lt_mul_left this
  refine WP.mono (adcZeros_ok rest cf₂ hnd hb') fun s₃ ⟨e₃, k₃⟩ => ⟨?_, ?_⟩
  · have hW₃ : regsVal s₃ [w1, w2, w3, w4] = regsVal s₂ [w1, w2, w3, w4] := regsVal_congr fun q hq =>
      k₃.1 q fun h => by
        obtain ⟨n1, n2, n3, n4⟩ := hout q h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        exacts [n1 rfl, n2 rfl, n3 rfl, n4 rfl]
    rw [hsplit, hsplit, hW₃, e₃, hR]
    rw [hW] at e₂
    omega_using [e₂, e₁, f₁]
  · exact ((k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))).trans (k₃.mono (by sub_regs))

/-- What `shiftK?` finds: `m'`'s words are `2ᵏ, 0, 2⁶⁴ − 2ᵏ + 1, 0`. -/
theorem shiftK?_some {ws : List MWord} {k : Nat} (h : shiftK? ws = some k) :
    0 < k ∧ k < 64 ∧ ws = [.pow2 k, .zero, .gen (2 ^ 64 - 2 ^ k + 1), .zero] := by
  unfold shiftK? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2, rfl⟩ := hc
      exact ⟨h1, h2, rfl⟩
    · cases h
  · cases h

/-- `ts += t₀ m'` for the words `ws` of `m'`, by `shiftRed` or `redWords`
(`redFriendly`), if it does not overflow. -/
theorem redFriendly_ok (x : Bool) (t0 : Reg) (ws : List MWord) {s : State} {ts : List Reg}
    (hl : ws.length + 1 ≤ ts.length) (hf : Fresh ts) (ht0 : t0 ∉ ts)
    (h0 : t0 ≠ .rax ∧ t0 ≠ .rcx ∧ t0 ≠ .rdx ∧ t0 ≠ .rbp) (hok : ws.all MWord.ok = true)
    (hb : regsVal s ts + (s.gpr t0).toNat * mwVal ws < 2 ^ (64 * ts.length)) :
    WP isa (.block (redFriendly x t0 ws ts)) s fun s' =>
      regsVal s' ts = regsVal s ts + (s.gpr t0).toNat * mwVal ws ∧
        Keeps (.rax :: .rcx :: .rdx :: .rbp :: ts) s s' := by
  unfold redFriendly
  split
  · rename_i k hk
    obtain ⟨h1, h2, rfl⟩ := shiftK?_some hk
    have hmw : mwVal [.pow2 k, .zero, .gen (2 ^ 64 - 2 ^ k + 1), .zero] =
        2 ^ k + 2 ^ 128 * (2 ^ 64 - 2 ^ k + 1) := by
      simp only [mwVal, MWord.val]; omega_using []
    rw [hmw] at hb ⊢
    simp only [List.length_cons, List.length_nil] at hl
    exact shiftRed_ok x s ⟨h1, h2⟩ (by omega_using [hl]) hf ht0 h0 hb
  · exact WP.mono (redWords_ok t0 ws hl hf ht0 ⟨h0.1, h0.2.2.1⟩ hok hb) fun s' ⟨e, k⟩ =>
      ⟨e, k.mono (by sub_regs)⟩

/-- The reduction of a round for a friendly modulus: `2⁶⁴ T' = T + t₀ m`. -/
theorem redF_ok (xm : Bool) {s : State} {n i m : Nat} (hn : n < 7) {ws : List MWord}
    (hr : (Red.friendly ws).ok n m = true) (hm : m < 2 ^ (64 * n))
    (hb : regsVal s (wins n i) + (s.gpr (win n i 0)).toNat * m < 2 ^ 64 * (2 * m)) :
    WP isa (.block (redFriendly xm (win n i 0) ws (wins n i).tail ++
      ([.alu32 .xor (win n i 0) (.reg (win n i 0))] : List Instr))) s
      fun s' => 2 ^ 64 * regsVal s' (wins n (i + 1)) = regsVal s (wins n i) + (s.gpr (win n i 0)).toNat * m ∧
        Keeps (.rax :: .rcx :: .rdx :: .rbp :: wins n i) s s' := by
  simp only [Red.ok, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨hlen, hm1⟩, hmv⟩, hok⟩ := hr
  have hf := fresh_wins hn i
  have hcons := wins_cons n i
  generalize ht : (List.range (n + 1)).map (fun j => win n i (j + 1)) = tail at hcons
  have hf' : Fresh (win n i 0 :: tail) := hcons ▸ hf
  have htl : tail.length = n + 1 := by rw [← ht]; simp
  have h0 := hf'.head
  -- `2⁶⁴ m' = m + 1`.
  have hm' : 2 ^ 64 * mwVal ws = m + 1 := by
    rw [hmv]; have := Nat.div_add_mod (m + 1) (2 ^ 64)
    have : (m + 1) % 2 ^ 64 = 0 := by omega_using [hm1]
    omega_using [this]
  rw [hcons, List.tail_cons, WP.block_append_iff]
  generalize hx : (s.gpr (win n i 0)).toNat = x at hb
  have hT : regsVal s (win n i 0 :: tail) = x + 2 ^ 64 * regsVal s tail := by rw [regsVal, hx]
  rw [hcons, hT] at hb
  refine WP.mono (redFriendly_ok xm (win n i 0) ws (s := s) (ts := tail) (by omega_using [hlen, htl]) hf'.tail h0.1
    ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩ hok (by
      rw [hx, htl, pow64_succ]
      have : 2 ^ 64 * (regsVal s tail + x * mwVal ws) < 2 ^ 64 * (2 ^ 64 * 2 ^ (64 * n)) := by
        rw [Nat.mul_add, Nat.mul_left_comm, hm', Nat.mul_add, Nat.mul_one]
        omega_using [hm, hb]
      exact Nat.lt_of_mul_lt_mul_left this)) fun s₁ ⟨e₁, k₁⟩ => ?_
  have g0 : s₁.gpr (win n i 0) = s.gpr (win n i 0) := k₁.1 _ (by
    simp only [List.mem_cons, not_or]; exact ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.1⟩)
  refine WP.mono (xorzero_ok s₁ (win n i 0)) fun s₂ ⟨z₂, k₂⟩ => ⟨?_, ?_⟩
  · rw [wins_succ, ht, regsVal_append, htl]
    have : regsVal s₂ tail = regsVal s₁ tail := regsVal_congr fun q hq => k₂.1 q (by
      simp only [List.mem_singleton]; exact fun h => h0.1 (h ▸ hq))
    have hz : (0 : BitVec 64).toNat = 0 := rfl
    simp only [regsVal, z₂, hz, Nat.mul_zero, Nat.add_zero, this, e₁, hx]
    have key : 2 ^ 64 * (x * mwVal ws) = x * m + x := by
      rw [Nat.mul_left_comm, hm', Nat.mul_add, Nat.mul_one]
    omega_using [key]
  · exact (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))

end VG.Proof.Mont.X86_64
