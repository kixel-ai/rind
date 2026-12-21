module
public import Rind.Aarch64.AesGcm8x192Shifts
public import Rind.Aarch64.AesGcm8x192Steps
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm

namespace rind.aarch64.gcm8x192

/-!
# The tail's branches

`chainFrom enc K` is the chain reached with at most `K + 2` blocks left, and
`chainFrom enc 6` is the program's chain. Each level either runs the
remaining steps, when exactly `K + 2` blocks are left, or shifts and drops a
level.
-/

/-- The step leaving `K` more blocks. -/
def stepBlock (enc : Bool) : Nat → List Ins
  | 1 => if enc then AesGcm8x192.encStep1 else AesGcm8x192.decStep1
  | 2 => if enc then AesGcm8x192.encStep2 else AesGcm8x192.decStep2
  | 3 => if enc then AesGcm8x192.encStep3 else AesGcm8x192.decStep3
  | 4 => if enc then AesGcm8x192.encStep4 else AesGcm8x192.decStep4
  | 5 => if enc then AesGcm8x192.encStep5 else AesGcm8x192.decStep5
  | 6 => if enc then AesGcm8x192.encStep6 else AesGcm8x192.decStep6
  | _ => if enc then AesGcm8x192.encStep7 else AesGcm8x192.decStep7

/-- The shift for at most `l` blocks. -/
def shiftBlock (enc : Bool) : Nat → List Ins
  | 1 => if enc then AesGcm8x192.encShift1 else AesGcm8x192.decShift1
  | 2 => if enc then AesGcm8x192.encShift2 else AesGcm8x192.decShift2
  | 3 => if enc then AesGcm8x192.encShift3 else AesGcm8x192.decShift3
  | 4 => if enc then AesGcm8x192.encShift4 else AesGcm8x192.decShift4
  | 5 => if enc then AesGcm8x192.encShift5 else AesGcm8x192.decShift5
  | 6 => if enc then AesGcm8x192.encShift6 else AesGcm8x192.decShift6
  | _ => if enc then AesGcm8x192.encShift7 else AesGcm8x192.decShift7

/-- The steps leaving `K + 1` down to one more block. -/
def stepsList (enc : Bool) : Nat → List Ins
  | 0 => stepBlock enc 1
  | K + 1 => stepBlock enc (K + 2) ++ stepsList enc K

def chainFrom (enc : Bool) : Nat → Prog I
  | 0 => .ite (.flags .gt) (.block (stepsList enc 0)) (.block (shiftBlock enc 1))
  | K + 1 => .ite (.flags .gt) (.block (stepsList enc (K + 1)))
      (.seq (.block (shiftBlock enc (K + 2))) (chainFrom enc K))

theorem chain_eq (enc : Bool) :
    (if enc then AesGcm8x192.encChain else AesGcm8x192.decChain) = chainFrom enc 6 := by
  cases enc <;> rfl

theorem eval_gt (s : S) : I.eval (.flags .gt) s = some (CondCode.gt.holds s.vg) := rfl

variable {T : Tail}

theorem stepBlock_ok (pre : TailPre T) {j : Nat} {s : S} (h : TailInv T j s) {K : Nat} (hK : T.m - 1 - j = K)
    (h1 : 1 ≤ K) (h7 : K ≤ 7) :
    ∃ s' t, execBlock I (stepBlock T.enc K) s = some (s', t) ∧ TailInv T (j + 1) s' := by
  interval_cases K
  exacts [step1_ok pre h hK, step2_ok pre h hK, step3_ok pre h hK, step4_ok pre h hK, step5_ok pre h hK,
    step6_ok pre h hK, step7_ok pre h hK]

theorem shiftBlock_ok (pre : TailPre T) {l : Nat} {s : S} (h : ShiftInv T (l + 1) s) (hm : T.m ≤ l)
    (h1 : 1 ≤ l) (h7 : l ≤ 7) :
    ∃ s' t, execBlock I (shiftBlock T.enc l) s = some (s', t) ∧ ShiftInv T l s' := by
  interval_cases l
  exacts [shift1_ok pre h hm, shift2_ok pre h hm, shift3_ok pre h hm, shift4_ok pre h hm, shift5_ok pre h hm,
    shift6_ok pre h hm, shift7_ok pre h hm]

theorem stepsList_ok (pre : TailPre T) :
    ∀ K j s, TailInv T j s → T.m - 1 - j = K + 1 → K ≤ 6 →
      ∃ s' t, execBlock I (stepsList T.enc K) s = some (s', t) ∧ TailInv T (T.m - 1) s'
  | 0, j, s, h, hK, _ => by
    obtain ⟨s', t, e, h'⟩ := stepBlock_ok pre h hK le_rfl (by decide)
    rw [show T.m - 1 = j + 1 by omega]
    exact ⟨s', t, e, h'⟩
  | K + 1, j, s, h, hK, hk => by
    obtain ⟨s₁, t₁, e₁, h₁⟩ := stepBlock_ok pre h hK (by omega) (by omega)
    obtain ⟨s₂, t₂, e₂, h₂⟩ := stepsList_ok pre K (j + 1) s₁ h₁ (by omega) (by omega)
    exact ⟨s₂, t₁ ++ t₂, execBlock_append_of e₁ e₂, h₂⟩

theorem chainFrom_ok (pre : TailPre T) :
    ∀ K s, ShiftInv T (K + 2) s → K ≤ 6 → ∃ t s', Exec I (chainFrom T.enc K) s t s' ∧ TailInv T (T.m - 1) s'
  | K, s, h, hk => by
    have hp := pre.pos
    have hl := h.le
    have hg : I.eval (.flags .gt) s = some (decide (K + 1 < T.m)) := by
      rw [eval_gt, h.gt (by omega), show K + 2 - 1 = K + 1 by omega]
    by_cases hm : T.m = K + 2
    · have h0 := TailInv.start pre (by rw [hm]; exact h)
      obtain ⟨s', t, e, h'⟩ := stepsList_ok pre (K + 1 - 1) 0 s h0 (by omega) (by omega)
      have hiT : I.eval (.flags .gt) s = some true := by rw [hg, decide_eq_true (by omega)]
      cases K with
      | zero => exact ⟨_, s', Exec.iteT hiT (Exec.block e), h'⟩
      | succ K => exact ⟨_, s', Exec.iteT hiT (Exec.block e), h'⟩
    · have hiF : I.eval (.flags .gt) s = some false := by rw [hg, decide_eq_false (by omega)]
      obtain ⟨s₁, t₁, e₁, h₁⟩ := shiftBlock_ok pre h (l := K + 1) (by omega) (by omega) (by omega)
      cases K with
      | zero =>
        have h0 := TailInv.start pre (by rw [show T.m = 1 by omega]; exact h₁)
        exact ⟨_, s₁, Exec.iteF hiF (Exec.block e₁), by rw [show T.m - 1 = 0 by omega]; exact h0⟩
      | succ K =>
        obtain ⟨t₂, s₂, e₂, h₂⟩ := chainFrom_ok pre K s₁ h₁ (by omega)
        exact ⟨_, s₂, Exec.iteF hiF (Exec.seq (Exec.block e₁) e₂), h₂⟩

/-- From the tail's start, the chain stores and hashes all but the last block. -/
theorem chain_ok (pre : TailPre T) :
    ∃ t s', Exec I (if T.enc then AesGcm8x192.encChain else AesGcm8x192.decChain) T.s0 t s' ∧
      TailInv T (T.m - 1) s' := by
  rw [chain_eq]
  exact chainFrom_ok pre 6 _ (ShiftInv.start pre) le_rfl

/-- info: 'rind.aarch64.gcm8x192.chain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_ok

end rind.aarch64.gcm8x192
