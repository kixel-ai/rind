module

public import VerifiedGarbage.Impl.Mont.AArch64
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Omega

/-!
# AArch64: a 64-bit constant

Untrusted: everything here is checked by Lean. `Impl.Mont.AArch64.const64`
writes its constant to its register (`const64_run`).
-/

@[expose] public section

namespace VG.Proof.Mont.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64

theorem read_x64 (s : State) (r : Reg) : s.read .x r = s.gpr r := by
  simp only [State.read, BitVec.setWidth_eq]

theorem write_write_x (s : State) (r : Reg) (a b : BitVec 64) :
    (s.write .x r a).write .x r b = s.write .x r b := by
  simp only [State.write]; congr 1; funext q; split <;> rfl

/-- `v`'s halfwords below `k`. -/
def lowHalves (v : BitVec 64) (k : Nat) : BitVec 64 := v &&& BitVec.ofNat 64 (2 ^ (16 * k) - 1)

theorem lowHalves_succ (v : BitVec 64) {k : Nat} (hk : k < 4) :
    lowHalves v k &&& ~~~((0xFFFF : BitVec 64) <<< (16 * k)) |||
      (v.extractLsb' (16 * k) 16).setWidth 64 <<< (16 * k) = lowHalves v (k + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lowHalves, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, testBit_65535, hi, decide_true, Bool.true_and]
  rcases (by omega_using [] : i < 16 * k ∨ (16 * k ≤ i ∧ i < 16 * (k + 1)) ∨ 16 * (k + 1) ≤ i) with h | h | h
  · simp (disch := omega) only [decide_eq_true, Bool.not_true, Bool.not_false, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · rw [show 16 * k + (i - 16 * k) = i by omega_using [h]]
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false, Bool.true_and,
      Bool.and_true, Bool.and_false, Bool.false_or]
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_false,
      Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false]

theorem lowHalves_and (v : BitVec 64) {k : Nat} (hk : k < 4) :
    lowHalves v k &&& ~~~((0xFFFF : BitVec 64) <<< (16 * k)) = lowHalves v k := by
  unfold lowHalves
  rw [BitVec.and_assoc]
  congr 1
  revert k; decide

theorem lowHalves_skip (v : BitVec 64) {k : Nat} (hk : k < 4) (h : v.extractLsb' (16 * k) 16 = 0) :
    lowHalves v (k + 1) = lowHalves v k := by
  rw [← lowHalves_succ v hk, h, lowHalves_and v hk]
  simp

theorem lowHalves_movz (v : BitVec 64) {k : Nat} (hk : k < 4) (h : lowHalves v k = 0) :
    (v.extractLsb' (16 * k) 16).setWidth 64 <<< (16 * k) = lowHalves v (k + 1) := by
  rw [← lowHalves_succ v hk, h]; simp

theorem lowHalves_zero (v : BitVec 64) : lowHalves v 0 = 0 := by simp [lowHalves]

theorem lowHalves_four (v : BitVec 64) : lowHalves v 4 = v := by
  rw [lowHalves, show BitVec.ofNat 64 (2 ^ (16 * 4) - 1) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

theorem movz_run (s : State) (r : Reg) (v : BitVec 64) {k : Nat} (hk : k < 4) (h : lowHalves v k = 0) :
    WP isa (.block [.movz .x r (v.extractLsb' (16 * k) 16) k]) s fun t => t = s.write .x r (lowHalves v (k + 1)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * k < Size.x.bits by
    (show _ < 64); omega_using [hk], ite_true, Option.some.injEq, exists_eq_left']
  rw [← lowHalves_movz v hk h]

theorem movkNz_run (s : State) (r : Reg) (v : BitVec 64) {k : Nat} (hk : k < 4) :
    WP isa (.block (movkNz r v k)) (s.write .x r (lowHalves v k)) fun t =>
      t = s.write .x r (lowHalves v (k + 1)) := by
  unfold movkNz
  split
  · next h => rw [lowHalves_skip v hk h]; exact WP.block_nil rfl
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x64, show 16 * k < Size.x.bits by
      (show _ < 64); omega_using [hk], ite_true, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_self,
      BitVec.setWidth_eq]
    rw [← lowHalves_succ v hk]
    exact write_write_x _ _ _ _

/-- What `const64` does, exactly. -/
theorem const64_run (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (const64 r v)) s fun t => t = s.write .x r v := by
  obtain z0 := lowHalves_zero v
  obtain k1 := fun (P : State) => movkNz_run P r v (k := 1) (by decide)
  obtain k2 := fun (P : State) => movkNz_run P r v (k := 2) (by decide)
  obtain k3 := fun (P : State) => movkNz_run P r v (k := 3) (by decide)
  have fin : ∀ t, t = s.write .x r (lowHalves v 4) → t = s.write .x r v := fun t h => by
    rw [h, lowHalves_four]
  unfold const64
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movz_run s r v (k := 0) (by decide) z0) fun t e => ?_
    subst e
    rw [List.append_assoc, WP.block_append_iff]
    refine WP.mono (k1 s) fun t e => ?_
    subst e
    rw [WP.block_append_iff]
    refine WP.mono (k2 s) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h0 =>
  obtain z1 := (lowHalves_skip v (k := 0) (by decide) (Decidable.not_not.mp h0)).trans z0
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movz_run s r v (k := 1) (by decide) z1) fun t e => ?_
    subst e
    rw [WP.block_append_iff]
    refine WP.mono (k2 s) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h1 =>
  obtain z2 := (lowHalves_skip v (k := 1) (by decide) (Decidable.not_not.mp h1)).trans z1
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movz_run s r v (k := 2) (by decide) z2) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h2 =>
  obtain z3 := (lowHalves_skip v (k := 2) (by decide) (Decidable.not_not.mp h2)).trans z2
  exact WP.mono (movz_run s r v (k := 3) (by decide) z3) fin

theorem lowHalves_movk_not (v : BitVec 64) {k : Nat} (hk : k < 4) :
    (~~~lowHalves (~~~v) k) &&& ~~~((0xFFFF : BitVec 64) <<< (16 * k)) |||
      (v.extractLsb' (16 * k) 16).setWidth 64 <<< (16 * k) = ~~~lowHalves (~~~v) (k + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lowHalves, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, testBit_65535, hi, decide_true, Bool.true_and]
  rcases (by omega_using [] : i < 16 * k ∨ (16 * k ≤ i ∧ i < 16 * (k + 1)) ∨ 16 * (k + 1) ≤ i) with h | h | h
  · simp (disch := omega) only [decide_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.not_not,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · rw [show 16 * k + (i - 16 * k) = i by omega_using [h]]
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.not_not,
      Bool.and_true, Bool.and_false, Bool.false_or]
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_false,
      Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false]

theorem movn_run (s : State) (r : Reg) (v : BitVec 64) {k : Nat} (hk : k < 4) (h : lowHalves (~~~v) k = 0) :
    WP isa (.block [.movn .x r ((~~~v).extractLsb' (16 * k) 16) k]) s fun t =>
      t = s.write .x r (~~~lowHalves (~~~v) (k + 1)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * k < Size.x.bits by
    (show _ < 64); omega_using [hk], ite_true, Option.some.injEq, exists_eq_left']
  rw [← lowHalves_movz (~~~v) hk h]

theorem movkNo_run (s : State) (r : Reg) (v : BitVec 64) {k : Nat} (hk : k < 4) :
    WP isa (.block (movkNo r v k)) (s.write .x r (~~~lowHalves (~~~v) k)) fun t =>
      t = s.write .x r (~~~lowHalves (~~~v) (k + 1)) := by
  unfold movkNo
  split
  · next h => rw [lowHalves_skip (~~~v) hk h]; exact WP.block_nil rfl
  · apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x64, show 16 * k < Size.x.bits by
      (show _ < 64); omega_using [hk], ite_true, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_self,
      BitVec.setWidth_eq]
    rw [← lowHalves_movk_not v hk]
    exact write_write_x _ _ _ _

/-- What `constN` does, exactly. -/
theorem constN_run (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (constN r v)) s fun t => t = s.write .x r v := by
  obtain z0 := lowHalves_zero (~~~v)
  obtain k1 := fun (P : State) => movkNo_run P r v (k := 1) (by decide)
  obtain k2 := fun (P : State) => movkNo_run P r v (k := 2) (by decide)
  obtain k3 := fun (P : State) => movkNo_run P r v (k := 3) (by decide)
  have fin : ∀ t, t = s.write .x r (~~~lowHalves (~~~v) 4) → t = s.write .x r v := fun t h => by
    rw [h, lowHalves_four, BitVec.not_not]
  unfold constN
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movn_run s r v (k := 0) (by decide) z0) fun t e => ?_
    subst e
    rw [List.append_assoc, WP.block_append_iff]
    refine WP.mono (k1 s) fun t e => ?_
    subst e
    rw [WP.block_append_iff]
    refine WP.mono (k2 s) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h0 =>
  obtain z1 := (lowHalves_skip (~~~v) (k := 0) (by decide) (Decidable.not_not.mp h0)).trans z0
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movn_run s r v (k := 1) (by decide) z1) fun t e => ?_
    subst e
    rw [WP.block_append_iff]
    refine WP.mono (k2 s) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h1 =>
  obtain z2 := (lowHalves_skip (~~~v) (k := 1) (by decide) (Decidable.not_not.mp h1)).trans z1
  split
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movn_run s r v (k := 2) (by decide) z2) fun t e => ?_
    subst e
    exact WP.mono (k3 s) fin
  next h2 =>
  obtain z3 := (lowHalves_skip (~~~v) (k := 2) (by decide) (Decidable.not_not.mp h2)).trans z2
  exact WP.mono (movn_run s r v (k := 3) (by decide) z3) fin

/-- What `constShort` does, exactly. -/
theorem constShort_run (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (constShort r v)) s fun t => t = s.write .x r v := by
  unfold constShort
  split
  · exact constN_run s r v
  · exact const64_run s r v

end VG.Proof.Mont.AArch64
