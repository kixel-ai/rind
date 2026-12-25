module
public import Trial.Lanes
@[expose] public section

/-! The slice reads and writes whole registers where Sail goes element by element. Here both
are the slice's own programs, so this is about `ArmPilot.Machine` alone. -/

namespace Trial
open ArmPilot (Machine readLE starts)

/-- `g 0`, then `g 1`, up to `g (k - 1)`. -/
def steps (g : Nat → ArmPilot.SailM Unit) : Nat → ArmPilot.SailM Unit
  | 0 => Pure.pure ()
  | k + 1 => do steps g k; g k

theorem steps_succ (h : steps g k m = some ((), m₁)) : steps g (k + 1) m = g k m₁ := by
  show (steps g k m).bind (fun r => g k r.2) = _
  rw [h]; rfl

theorem readLE_getLsbD (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (n j : Nat) :
    (readLE mem a n).getLsbD j = (decide (j < 8 * n) && (mem (a + .ofNat 64 (j / 8))).getLsbD (j % 8)) := by
  induction n generalizing a j with
  | zero => simp [readLE]
  | succ n ih =>
    simp only [readLE, BitVec.getLsbD_append, ih]
    by_cases h : j < 8
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; omega
    · have e : a + 1 + .ofNat 64 ((j - 8) / 8) = a + .ofNat 64 (j / 8) := by
        rw [show j / 8 = 1 + (j - 8) / 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [ite_eq_right h, e, show (j - 8) % 8 = j % 8 by omega, show decide (j - 8 < 8 * n) = decide (j < 8 * (n + 1)) by simp only [decide_eq_decide]; omega]

theorem starts_succ (p : BitVec 64) (b k : Nat) : starts p b (k + 1) = starts p b k ++ [p + .ofNat 64 (k * b)] := by
  simp [starts, List.range_succ, Nat.mul_comm b k]

theorem writeZ_writeZ (m : Machine) : (m.writeZ T v).writeZ T v' = m.writeZ T v' := by
  simp only [Machine.writeZ, Machine.mk.injEq, true_and, and_true]
  funext i; split <;> rfl

theorem writeZ_self (m : Machine) : m.writeZ T (m.z T) = m := by
  cases m; simp only [Machine.writeZ, Machine.mk.injEq, true_and, and_true]
  funext i; split <;> simp_all

/-- `R` has the first `k` elements of `D`, then the old `Z` up to the width `w`, then zeros. -/
structure Filled (R Z : BitVec 2048) (D : Nat → Bool) (w e k : Nat) : Prop where
  low : ∀ j < w, R.getLsbD j = if j < k * e then D j else Z.getLsbD j
  high : 0 < k → ∀ j, w ≤ j → R.getLsbD j = false

theorem Filled.start : Filled Z Z D w e 0 := ⟨fun j _ => by simp, fun h => by omega⟩

theorem Filled.next {y : BitVec e} (h : Filled R Z D w e k) (fits : (k + 1) * e ≤ w) (hw : w ≤ 2048)
    (hy : ∀ i < e, y.getLsbD i = D (k * e + i)) :
    Filled ((Sail.BitVec.updateSubrange' (R.setWidth w) (k * e) e y).setWidth 2048) Z D w e (k + 1) := by
  rw [Nat.succ_mul] at fits
  refine ⟨fun j hj => ?_, fun _ j hj => ?_⟩
  · rw [BitVec.getLsbD_setWidth, update_getLsbD _ _ _ fits, BitVec.getLsbD_setWidth, h.low j hj, Nat.succ_mul]
    simp only [show j < 2048 by omega, hj, decide_true, Bool.true_and]
    split
    · next r => rw [hy _ (by omega), ite_eq_left r.2, Nat.add_sub_cancel' r.1]
    · next r => split <;> split <;> first | rfl | omega
  · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ hj, Bool.and_false]

theorem Filled.done {v : BitVec w} (h : Filled R Z D w e k) (pos : 0 < k) (all : k * e = w) (hv : ∀ j < w, v.getLsbD j = D j) :
    R = v.setWidth 2048 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hw : j < w
  · rw [h.low j hw, hv j hw, all, ite_eq_left hw]
  · rw [h.high pos j (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

/-- Load element `e` of register `T`, `b` bytes from `p + e * b`. -/
def loadStep (p : BitVec 64) (T w b e : Nat) : ArmPilot.SailM Unit := do
  let x ← ArmPilot.V_read T w
  let y ← ArmPilot.Mem_read (p + .ofNat 64 (e * b)) b
  ArmPilot.V_set T w (Sail.BitVec.updateSubrange' x (e * (8 * b)) (8 * b) y)

theorem loadSteps {n : Nat} (pos : 0 < k) (all : k * b = n) (hw : 8 * n ≤ 2048) :
    steps (loadStep p T (8 * n) b) k = (do ArmPilot.V_set T (8 * n) (← ArmPilot.readGroup p n b k)) := by
  funext m
  let D := fun j => (readLE m.mem p n).getLsbD j
  have each : ∀ i ≤ k, ∃ R, Filled R (m.z T) D (8 * n) (8 * b) i ∧
      steps (loadStep p T (8 * n) b) i m = some ((), { m.writeZ T R with trace := m.trace ++ starts p b i }) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨_, .start, by rw [writeZ_self]; simp [steps, starts, Pure.pure, StateT.pure]⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, fill, run⟩ := ih (by omega)
      have fits : (i + 1) * b ≤ n := by rw [← all]; exact Nat.mul_le_mul_right b hi
      refine ⟨_, fill.next (y := readLE m.mem (p + .ofNat 64 (i * b)) b) (by rw [Nat.mul_left_comm]; omega) hw ?_, ?_⟩
      · intro j hj
        simp only [D, readLE_getLsbD, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [Nat.succ_mul] at fits
        rw [show i * (8 * b) = 8 * (i * b) by rw [Nat.mul_left_comm]]
        rw [show (8 * (i * b) + j) / 8 = i * b + j / 8 by omega, show (8 * (i * b) + j) % 8 = j % 8 by omega]
        simp [hj, show 8 * (i * b) + j < 8 * n by omega]
      · rw [steps_succ run, starts_succ, ← List.append_assoc]
        show _ = _
        simp only [loadStep, ArmPilot.V_read, ArmPilot.Mem_read, ArmPilot.V_set, Bind.bind, StateT.bind, Option.bind]
        simp [Machine.writeZ]
        funext q; split <;> rfl
  obtain ⟨R, fill, run⟩ := each k (by omega)
  rw [run]
  simp only [ArmPilot.readGroup, ArmPilot.V_set, Bind.bind, StateT.bind, Option.bind]
  rw [fill.done (v := readLE m.mem p n) pos (by rw [Nat.mul_left_comm, all]) (fun _ _ => rfl)]
  rfl

/-- Store element `e` of register `T`. -/
def storeStep (p : BitVec 64) (T w b e : Nat) : ArmPilot.SailM Unit := do
  let x ← ArmPilot.V_read T w
  ArmPilot.Mem_set (p + .ofNat 64 (e * b)) b (x.extractLsb' (e * (8 * b)) (8 * b))

theorem storeSteps {n : Nat} (all : k * b = n) (hw : 8 * n ≤ 2048) :
    steps (storeStep p T (8 * n) b) k = (do ArmPilot.writeGroup p n b k (← ArmPilot.V_read T (8 * n))) := by
  funext m
  have each : ∀ i ≤ k, steps (storeStep p T (8 * n) b) i m = some ((), { m with
      trace := m.trace ++ starts p b i
      mem := fun q => if (q - p).toNat < i * b then ((m.z T).setWidth (8 * n)).extractLsb' (8 * (q - p).toNat) 8 else m.mem q }) := by
    intro i
    induction i with
    | zero => exact fun _ => by simp [steps, starts, Pure.pure, StateT.pure]
    | succ i ih =>
      intro hi
      have fits : (i + 1) * b ≤ n := by rw [← all]; exact Nat.mul_le_mul_right b hi
      rw [steps_succ (ih (by omega)), starts_succ, ← List.append_assoc]
      simp only [storeStep, ArmPilot.V_read, ArmPilot.Mem_set, Bind.bind, StateT.bind, Option.bind]
      congr 3
      funext q
      rw [Nat.add_one_mul i b] at fits ⊢
      have off : (q - (p + .ofNat 64 (i * b))).toNat = ((q - p).toNat + (2 ^ 64 - i * b)) % 2 ^ 64 := by
        rw [← BitVec.sub_sub, BitVec.toNat_sub (q - p), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i * b < 2 ^ 64), Nat.add_comm]
      have bound := (q - p).isLt
      by_cases h : (q - p).toNat < i * b
      · have : ¬ (q - (p + .ofNat 64 (i * b))).toNat < b := by omega
        simp only [this, ite_false, h, ite_true, show (q - p).toNat < i * b + b by omega]
      · have e : (q - (p + .ofNat 64 (i * b))).toNat = (q - p).toNat - i * b := by omega
        by_cases h' : (q - p).toNat < i * b + b
        · simp only [e, show (q - p).toNat - i * b < b by omega, ite_true, h']
          apply BitVec.eq_of_getLsbD_eq
          intro j hj
          simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, show 8 * ((q - p).toNat - i * b) + j < 8 * b by omega]
          congr 1
          rw [Nat.mul_left_comm i 8 b]; omega
        · simp only [e, show ¬ (q - p).toNat - i * b < b by omega, ite_false, h, h']
  rw [each k (by omega), all]
  rfl

/-- Load element `e` of register `T` from `a`. -/
def loadAt (a : BitVec 64) (T w b e : Nat) : ArmPilot.SailM Unit := do
  let x ← ArmPilot.V_read T w
  let y ← ArmPilot.Mem_read a b
  ArmPilot.V_set T w (Sail.BitVec.updateSubrange' x (e * (8 * b)) (8 * b) y)

/-- Load element `e` of two registers. -/
def pairStep (p : BitVec 64) (T T₂ w b e : Nat) : ArmPilot.SailM Unit := do
  loadAt (p + .ofNat 64 (2 * e * b)) T w b e
  loadAt (p + .ofNat 64 ((2 * e + 1) * b)) T₂ w b e

theorem pairSteps {n : Nat} (other : T ≠ T₂) (hb : 0 < b) (pos : 0 < k) (all : k * b = n) (hw : 8 * n ≤ 2048) :
    steps (pairStep p T T₂ (8 * n) b) k = (do
      let data ← ArmPilot.readGroup p (2 * n) b (k * 2)
      ArmPilot.V_set T (8 * n) ((ArmPilot.unzip data (8 * b) k 0).setWidth (8 * n))
      ArmPilot.V_set T₂ (8 * n) ((ArmPilot.unzip data (8 * b) k 1).setWidth (8 * n))) := by
  funext m
  obtain ⟨D, hD⟩ : ∃ D : Nat → Nat → Bool, ∀ s j, D s j =
    (readLE m.mem p (2 * n)).getLsbD ((2 * (j / (8 * b)) + s) * (8 * b) + j % (8 * b)) := ⟨_, fun _ _ => rfl⟩
  have data : ∀ i < k, ∀ s < 2, ∀ j < 8 * b, (readLE m.mem (p + .ofNat 64 ((2 * i + s) * b)) b).getLsbD j = D s (i * (8 * b) + j) := by
    intro i hi s hs j hj
    have fits : (2 * i + s + 1) * b ≤ 2 * n := by rw [← all, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right b (by omega)
    rw [Nat.succ_mul] at fits
    have div : (i * (8 * b) + j) / (8 * b) = i := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_one_mul i (8 * b)]; omega)
    have mod : (i * (8 * b) + j) % (8 * b) = j := by rw [Nat.mod_eq_sub_mul_div, div, Nat.mul_comm]; omega
    simp only [hD, div, mod, readLE_getLsbD, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [Nat.mul_left_comm (2 * i + s) 8 b, show (8 * ((2 * i + s) * b) + j) / 8 = (2 * i + s) * b + j / 8 by omega,
      show (8 * ((2 * i + s) * b) + j) % 8 = j % 8 by omega]
    simp [hj, show 8 * ((2 * i + s) * b) + j < 8 * (2 * n) by omega]
  have each : ∀ i ≤ k, ∃ R R₂, Filled R (m.z T) (D 0) (8 * n) (8 * b) i ∧ Filled R₂ (m.z T₂) (D 1) (8 * n) (8 * b) i ∧
      steps (pairStep p T T₂ (8 * n) b) i m = some ((), { (m.writeZ T R).writeZ T₂ R₂ with trace := m.trace ++ starts p b (i * 2) }) := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨_, _, .start, .start, ?_⟩
      rw [writeZ_self, writeZ_self]; simp [steps, starts, Pure.pure, StateT.pure]
    | succ i ih =>
      intro hi
      obtain ⟨R, R₂, fill, fill₂, run⟩ := ih (by omega)
      have fits : (i + 1) * (8 * b) ≤ 8 * n := by rw [Nat.mul_left_comm, ← all]; exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right b hi)
      have d₁ := data i hi 0 (by omega)
      have d₂ := data i hi 1 (by omega)
      have f₁ := Filled.next (e := 8 * b) (w := 8 * n) (k := i) fill fits hw d₁
      have f₂ := Filled.next (e := 8 * b) (w := 8 * n) (k := i) fill₂ fits hw d₂
      refine ⟨_, _, f₁, f₂, ?_⟩
      rw [steps_succ run, Nat.add_one_mul i 2, starts_succ, starts_succ, List.append_assoc]
      simp only [pairStep, loadAt, ArmPilot.V_read, ArmPilot.Mem_read, ArmPilot.V_set, Bind.bind, StateT.bind, Option.bind]
      refine congrArg (fun m => some ((), m)) ?_
      simp only [Machine.writeZ, Machine.mk.injEq, true_and, other, Ne.symm other, ite_true, ite_false, Nat.mul_comm i 2, Nat.add_zero, List.append_assoc]
      refine ⟨?_, by simp⟩
      funext q
      by_cases h : q = T₂ <;> by_cases h' : q = T <;> simp only [h, h', other, Ne.symm other, ite_true, ite_false]
  obtain ⟨R, R₂, fill, fill₂, run⟩ := each k (by omega)
  have value : ∀ s, ∀ j < 8 * n, ((ArmPilot.unzip (readLE m.mem p (2 * n)) (8 * b) k s).setWidth (8 * n)).getLsbD j = D s j := by
    intro s j hj
    have hj' : j < 8 * b * (k - 1 + 1) := by rw [Nat.sub_add_cancel pos, Nat.mul_assoc, Nat.mul_comm b k, all]; exact hj
    have : j % (8 * b) < 8 * b := Nat.mod_lt _ (by omega)
    rw [BitVec.getLsbD_setWidth, ArmPilot.unzip, lanes_getLsbD _ _ _ hj', BitVec.getLsbD_extractLsb']
    simp [hj, this, hD]
  rw [run]
  simp only [ArmPilot.readGroup, ArmPilot.V_set, Bind.bind, StateT.bind, Option.bind]
  have whole : k * (8 * b) = 8 * n := by rw [Nat.mul_left_comm, all]
  rw [fill.done pos whole (value 0), fill₂.done pos whole (value 1)]
  rfl

end Trial
