module
public import ArmPilot.Permute
public import ArmPilot.CopyWords
public import ArmPilot.Saturation

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 300000
set_option maxRecDepth 4096

private def writeResult (a : Machine) (d : VReg) (v : SailM (BitVec 128)) :=
  ((do V_set d.index 128 ((← v).setWidth 128) : SailM Unit).run a).map Prod.snd

private theorem result {s a} (h : Related s a) (d : VReg) (v : BitVec 128) :
    Result (s.setV d v) a (a.writeZ d.index (v.setWidth 2048)) [] := by
  have hv := h.setV d (v.setWidth 2048)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hv
  exact hv

private def halfResult (op : VMulHOp) (acc x : BitVec 128) (y : Nat → BitVec 16) : SailM (BitVec 128) :=
  let a i := acc.extractLsb' (i * 16) 16
  let b i := x.extractLsb' (i * 16) 16
  let p i := BitVec.ofNat 16 ((b i).toNat * (y i).toNat)
  match op with
  | .mul => pure (lanes p 7)
  | .mla => pure (lanes (fun i => a i + p i) 7)
  | .mls => pure (lanes (fun i => a i - p i) 7)
  | .sqdmulh => checkedLanes (fun i => doubleHigh false (b i) (y i)) 8
  | .sqrdmulh => checkedLanes (fun i => doubleHigh true (b i) (y i)) 8

private theorem checked8 (f : Nat → Option (BitVec 16)) (h : (List.range 8).all fun i => (f i).isSome) :
    checkedLanes f 8 = pure (ofVHalves fun i => (f i).getD 0) := by
  rw [checkedLanes, ite_eq_left h, ← pack_halves]

private theorem read_run (n w : Nat) (a : Machine) :
    (V_read n w).run a = some ((a.z n).setWidth w, a) := rfl

private theorem half_ok (op : VMulHOp) (acc x : BitVec 128) (y : Nat → BitVec 16) :
    let f i := op.lane (vhalf acc i) (vhalf x i) (y i)
    ((List.range 8).all fun i => (f i).isSome) →
    halfResult op acc x y = pure (ofVHalves fun i => (f i).getD 0) := by
  have prod (u v : BitVec 16) : BitVec.ofNat 16 (u.toNat*v.toNat) = u*v := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases op <;> simp only [halfResult, VMulHOp.lane, prod, vhalf, Nat.mul_comm 16, high16,
    Option.getD_some, pack_halves]
  all_goals intro h; first | exact True.intro | exact checked8 _ h

private theorem halves_run (op : VMulHOp) (d n m : VReg) (a : Machine) :
    execute (halfFields op d n m) a =
      writeResult a d (halfResult op ((a.z d.index).setWidth 128) ((a.z n.index).setWidth 128)
        fun i => ((a.z m.index).setWidth 128).extractLsb' (i*16) 16) := by
  cases op <;> simp only [execute, run, halfFields, vec_nat,
    decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
    decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
    decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd]
  all_goals simp [-Option.map_bind,
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
    read_run, halfResult, writeResult] <;> rfl

private theorem indexed_run (op : VMulHOp) (d n m : VReg) (i : Nat) (a : Machine)
    (h : m.index < 16 ∧ i < 8) :
    execute (indexedFields op d n m i) a =
      writeResult a d (halfResult op ((a.z d.index).setWidth 128) ((a.z n.index).setWidth 128)
        fun _ => vhalf ((a.z m.index).setWidth 128) i) := by
  let top := BitVec.ofNat 1 (i / 4)
  let idx := top ++ BitVec.ofNat 1 (i / 2 % 2) ++ BitVec.ofNat 1 (i % 2)
  let reg := 0#1 ++ BitVec.ofNat 4 m.index
  let w := if top == 1#1 then 128 else 64
  have rm : reg.toNat = m.index := by
    simp [reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  have ix : idx.toNat = i := by
    simp only [idx, top, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
    omega
  have fits : i * 16 + 16 ≤ w := by
    unfold w
    split
    · omega
    · rename_i low
      have ne : i/4 ≠ 1 := by intro eq; simp [top, eq] at low
      omega
  have read : vhalf ((a.z m.index).setWidth 128) i =
      ((a.z reg.toNat).setWidth w).extractLsb' (idx.toNat * 16) 16 := by
    rw [vhalf, rm, ix, Nat.mul_comm, BitVec.extractLsb'_setWidth_of_le fits,
      BitVec.extractLsb'_setWidth_of_le (by omega)]
  rw [read]
  cases op <;> simp only [execute, run, indexedFields, vec_nat,
    decode_mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int,
    decode_mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int,
    decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd]
  all_goals simp [-Option.map_bind, idx, reg, w, top,
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int,
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int,
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd,
    read_run, halfResult, writeResult]

theorem mulH_refines (op : VMulHOp) (d n m : VReg) :
    Refines execute (.vop (.mulH op d n m)) ∧
    ∀ i, m.index < 16 ∧ i < 8 → Refines execute (.vop (.mulHE op d n m i)) := by
  constructor
  · apply ((misc_words d n m).2.2.2.2 op).refines (by cases op <;> rfl)
    intro s a t h _ ok
    simp only [exec, VOp.eval] at ok
    split at ok <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at ok
    rename_i good
    subst t
    refine ⟨_, ?_, result h d _⟩
    rw [halves_run, h.low, h.low, h.low]
    rw [show (fun i => (s.v m).extractLsb' (i*16) 16) = vhalf (s.v m) by funext i; rw [Nat.mul_comm]; rfl]
    rw [half_ok op _ _ (vhalf (s.v m)) good]
    rfl
  · intro i hi
    apply (indexed_word op d n m i hi).refines (by cases op <;> rfl)
    intro s a t h _ ok
    simp only [exec, VOp.eval, hi.1, hi.2, true_and] at ok
    split at ok <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at ok
    rename_i good
    subst t
    refine ⟨_, ?_, result h d _⟩
    rw [indexed_run _ _ _ _ _ _ hi, h.low, h.low, h.low, half_ok op _ _ (fun _ => vhalf (s.v m) i) good]
    rfl

private def wordLanes (r : Bool) (x y : BitVec 128) :=
  fun i => doubleHigh r (vword x i) (vword y i)

private theorem word_run (d n m : VReg) (a : Machine) (r : Bool) :
    let fields := if r then Fields.sqrdm (vec d) (vec n) (vec m) 2 1 1
      else Fields.sqdm (vec d) (vec n) (vec m) 2 0 1
    execute fields a =
      writeResult a d (checkedLanes (wordLanes r ((a.z n.index).setWidth 128) ((a.z m.index).setWidth 128)) 4) := by
  have lane (x : BitVec 128) (i : Nat) : vword x i = x.extractLsb' (i*32) 32 := by rw [vword, Nat.mul_comm]
  unfold wordLanes
  cases r <;> simp only [execute, run, vec_nat, Bool.false_eq_true, ↓reduceIte,
    decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd]
  all_goals simp [-Option.map_bind,
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
    read_run, writeResult, lane]

private theorem checked4 (f : Nat → Option (BitVec 32)) {x y z w}
    (h₀ : f 0 = some x) (h₁ : f 1 = some y) (h₂ : f 2 = some z) (h₃ : f 3 = some w) :
    checkedLanes f 4 = pure (ofVWords x y z w) := by
  have ok : (List.range 4).all fun i => (f i).isSome := by
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp [h₀, h₁, h₂, h₃]
  rw [checkedLanes, ite_eq_left ok]
  change pure (lanes (fun i => (f i).getD 0) 3) = _
  rw [pack_words, h₀, h₁, h₂, h₃]
  rfl

theorem sqdmulh_refines (d n m : VReg) : Refines execute (.vop (.sqdmulh d n m)) := by
  apply (misc_words d n m).2.2.1.refines rfl
  intro s a t h _ ok
  simp only [exec, VOp.eval] at ok
  split at ok <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at ok
  rename_i x y z w hx hy hz hw
  subst t
  refine ⟨_, ?_, result h d _⟩
  have eq : wordLanes false (s.v n) (s.v m) =
      fun i => sqdmulhLane (vword (s.v n) i) (vword (s.v m) i) := by
    funext i
    simp [wordLanes, high32, sqdmulhLane]
  have run := word_run d n m a false
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  rw [run, h.low, h.low, eq, checked4 _ hx hy hz hw]
  rfl

theorem sqrdmulhS_refines (d n m : VReg) : RindRefines execute (.sqrdmulhS d n m) := by
  apply (misc_words d n m).2.2.2.1.refines rfl
  intro s a t h ok
  let f := wordLanes true (s.vg.v n) (s.vg.v m)
  have eq : Rind.AArch64.sqrdmulhS (s.vg.v n) (s.vg.v m) =
      (do return ofVWords (← f 0) (← f 1) (← f 2) (← f 3)) := by
    simp only [Rind.AArch64.sqrdmulhS, f, wordLanes, high32, ↓reduceIte]
  simp only [Rind.AArch64.exec, eq, Option.bind_eq_bind] at ok
  cases hx : f 0 <;> simp only [hx, Option.bind_some, Option.bind_none, Option.map_none, reduceCtorEq] at ok
  cases hy : f 1 <;> simp only [hy, Option.bind_some, Option.bind_none, Option.map_none, reduceCtorEq] at ok
  cases hz : f 2 <;> simp only [hz, Option.bind_some, Option.bind_none, Option.map_none, reduceCtorEq] at ok
  cases hw : f 3 <;> simp [hw] at ok
  subst t
  refine ⟨_, ?_, liftResult h (result h.toRelated d _)⟩
  have run := word_run d n m a true
  simp only [↓reduceIte] at run
  rw [run, h.low, h.low, checked4 f hx hy hz hw]
  rfl

end ArmPilot
