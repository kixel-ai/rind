module
public import ArmPilot.Transfer
public import ArmPilot.GroupWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG VG.AArch64

private theorem next (t : VReg) : (t.index + 1) % 32 = t.succ.index := by cases t <;> decide

private theorem join (p : Addr) (bytes n m : Nat) :
    elements p bytes (n + m) =
      elements p bytes n ++ elements (p + BitVec.ofNat 64 (bytes*n)) bytes m := by
  simp only [elements, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.mul_add,
    BitVec.ofNat_add, BitVec.add_assoc]

private theorem first_block (p : Addr) (a : VArr) (k : Nat) :
    let bytes := a.esize / 8
    let count := 128 / a.esize
    elements p bytes (count * (k+1)) =
      elements p bytes count ++ elements (p+16) bytes (count*k) := by
  have width : a.esize / 8 * (128 / a.esize) = 16 := by cases a <;> decide
  dsimp only
  rw [Nat.mul_succ, Nat.add_comm, join, width]
  rfl

private theorem readVector {s a} (h : Related s a) (t : VReg) (x : BitVec 128) (xs : List Addr) :
    Result (s.setV t x) a { a.writeZ t.index (x.setWidth 2048) with trace := a.trace ++ xs } xs := by
  have r := h.setV t (x.setWidth 2048)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at r
  exact ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem chain {s g a b c xs ys} (one : Result s a b xs) (two : Result g b c ys) :
    Result g a c (xs ++ ys) :=
  ⟨two.toRelated, ⟨two.x18.trans one.x18, two.vl.trans one.vl, two.pc.trans one.pc,
    by rw [two.trace, one.trace, List.append_assoc]⟩, two.x29.trans one.x29⟩

private theorem blocks {s a g} (h : Related s a) (p : Addr) (arr : VArr) (t : VReg) (k : Nat)
    (op : MemOp)
    (ok : (match op with
      | .MemOp_LOAD => Rind.AArch64.ldVecs s p t k
      | .MemOp_STORE => Rind.AArch64.stVecs s p t k) = some g) :
    let bytes := arr.esize / 8
    let count := 128 / arr.esize
    ∃ b, (vectorBlocks op p 16 bytes count t.index k).run a = some ((), b) ∧
      Result g a b (elements p bytes (count*k)) := by
  intro bytes count
  induction k generalizing s a p t with
  | zero =>
    have eq : s = g := by cases op <;> exact Option.some.inj ok
    subst g
    exact ⟨a, rfl, ⟨h, ⟨rfl, rfl, rfl, by simp [elements]⟩, rfl⟩⟩
  | succ k ih =>
    rw [first_block]
    cases op with
    | MemOp_LOAD =>
      simp only [Rind.AArch64.ldVecs, State.load, Option.bind_eq_some_iff,
        Option.ite_none_right_eq_some, Option.some.injEq] at ok
      obtain ⟨_, ⟨_, rfl⟩, ok⟩ := ok
      have one := readVector h t (s.mem.read p 16) (elements p bytes count)
      obtain ⟨c, run, two⟩ := ih one.toRelated (p+16) t.succ ok
      refine ⟨c, ?_, chain one two⟩
      rw [vectorBlocks, next]
      rw [← h.mem] at run
      exact run
    | MemOp_STORE =>
      simp only [Rind.AArch64.stVecs, State.store, Option.bind_eq_some_iff,
        Option.ite_none_right_eq_some, Option.some.injEq] at ok
      obtain ⟨_, ⟨_, rfl⟩, ok⟩ := ok
      let m := s.mem.write p 16 (s.v t)
      have one : Result { s with mem := m } a
          { a with mem := m, trace := a.trace ++ elements p bytes count } (elements p bytes count) :=
        ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨c, run, two⟩ := ih one.toRelated (p+16) t.succ ok
      refine ⟨c, ?_, chain one two⟩
      rw [vectorBlocks, next]
      simp only [m, ← h.mem, ← h.low] at run
      exact run

private theorem copied (v : BitVec 32) :
    ofVWords v v v v = (lanes (fun _ => v) (4 - 1)).setWidth (8*4*4) := by
  simp [ofVWords, lanes]
  bv_decide

private theorem reps {s a g} (h : Related s a) (p : Addr) (t : VReg) (k : Nat)
    (ok : Rind.AArch64.ldReps s p t k = some g) :
    ∃ b, (replicateLoads p 4 4 t.index k).run a = some ((), b) ∧ Result g a b (elements p 4 k) := by
  induction k generalizing s a p t with
  | zero =>
    have eq : s = g := Option.some.inj ok
    subst g
    exact ⟨a, rfl, ⟨h, ⟨rfl, rfl, rfl, by simp [elements]⟩, rfl⟩⟩
  | succ k ih =>
    simp only [Rind.AArch64.ldReps, State.load, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨_, ⟨_, rfl⟩, ok⟩ := ok
    let v := s.mem.read p 4
    have one := readVector h t (ofVWords v v v v) [p]
    obtain ⟨c, run, two⟩ := ih one.toRelated (p+4) t.succ ok
    have xs : elements p 4 (k+1) = [p] ++ elements (p+4) 4 k := by
      rw [Nat.add_comm, join, show elements p 4 1 = [p] by simp [elements, List.range_succ]]
      rfl
    rw [xs]
    refine ⟨c, ?_, chain one two⟩
    rw [replicateLoads, next]
    simp only [copied, v, ← h.mem] at run
    exact run

private def finish (a : Machine) (n : Reg) (post : Bool) (off : BitVec 64) (act : SailM Unit) :=
  let cmd : SailM Unit := do
    act
    if post then X_set n.index 64 (a.x n.index + off)
  (cmd.run a).map Prod.snd

private theorem completed {a b s g xs} {act : SailM Unit} (h : Related s a)
    (ok : act.run a = some ((), b)) (r : Result g a b xs) (n : Reg) (post : Bool) (k : Nat) :
    ∃ c, finish a n post (BitVec.ofNat 64 (16*k)) act = some c ∧
      Result (Rind.AArch64.advance g n (s.gpr n) k post) a c xs := by
  simp only [finish, StateT.run_bind, ok, X_set, normal, h.gpr]
  cases post
  · exact ⟨_, rfl, r⟩
  · exact ⟨_, rfl, update r n _⟩

private theorem opcode (k : Nat) (h : 1 ≤ k ∧ k ≤ 4) :
    ∃ op, Rind.AArch64.ldstOpcode k = some op ∧ op < 2^4 := by
  rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, by decide⟩

private theorem multiple (a : Machine) (n : Reg) (t : VReg) (sz k : Nat) (post tag : Bool) (dir : MemOp) :
    ((execute_aarch64_instrs_memory_vector_multiple_no_wb 128 (128 / sz) sz 31 dir n.index
      false k 1 t.index tag post).run a).map Prod.snd =
      finish a n post (BitVec.ofNat 64 (16*k))
        (vectorBlocks dir (a.x n.index) 16 (sz / 8) (128 / sz) t.index k) := by
  simp only [execute_aarch64_instrs_memory_vector_multiple_no_wb, finish, X_read, X_set, normal,
    Nat.mul_one, Nat.mul_comm k 16]
  cases post <;> rfl

set_option maxHeartbeats 1000000 in
private theorem block_run (a : Machine) (n : Reg) (t : VReg) (arr : VArr) (k op : Nat)
    (h : Rind.AArch64.ldstOpcode k = some op) (post : Bool) :
    let sz := BitVec.ofNat 2 (Enc.vsize arr)
    let o := BitVec.ofNat 4 op
    let act := fun dir => finish a n post (BitVec.ofNat 64 (16*k))
      (vectorBlocks dir (a.x n.index) 16 (arr.esize / 8) (128 / arr.esize) t.index k)
    execute (if post then .ld1Post (vec t) (reg n) sz o 31 1 1 else .ld1 (vec t) (reg n) sz o 1 1) a =
      act .MemOp_LOAD ∧
    execute (if post then .st1Post (vec t) (reg n) sz o 31 0 1 else .st1 (vec t) (reg n) sz o 0 1) a =
      act .MemOp_STORE := by
  have size : 8 <<< (BitVec.ofNat 2 (Enc.vsize arr)).toNat = arr.esize := by cases arr <;> decide
  unfold Rind.AArch64.ldstOpcode at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst op
  all_goals
    cases post <;> constructor <;>
      simp only [Bool.false_eq_true, ↓reduceIte, execute, run,
        decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
        decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
        size, reg_nat, vec_nat, pure_bind, Nat.reduceBNe, Bool.and_false]
    all_goals exact multiple a n t arr.esize _ _ _ _

theorem blocks_refine (k : Nat) (arr : VArr) (t : VReg) (n : Reg) (post : Bool) (hl : 1 ≤ k ∧ k ≤ 4) :
    RindRefines execute (.ld1 k arr t n post) ∧ RindRefines execute (.st1 k arr t n post) := by
  obtain ⟨op, enc, lt⟩ := opcode k hl
  obtain ⟨l, lp, st, sp⟩ := block_words t n arr k op enc lt
  let sz := BitVec.ofNat 2 (Enc.vsize arr)
  let o := BitVec.ofNat 4 op
  have load : RindDecodes (.ld1 k arr t n post)
      (if post then .ld1Post (vec t) (reg n) sz o 31 1 1 else .ld1 (vec t) (reg n) sz o 1 1) := by
    cases post <;> assumption
  have store : RindDecodes (.st1 k arr t n post)
      (if post then .st1Post (vec t) (reg n) sz o 31 0 1 else .st1 (vec t) (reg n) sz o 0 1) := by
    cases post <;> assumption
  refine ⟨load.refines (by cases post <;> rfl) ?_, store.refines (by cases post <;> rfl) ?_⟩
  all_goals
    intro s a u h ok
    simp only [Rind.AArch64.exec, ite_eq_left hl, Option.map_eq_some_iff] at ok
    obtain ⟨g, ok, rfl⟩ := ok
  · obtain ⟨_, run, r⟩ := blocks h.toRelated (s.vg.gpr n) arr t k .MemOp_LOAD ok
    obtain ⟨b, e, res⟩ := completed h.toRelated run r n post k
    rw [← h.gpr] at e
    rw [ld1_trace]
    exact ⟨b, (block_run a n t arr k op enc post).1.trans e, liftResult h res⟩
  · obtain ⟨_, run, r⟩ := blocks h.toRelated (s.vg.gpr n) arr t k .MemOp_STORE ok
    obtain ⟨b, e, res⟩ := completed h.toRelated run r n post k
    rw [← h.gpr] at e
    rw [st1_trace]
    exact ⟨b, (block_run a n t arr k op enc post).2.trans e, liftResult h res⟩

theorem replicated (t : VReg) (n : Reg) (post : Bool) :
    RindRefines execute (.ld4r t n post) := by
  obtain ⟨_, _, _, _, l, lp⟩ := structure_words t n .s4
  have word : RindDecodes (.ld4r t n post)
      (if post then .ld4rPost (vec t) (reg n) 2 0 7 31 1 1 1 else .ld4r (vec t) (reg n) 2 0 7 0 1 1 1) := by
    cases post <;> assumption
  apply word.refines (by cases post <;> rfl)
  intro s a u h ok
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at ok
  obtain ⟨g, ok, rfl⟩ := ok
  obtain ⟨_, run, r⟩ := reps h.toRelated (s.vg.gpr n) t 4 ok
  obtain ⟨b, e, res⟩ := completed h.toRelated run r n post 1
  rw [← h.gpr] at e
  refine ⟨b, ?_, liftResult h res⟩
  simp only [finish, X_set, normal] at e
  cases post <;> simp only [Bool.false_eq_true, ↓reduceIte, execute, ArmPilot.run,
    decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
    decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
    execute_aarch64_instrs_memory_vector_single_no_wb, reg_nat, vec_nat, X_read, X_set, normal] <;> exact e

theorem load_d (t : VReg) (n : Reg) (post : Bool) :
    RindRefines execute (.ld1D t n post) := by
  obtain ⟨l, lp, _⟩ := structure_words t n .d2
  have word : RindDecodes (.ld1D t n post)
      (if post then .ld1Post (vec t) (reg n) 3 7 31 1 0 else .ld1 (vec t) (reg n) 3 7 1 0) := by
    cases post <;> assumption
  apply word.refines (by cases post <;> rfl)
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n
  have r := readVector h.toRelated t ((s.vg.mem.read p 8).setWidth 128) [p]
  cases post
  case' false => refine ⟨_, ?_, liftResult h r⟩
  case' true => refine ⟨_, ?_, liftResult h (update r n (p+8))⟩
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, execute, run,
      decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
      decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
      execute_aarch64_instrs_memory_vector_multiple_no_wb, reg_nat, vec_nat, X_read, X_set, normal,
      p, ← h.gpr, ← h.mem, show ∀ x : BitVec 64, (x.setWidth 128).setWidth 2048 = x.setWidth 2048 by
        intro x; simp]
    rw [← show starts (a.x n.index) 8 1 = [a.x n.index] by simp [starts, List.range_succ]]
    rfl

theorem store_bytes (t : VReg) (n : Reg) : RindRefines execute (.st1B8Post t n) := by
  apply (structure_words t n .b16).2.2.1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n
  let m := s.vg.mem.write p 8 (Rind.AArch64.dreg s.vg t)
  let xs := elements p 1 8
  have r : Result { s.vg with mem := m } a { a with mem := m, trace := a.trace ++ xs } xs :=
    ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [accesses, Rind.AArch64.addrs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨_, ?_, liftResult h (update r n (p+8))⟩
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
    execute_aarch64_instrs_memory_vector_multiple_no_wb, reg_nat, vec_nat, X_read, X_set, normal,
    m, p, xs, ← h.gpr, ← h.mem, Rind.AArch64.dreg, ← h.low,
    BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 128 by decide)]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem split_lanes (arr : VArr) (x : BitVec 256) :
    let lo := x.extractLsb' 0 128
    let hi := x.extractLsb' 128 128
    (unzip x arr.esize (128 / arr.esize) 0).setWidth 128 = VPermOp.uzp1.eval arr lo hi ∧
    (unzip x arr.esize (128 / arr.esize) 1).setWidth 128 = VPermOp.uzp2.eval arr lo hi := by
  cases arr <;> simp [unzip, lanes, VArr.esize, VPermOp.eval, VArr.lanes, VArr.ofLanes, vbyte, vhalf,
    vword, vdword, ofVBytes, ofVHalves, ofVWords, ofVDwords, List.range_succ] <;> bv_decide

theorem interleaved (arr : VArr) (t : VReg) (n : Reg) :
    RindRefines execute (.ld2Post arr t n) := by
  apply (structure_words t n arr).2.2.2.1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n
  let x := s.vg.mem.read p 32
  let v := fun part => (unzip x arr.esize (128 / arr.esize) part).setWidth 128
  let xs := elements p (arr.esize / 8) (128 / arr.esize * 2)
  have one := readVector h.toRelated t (v 0) xs
  have two := one.toRelated.setV t.succ ((v 1).setWidth 2048)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at two
  have both := chain one two
  rw [List.append_nil] at both
  rw [ld2_trace, ← (split_lanes arr x).1, ← (split_lanes arr x).2]
  refine ⟨_, ?_, liftResult h (update both n (p + 32))⟩
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
    execute_aarch64_instrs_memory_vector_multiple_no_wb, reg_nat, vec_nat, X_read, X_set, normal,
    v, x, xs, p, ← h.gpr, ← h.mem, ← next]
  cases arr <;> rfl

end ArmPilot
