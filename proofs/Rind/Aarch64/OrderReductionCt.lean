module
public import Rind.Aarch64.Release.OrderReduction
@[expose] public section

/-!
Constant time of both inline order reductions, on the words extracted by
admin/aarch64-words. Only the input and output pointers are public. No
assumption about the limbs, flags, other registers, or memory separation.
-/

namespace rind.aarch64.orderReduction
open ArmPilot release

private abbrev Addr := BitVec 64

/-- Two eight-byte accesses for each pair. Any other instruction has to
prove it made no access. -/
private def accesses (w : BitVec 32) (dst src : Addr) : List Addr :=
  match dispatch w with
  | some (.ldp _ _ _ off ..) =>
    let p := src + (sign_extend off 64 <<< 3)
    [p, p + 8]
  | some (.stp _ _ _ off ..) =>
    let p := dst + (sign_extend off 64 <<< 3)
    [p, p + 8]
  | _ => []

private def Fixed (w : BitVec 32) : Prop :=
  ∀ s : Machine, (step execute w s).map (fun b => (b.pc, b.x 0, b.x 1, b.trace)) =
    some (s.pc + 4, s.x 0, s.x 1, ((accesses w (s.x 0) (s.x 1)).foldl (fun t p => t ++ [p]) s.trace))

private theorem log_eq (xs acc : List Addr) :
    xs.foldl (fun t p => t ++ [p]) acc = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons, ih, List.append_assoc]; rfl

private def pcs (p : Addr) : Nat → List Addr
  | 0 => []
  | n + 1 => p :: pcs (p + 4) n

private theorem runs (im : Image) (s : Machine) (ws : List (BitVec 32))
    (loaded : im.HoldsPiece s.pc (.words ws)) (fixed : ∀ w ∈ ws, Fixed w) :
    ∃ z, im.Runs s (pcs s.pc ws.length) z ∧ z.pc = s.pc + .ofNat 64 (4 * ws.length) ∧
      z.trace = s.trace ++ ws.flatMap (fun w => accesses w (s.x 0) (s.x 1)) := by
  induction ws generalizing s with
  | nil => exact ⟨s, rfl, by simp, by simp⟩
  | cons w ws ih =>
    have fetch := loaded 0 w rfl
    simp at fetch
    obtain ⟨b, ok, eq⟩ := Option.map_eq_some_iff.mp (fixed w (by simp) s)
    simp only [Prod.mk.injEq, log_eq] at eq
    obtain ⟨pc, dst, src, data⟩ := eq
    have rest : im.HoldsPiece b.pc (.words ws) := by
      intro i v h
      have next := loaded (i+1) v h
      rw [Nat.mul_succ, Nat.add_comm (4*i), BitVec.ofNat_add, ← BitVec.add_assoc] at next
      rw [pc]
      exact next
    obtain ⟨z, run, final, trace⟩ := ih b rest (fun v hv => fixed v (List.mem_cons_of_mem _ hv))
    refine ⟨z, ⟨rfl, w, b, fetch, ok, ?_⟩, ?_, ?_⟩
    · rwa [pc] at run
    · rw [final, pc, List.length_cons, Nat.mul_succ, Nat.add_comm (4*ws.length), BitVec.ofNat_add,
        ← BitVec.add_assoc]
      rfl
    · rw [trace, data, dst, src, List.flatMap_cons, List.append_assoc]

def Public (a b : Machine) : Prop := a.x 0 = b.x 0 ∧ a.x 1 = b.x 1

private theorem block (ws : List (BitVec 32)) (fixed : ∀ w ∈ ws, Fixed w) :
    Code.ConstantTime { body := [.words ws], inline := true } (fun _ => True) Public := by
  intro im a b loaded pc _ _ pub
  have ha : im.HoldsPiece a.pc (.words ws) := loaded.body.1
  obtain ⟨x, rx, px, tx⟩ := runs im a ws ha fixed
  obtain ⟨y, ry, py, ty⟩ := runs im b ws (by rwa [pc]) fixed
  rw [pc] at ry
  rw [← pub.1, ← pub.2] at ty
  refine ⟨_, _, x, y, ⟨rx, ?_⟩, ⟨ry, ?_⟩, tx, ty⟩
  · simpa [Code.exit, Code.size, Piece.size] using px
  · simpa [Code.exit, Code.size, Piece.size] using py

-- Reduce on a fresh symbolic state for each instruction. CSEL reads the
-- carry flag. Check both selections without assuming the flags agree.
private theorem cc (s : Machine) :
    (ConditionHolds 3).run s = some (!(s.nzcv.extractLsb' 1 1 == 1#1), s) := by rfl

private theorem select (w : BitVec 32)
    (h : dispatch w = some (.csel (w.extractLsb' 0 5) (w.extractLsb' 5 5) 0 3 (w.extractLsb' 16 5) 0 1))
    (n : (w.extractLsb' 5 5).toNat ≠ 31) (m : (w.extractLsb' 16 5).toNat ≠ 31)
    (d : (w.extractLsb' 0 5).toNat ≠ 31) (z : 0 ≠ (w.extractLsb' 0 5).toNat)
    (o : 1 ≠ (w.extractLsb' 0 5).toNat) : Fixed w := by
  intro s
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, execute, run,
    decode_csel_aarch64_instrs_integer_conditional_select, execute_aarch64_instrs_integer_conditional_select,
    StateT.run_bind, cc, accesses]
  have keep (v : Addr) :
      some (s.pc + 4, (s.writeX (w.extractLsb' 0 5).toNat v).x 0,
        (s.writeX (w.extractLsb' 0 5).toNat v).x 1, s.trace) =
      some (s.pc + 4, s.x 0, s.x 1, s.trace) := by
    simp only [Machine.writeX, ite_eq_right z, ite_eq_right o]
  cases (s.nzcv.extractLsb' 1 1 == 1#1) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      X_read, X_set, beq_iff_eq, ite_eq_right d, ite_eq_right n, ite_eq_right m]
  · exact keep (s.x (w.extractLsb' 5 5).toNat)
  · exact keep (s.x (w.extractLsb' 16 5).toNat)

local macro "fixed_words" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  repeat' apply And.intro
  all_goals first | (intro s; rfl) | (apply select <;> first | rfl | decide +kernel)))

set_option maxHeartbeats 1000000 in
theorem n256_constant_time : bignum_mod_n256.bignum_mod_n256.ConstantTime (fun _ => True) Public := by
  unfold bignum_mod_n256.bignum_mod_n256
  apply block
  fixed_words

set_option maxHeartbeats 1000000 in
theorem n384_constant_time : bignum_mod_n384.bignum_mod_n384.ConstantTime (fun _ => True) Public := by
  unfold bignum_mod_n384.bignum_mod_n384
  apply block
  fixed_words

end rind.aarch64.orderReduction
