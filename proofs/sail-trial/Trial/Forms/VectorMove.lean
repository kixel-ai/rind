module
public import Trial.Vector
@[expose] public section

/-! Moves of elements within and between registers. -/

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem unzipExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) (hp : p ≤ 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_permute_unzip d D (k : Nat) w m n p)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_permute_unzip d D k w m n p) := by
  body
  obtain ⟨_, _, _, hD⟩ := h
  have two : 2 * k * w = D + D := by rw [Nat.mul_assoc, ‹k * w = D›]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> (widths; go)

/-- A step that writes two neighbouring elements. -/
scoped macro "pair" : tactic => `(tactic| (
  (with_reducible refine V_setPairs ‹_› ‹_› ‹_› ‹_› rfl ?_); intro i _ s
  simp (disch := fit) only [sail, elem_read', elem_set', pure_bind]
  refine Puts.pure (update_pair _ _ _ _ _ (by rw [← Nat.succ_mul]; exact fits ‹_› ‹_›)) rfl ?_
  first | rfl | (simp only [sail]; done) | fail))
macro_rules | `(tactic| go1) => `(tactic| pair)

theorem zipExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D (w + w) k) (hp : p = 0 ∨ p = 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_permute_zip d D w m n (k : Nat) p)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_permute_zip d D w m n k p) := by
  shape h
  have two : 2 * k * w = D := by rw [← ‹k * (w + w) = D›, ← Nat.two_mul, Nat.mul_left_comm k, Nat.mul_assoc]
  have w0 : 0 < w := by omega
  rcases hp with rfl | rfl <;> go

theorem transposeExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D (w + w) k) (hp : p = 0 ∨ p = 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_permute_transpose d D w m n (k : Nat) p)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_permute_transpose d D w m n k p) := by
  shape h
  have two : 2 * k * w = D := by rw [← ‹k * (w + w) = D›, ← Nat.two_mul, Nat.mul_left_comm k, Nat.mul_assoc]
  have w0 : 0 < w := by omega
  rcases hp with rfl | rfl <;> go

theorem dupExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_integer_dup d D (k : Nat) w n)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_integer_dup d D k w n) := by
  shape h
  go

theorem dupElementExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (hi : (i + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd d D (k : Nat) w I (i : Nat) n)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd d D k w I i n) := by
  shape h
  have := ‹0 < w›
  simp only [Nat.mul_comm w]
  rw [assert_pure (by simp at *; omega)]
  go

theorem insertExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hi : (i + 1) * w ≤ 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_integer_insert d 128 w (i : Nat) n)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_integer_insert d 128 w i n) := by
  body; widths
  simp only [Nat.mul_comm w]
  have : 0 < w := by omega
  go

theorem moveExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hD : D = 32 ∨ D = 64) (hwD : w ≤ D)
    (hi : (i + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_integer_move_unsigned d D w I (i : Nat) n)
    (ArmPilot.execute_aarch64_instrs_vector_transfer_integer_move_unsigned d D w I i n) := by
  body; widths
  have : 0 < w := by omega
  go

omit [Hooks] [El0] in
theorem extract_joined {x : BitVec u} (h : u = v) (e : n = D) :
    (((x.width! : BitVec v).extractLsb' lo n).width! : BitVec D) = x.extractLsb' lo D := by
  subst h e; simp only [width!_self]

theorem extractVectorExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hD : D = 64 ∨ D = 128) (hp : p < D) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_transfer_vector_extract d D m n (p : Nat))
    (ArmPilot.execute_aarch64_instrs_vector_transfer_vector_extract d D m n p) := by
  heads; widths
  go
  exact V_set' ‹_› (by vwidth) (extract_joined (by omega) (by rw [nat!_addPred (by omega)]; omega))

/-- Moves that name an element by the lowest set bit of a field. -/
def isElementMove : ArmPilot.Fields → Bool
  | .dup .. | .dupE .. | .dupS .. | .ins .. | .umov .. => true
  | _ => false

theorem elementMove : ∀ f, isElementMove f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields imm5 Q by [dupExec, dupElementExec, insertExec, moveExec, extractVectorExec, unzipExec, zipExec, transposeExec]
    | form fields imm5 by [dupExec, dupElementExec, insertExec, moveExec, extractVectorExec, unzipExec, zipExec, transposeExec]

/-- Moves that take whole registers apart. -/
def isPermute : ArmPilot.Fields → Bool
  | .ext .. | .uzp1 .. | .uzp2 .. | .zip1 .. | .zip2 .. | .trn1 .. | .trn2 .. => true
  | _ => false

theorem permute : ∀ f, isPermute f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields size Q by [dupExec, dupElementExec, insertExec, moveExec, extractVectorExec, unzipExec, zipExec, transposeExec]
    | form fields imm4 Q by [dupExec, dupElementExec, insertExec, moveExec, extractVectorExec, unzipExec, zipExec, transposeExec]
