module
public import Trial.Forms.Integer
public import Trial.Form
@[expose] public section

/-! Loads and stores. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register

@[reducible] def memOp : MemOp → ArmPilot.MemOp
  | .MemOp_STORE => .MemOp_STORE | _ => .MemOp_LOAD

attribute [sail] decide_true decide_false
@[sail] theorem isLoad_load : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := rfl
@[sail] theorem isStore_load : (MemOp.MemOp_LOAD == MemOp.MemOp_STORE) = false := rfl
@[sail] theorem isLoad_store : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := rfl
@[sail] theorem isStore_store : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := rfl
@[sail] theorem notPrefetch_load : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := rfl
@[sail] theorem notPrefetch_store : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := rfl
@[sail] theorem byteCount (a : Nat) : (Int.ediv a 8).nat! = a / 8 := nat!_natCast (a / 8)
attribute [sail] BitVec.add_zero
@[sail] theorem lowOfLow {x : BitVec u} (h : k ≤ v) : (x.setWidth v).setWidth k = x.setWidth k := BitVec.setWidth_setWidth_of_le x h
@[sail] theorem addBytes (x : BitVec w) (a : Nat) : Sail.BitVec.addInt x (Int.ediv a 8) = x + .ofNat w (a / 8) := addInt_nat x (a / 8)
/-- Shifts by an amount that is not negative. -/
@[sail] theorem scaled (a n : Nat) : Sail.Int.shiftl (no_index (OfNat.ofNat a) : Int) n = ((OfNat.ofNat a <<< n : Nat) : Int) := by
  rw [Nat.shiftLeft_eq]; rfl
@[sail] theorem scaledBy (a m n : Nat) : Sail.Int.shiftl (no_index (OfNat.ofNat a) : Int) (no_index (OfNat.ofNat m) + n) =
    ((OfNat.ofNat a <<< (m + n) : Nat) : Int) := scaled a (m + n)
@[sail] theorem shiftBy (x : BitVec w) (m n : Nat) : x <<< ((no_index (OfNat.ofNat m) : Int) + n) = x <<< (m + n) := rfl
@[sail] theorem pairBytes (a : Nat) : (2 * Int.ediv a 8).nat! = 2 * (a / 8) := nat!_natCast (2 * (a / 8))
@[sail] theorem upperEnd {a : Nat} (h : 0 < a) : (2 * (a : Int) - 1).nat! - a + 1 = a := by rw [nat!_eq (by omega)]; omega
@[sail] theorem upperStart {a : Nat} (h : 0 < a) : (2 * (a : Int) - 1).nat! = 2 * a - 1 := by rw [nat!_eq (by omega)]; omega

/-- Whether an operation stores. -/
@[reducible] def isStore : MemOp → Bool
  | .MemOp_STORE => true | _ => false

variable [Hooks] [El0]

section
variable [Later k]

theorem memRead {n n' w : Nat} (e : n' = n) (hn : n ∈ [1, 2, 4, 8, 16]) (hw : n * 8 = w) (ha : a = a') (hs : s = n) (load : st = false) :
    Refines (fun x y => x.setWidth (8 * n) = y) (EStateM.width! (Hooks.Mem_read a n' d) : Armv9.SailM (BitVec w)) (ArmPilot.Mem_read a' n >>= checked k s st) := by
  subst e ha hs load
  exact .access (fun may => (El0.Mem_read hn may).width fun x y h => by rw [← h, width!_eq hw]; subst hw; simp)
    fun h => by cases h; exact ⟨_, rfl, fun fits => fits _ (.head _)⟩

theorem memReadLow {n n' : Nat} (e : n' = n) (hn : n ∈ [1, 2, 4, 8, 16]) (ha : a = a') (hs : s = n) (load : st = false) : Refines
    (fun x y => ∃ z : BitVec (n * 8), x = z.setWidth (n' * 8) ∧ z.setWidth (8 * n) = y) (Hooks.Mem_read a n' d) (ArmPilot.Mem_read a' n >>= checked k s st) := by
  subst e ha hs load
  exact .access (fun may => (El0.Mem_read hn may).mono fun x y h => ⟨x, by simp, h⟩)
    fun h => by cases h; exact ⟨_, rfl, fun fits => fits _ (.head _)⟩

theorem memWrite {n n' : Nat} (e : n' = n) (hn : n ∈ [1, 2, 4, 8, 16]) (ha : a = a') {v : BitVec (n' * 8)} {v' : BitVec (8 * n)}
    (hv : v.setWidth (8 * n) = v') (hs : s = n) (store : st = true) : Refines Eq (Hooks.Mem_set a n' d v) (ArmPilot.Mem_set a' n v' >>= checked k s st) := by
  subst e ha hv hs store
  exact .access (El0.Mem_set hn) fun h => by cases h; exact ⟨_, rfl, fun fits => fits _ (.head _)⟩

omit [Hooks] [El0] [Later k] in
/-- `2 * n` bytes from `a` are `n` from `a` and `n` from `a + n`. -/
theorem Within.pair {S : BitVec 64 → Prop} (lo : Within S a n) (hi : Within S (a + .ofNat 64 n) n) : Within S a (2 * n) := by
  intro i h
  by_cases l : i < n
  · exact lo i l
  · have := hi (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- One access of a pair in Sail, two in the slice. -/
theorem readPair {R : γ → δ → Prop} {n m w : Nat} {f : BitVec w → Armv9.SailM γ}
    {g : BitVec (8 * n) → BitVec (8 * n) → ArmPilot.SailM δ} (e : m = 2 * n) (hn : n ∈ [4, 8]) (hw : m * 8 = w)
    (ha : a = a₁) (ha₂ : a + .ofNat 64 n = a₂) [∀ x y, Checks (g x y) k s st] (hs : s = n) (load : st = false)
    (rest : ∀ x : BitVec w, Refines R (f x) (g (x.setWidth (8 * n)) ((x >>> (8 * n)).setWidth (8 * n)))) :
    Refines R (EStateM.width! (Hooks.Mem_read__1 a m d true) >>= f)
      (ArmPilot.Mem_read a₁ n >>= fun x => ArmPilot.Mem_read a₂ n >>= fun y => g x y) := by
  subst e ha ha₂ hw hs load
  have := Refines.access (k := k) (n := s) (st := false) (a := a) (fun may => (El0.Mem_read_pair (d := d) (a := a) hn may).width (R' := fun (x : BitVec (2 * s * 8)) y =>
    x.setWidth (8 * s) = y.1 ∧ (x >>> (8 * s)).setWidth (8 * s) = y.2) (fun x y h => by simpa using h))
    fun h => by cases h; exact ⟨[a, a + .ofNat 64 s], by simp, fun fits => .pair (fits _ (.head _)) (fits _ (.tail _ (.head _)))⟩
  have := this.within (R' := R) (f := f) (g := fun y => g y.1 y.2) fun x y h => by rw [← h.1, ← h.2]; exact rest x
  simpa only [bind_assoc, pure_bind] using this

theorem writePair {R : γ → δ → Prop} {n m : Nat} {f : Unit → Armv9.SailM γ} {g : Unit → ArmPilot.SailM δ} (e : m = 2 * n) (hn : n ∈ [4, 8])
    (ha : a = a₁) (ha₂ : a + .ofNat 64 n = a₂) {v : BitVec (m * 8)} {v₁ v₂ : BitVec (8 * n)}
    (h₁ : v.setWidth (8 * n) = v₁) (h₂ : (v >>> (8 * n)).setWidth (8 * n) = v₂) [∀ u, Checks (g u) k s st] (hs : s = n) (store : st = true)
    (rest : Refines R (f ()) (g ())) :
    Refines R (Hooks.Mem_set__1 a m d true v >>= f)
      (ArmPilot.Mem_set a₁ n v₁ >>= fun _ => ArmPilot.Mem_set a₂ n v₂ >>= g) := by
  subst e ha ha₂ h₁ h₂ hs store
  have := Refines.access (k := k) (n := s) (st := true) (a := a) (El0.Mem_set_pair (d := d) (a := a) (v := v) hn)
    fun h => by cases h; exact ⟨[a, a + .ofNat 64 s], by simp, fun fits => .pair (fits _ (.head _)) (fits _ (.tail _ (.head _)))⟩
  have := this.within (R' := R) (f := f) (g := g) fun _ _ _ => rest
  simpa only [bind_assoc, pure_bind] using this

theorem writePairLow {R : γ → δ → Prop} {n m w : Nat} {f : Unit → Armv9.SailM γ} {g : Unit → ArmPilot.SailM δ} (e : m = 2 * n)
    (hn : n ∈ [4, 8]) (hw : w = 8 * n) (ha : a = a₁) (ha₂ : a + .ofNat 64 n = a₂) {x y : BitVec w}
    [∀ u, Checks (g u) k s st] (hs : s = n) (store : st = true) (rest : Refines R (f ()) (g ())) :
    Refines R (Hooks.Mem_set__1 a m d true ((y ++ x).setWidth (m * 8)) >>= f)
      (ArmPilot.Mem_set a₁ n (x.setWidth (8 * n)) >>= fun _ => ArmPilot.Mem_set a₂ n (y.setWidth (8 * n)) >>= g) := by
  subst e hw
  have : n = 4 ∨ n = 8 := by simpa using hn
  rcases this with rfl | rfl <;> exact writePair rfl (by simp) ha ha₂ (by bv_decide) (by bv_decide) hs store rest
end

/-- The base register, checked for alignment if it is SP. -/
theorem baseAddress {n : Nat} (hn : n ≤ 31) : Refines Eq
    (if (n == 31) = true then Functions.CheckSPAlignment () >>= fun _ => Functions.SP_read () else Functions.X_read n 64)
    (if (n == 31) = true then ArmPilot.CheckSPAlignment () >>= fun _ => ArmPilot.SP_read () else ArmPilot.X_read n 64) := by
  split
  · exact CheckSPAlignment.bind fun _ _ _ => SP_read
  · exact X_read hn (by simp)

/-- The base register's new value, before a step's last lines `k`. -/
theorem writeBack {n : Nat} {a : BitVec 64} (hn : n ≤ 31) (hk : Refines Eq k (Pure.pure ())) : Refines Eq
    (if wb = true then (if (n == 31) = true then Functions.SP_set a else Functions.X_set n 64 a) >>= fun _ => k else k)
    (if wb = true then if (n == 31) = true then ArmPilot.SP_set a else ArmPilot.X_set n 64 a else Pure.pure ()) := by
  split
  · refine .tail (Refines.bind (R := Eq) ?_ fun _ _ _ => hk)
    split
    · exact SP_set
    · exact X_set hn (by simp)
  · exact hk

omit [El0] in
@[sail] theorem eitherAddress {post : Bool} {a b : BitVec 64} {f : BitVec 64 → Armv9.SailM α} :
    ((if post = true then Pure.pure a else Pure.pure b) >>= f) = f (if post = true then a else b) := by
  cases post <;> simp

/-- Where Arm leaves an encoding unpredictable, the slice refuses it. -/
theorem unpredictable {R : γ → δ → Prop} (h : False) : Refines R (Uncalled.ConstrainUnpredictable u >>= f) q := h.elim

macro_rules | `(tactic| go1) => `(tactic| first
  | (with_reducible refine unpredictable ?_; simp_all; done)
  | (with_reducible refine Refines.bind (baseAddress (by side)) ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.last (writeBack (by side) ?_))
  | with_reducible exact Refines.done (Refines.pure (by value))
  | with_reducible exact Refines.done (Refines.sampleLast (by sampling))
  | with_reducible exact Refines.last (X_set' (by side) (by side) (by value))
  | with_reducible exact Refines.last (SP_set' (by value))
  | (with_reducible refine Refines.skip accDescGPR ?_; intro _ e; try simp only [e])
  | (with_reducible refine Refines.skip accDescASIMD ?_; intro _ e; try simp only [e])
  | (with_reducible refine Refines.skip HaveLSE2Ext fun _ _ => ?_)
  | (with_reducible refine Refines.skip (BigEndian rfl) ?_; intro _ e; subst e)
  | (with_reducible refine Refines.bind CheckSPAlignment ?_; intro _ _ _)
  | (atCall width!; with_reducible refine Refines.within (memRead (by width) (by side) (by width) (by value) (by width) (by side)) ?_; intro _ _ e; subst e)
  | (atCall Mem_read; with_reducible refine Refines.within (memReadLow (by width) (by side) (by value) (by width) (by side)) ?_; intro _ _ e; obtain ⟨_, e₁, e₂⟩ := e; subst e₁ e₂)
  | (atCall Mem_set; with_reducible refine Refines.within (memWrite (by width) (by side) (by value) (by value) (by width) (by side)) ?_; intro _ _ _)
  | (atCall width!; with_reducible refine readPair (by width) (by side) (by width) (by value) (by value) (by width) (by side) fun _ => ?_)
  | (atCall Mem_set__1; with_reducible refine writePairLow (by width) (by side) (by width) (by value) (by value) (by width) (by side) ?_)
  | (atCall Mem_set__1; with_reducible refine writePair (by width) (by side) (by value) (by value) (by value) (by value) (by width) (by side) ?_)
  | fail)

/-- Work out what only depends on the opcode's literals. -/
scoped macro "constants" : tactic => `(tactic| (try simp only [sail, BitVec.reduceExtractLsb', BitVec.reduceToNat, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAppend,
  Nat.reduceShiftLeft, Nat.reduceAdd, Nat.reduceBEq, Nat.reduceBNe, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, bne_self_eq_false,
  bind_assoc, pure_bind, reduceIte, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and]))

/-- `forms`, at each value of the two-bit size and opcode fields. -/
scoped macro "memoryForms" : tactic => `(tactic| (intro f c; cases f <;> first
  | exact absurd c Bool.false_ne_true
  | (refine Form.memory rfl ?_; intro fixed _ _
     (repeat' (rcases bits2 ‹BitVec 2› with e | e | e | e <;> subst e)) <;> first
       | (exfalso; simp [Fixed] at fixed; done)
       | (heads; dsimp only; heads; (try simp only [Fixed] at fixed); (try simp only [fixed]); constants; go; done))))

end Trial
