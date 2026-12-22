module
public import Rind.Exec.Prelude
public import Aeneas
public import Mathlib.Data.Nat.Digits.Defs
@[expose] public section

namespace rind.exec

@[simp] theorem bytesLE_eq {w} : @BitVec.bytesLE w = @BitVec.toLEBytes w := by
  funext b
  rw [BitVec.bytesLE, BitVec.toLEBytes]
  split
  · rw [bytesLE_eq]
  · rfl
termination_by w
decreasing_by omega

@[simp] theorem bytesBE_eq {w} : @BitVec.bytesBE w = @BitVec.toBEBytes w := by
  funext b; rw [BitVec.bytesBE, BitVec.toBEBytes, bytesLE_eq]

@[simp] theorem packLE_eq : BitVec.packLE = BitVec.fromLEBytes := by
  funext l
  induction l with
  | nil => rfl
  | cons b l ih => rw [BitVec.packLE, BitVec.fromLEBytes, ih]

@[simp] theorem packBE_eq : BitVec.packBE = BitVec.fromBEBytes := by
  funext l; rw [BitVec.packBE, BitVec.fromBEBytes, packLE_eq]

@[simp] theorem digits_eq (b : Nat) : digits b = Nat.ofDigits b := by
  funext l
  induction l with
  | nil => rfl
  | cons h l ih => rw [digits, Nat.ofDigits_cons, ih]

@[simp] theorem iterate_eq (f : α → α) (n : Nat) : iterate f n = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; rw [iterate, ih]; rfl

end rind.exec
