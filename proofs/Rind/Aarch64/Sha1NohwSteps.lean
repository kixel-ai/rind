module
public import Rind.Aarch64.Sha1NohwContract
@[expose] public section

namespace rind.aarch64.sha1Nohw
open ArmPilot ArmPilot.Routine VG

abbrev W := BitVec 32
abbrev R := Fin 31

/-- Straight-line segments use ArmPilot's decoded fields. Check the PC after each
instruction so a successful segment determines every instruction fetch. -/
def line : List Fields → Machine → Option Machine
  | [], s => some s
  | f :: fs, s => do
    let t ← execute f s
    if f.branch || t.pc != s.pc then none else line fs { t with pc := s.pc + 4 }

def Loaded (im : Image) (p : Addr) (fs : List Fields) : Prop :=
  (elements p 4 fs.length).map (fun q => (im.fetch q).bind dispatch) = fs.map some

theorem elements_cons (p : Addr) (d n : Nat) :
    elements p d (n+1) = p :: elements (p + BitVec.ofNat 64 d) d n := by
  simp only [elements, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    BitVec.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 (d * i))]

theorem line_sound {fs : List Fields} {a b : Machine} {im : Image}
    (code : Loaded im a.pc fs) (ok : line fs a = some b) :
    SailExec im a (elements a.pc 4 fs.length) b ∧
    b.pc = a.pc + BitVec.ofNat 64 (4 * fs.length) := by
  induction fs generalizing a with
  | nil =>
    change some a = some b at ok
    cases ok
    exact ⟨.nil _, by simp⟩
  | cons f fs ih =>
    simp only [Loaded, List.length_cons, elements_cons, List.map_cons, List.cons.injEq] at code
    obtain ⟨⟨w, hw, hd⟩, tail⟩ := And.intro (Option.bind_eq_some_iff.mp code.1) code.2
    simp only [line, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨t, ht, h⟩ := ok
    split at h
    · contradiction
    next he =>
      simp at he
      have first := SailExec.word hw (stepped hd he.1 ht)
      rw [he.2] at first
      obtain ⟨run, pc⟩ := ih (a := { t with pc := a.pc + 4 }) tail h
      rw [List.length_cons, elements_cons]
      refine ⟨.seq first run, ?_⟩
      change b.pc = a.pc + BitVec.ofNat 64 4 + _ at pc
      rw [pc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

theorem join {a b c : Machine} {fs gs : List Fields}
    (l : line fs a = some b) (r : line gs b = some c) : line (fs ++ gs) a = some c := by
  induction fs generalizing a with
  | nil => cases (show some a = some b from l); exact r
  | cons f fs ih =>
    simp only [line, List.cons_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at l ⊢
    obtain ⟨t, ht, h⟩ := l
    refine ⟨t, ht, ?_⟩
    split at h <;> simp_all

def reg (i : R) : BitVec 5 := .ofNat 5 i.val
def w (s : Machine) (i : R) : W := (s.x i.val).setWidth 32
def put (s : Machine) (i : R) (v : W) := s.writeX i.val (v.setWidth 64)

theorem regVal (i : R) : (reg i).toNat = i.val := by
  simp only [reg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^5 by omega)]
theorem regOk (i : R) : (i.val == 31) = false := beq_eq_false_iff_ne.mpr (by omega)

def add (d n m : R) := Fields.addReg (reg d) (reg n) 0 (reg m) 0 0 0 0
def xorW (d n m : R) := Fields.eorR (reg d) (reg n) 0 (reg m) 0 0 2 0
def andW (d n m : R) := Fields.andR (reg d) (reg n) 0 (reg m) 0 0 0 0
def bic (d n m : R) := Fields.bicR (reg d) (reg n) 0 (reg m) 1 0 0 0
def orW (d n m : R) := Fields.orrR (reg d) (reg n) 0 (reg m) 0 0 1 0
def rot (d n : R) (k : BitVec 6) := Fields.extr (reg d) (reg n) k (reg n) 0 0

theorem run_add (d n m : R) (s : Machine) :
    execute (add d n m) s = some (put s d (w s n + w s m)) := by
  simp only [add, execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, X_read, X_set, regVal, regOk]
  change some (put s d (AddWithCarry (w s n) (w s m <<< 0) 0).1) = _
  rw [plus, BitVec.shiftLeft_zero]

macro "logical_word" : tactic => `(tactic| (
  simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
    execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, X_read, X_set, regVal, regOk]
  try rfl))

theorem run_xor (d n m : R) (s : Machine) :
    execute (xorW d n m) s = some (put s d (w s n ^^^ w s m)) := by
  unfold xorW
  logical_word
  change some (put s d (w s n ^^^ (w s m <<< 0))) = _
  rw [BitVec.shiftLeft_zero]

theorem run_bic (d n m : R) (s : Machine) :
    execute (bic d n m) s = some (put s d (w s n &&& ~~~w s m)) := by
  unfold bic
  logical_word
  change some (put s d (w s n &&& ~~~(w s m <<< 0))) = _
  rw [BitVec.shiftLeft_zero]

theorem run_and (d n m : R) (s : Machine) :
    execute (andW d n m) s = some (put s d (w s n &&& w s m)) := by
  unfold andW
  logical_word
  change some (put s d (w s n &&& (w s m <<< 0))) = _
  rw [BitVec.shiftLeft_zero]

theorem run_or (d n m : R) (s : Machine) :
    execute (orW d n m) s = some (put s d (w s n ||| w s m)) := by
  unfold orW
  logical_word
  change some (put s d (w s n ||| (w s m <<< 0))) = _
  rw [BitVec.shiftLeft_zero]

theorem run_rot (d n : R) (k : BitVec 6) (s : Machine) (hk : k = 27 ∨ k = 2 ∨ k = 31) :
    execute (rot d n k) s = some (put s d ((w s n).rotateLeft (32-k.toNat))) := by
  simp only [rot, execute, run, decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate,
    execute_aarch64_instrs_integer_ins_ext_extract_immediate, X_read, X_set, regVal, regOk]
  have e : some (put s d ((w s n ++ w s n).extractLsb' k.toNat 32)) =
      some (put s d ((w s n).rotateLeft (32-k.toNat))) := by
    apply congrArg (fun v => some (put s d v))
    rcases hk with rfl | rfl | rfl <;> bv_decide
  rcases hk with rfl | rfl | rfl <;> exact e

def setW (s : Machine) (i : R) (v : W) := { put s i v with pc := s.pc + 4 }

theorem getW (s : Machine) (i j : R) (v : W) :
    w (setW s i v) j = if j = i then v else w s j := by
  by_cases h : j = i <;> simp [w, setW, put, Machine.writeX, Fin.val_inj, h]

theorem setX (s : Machine) (i : R) (v : W) (j : Nat) :
    (setW s i v).x j = if j = i.val then v.setWidth 64 else s.x j := rfl

theorem line_add (d n m : R) (s : Machine) (fs : List Fields) :
    line (add d n m :: fs) s = line fs (setW s d (w s n + w s m)) := by
  rw [line, run_add]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

theorem line_xor (d n m : R) (s : Machine) (fs : List Fields) :
    line (xorW d n m :: fs) s = line fs (setW s d (w s n ^^^ w s m)) := by
  rw [line, run_xor]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

theorem line_and (d n m : R) (s : Machine) (fs : List Fields) :
    line (andW d n m :: fs) s = line fs (setW s d (w s n &&& w s m)) := by
  rw [line, run_and]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

theorem line_or (d n m : R) (s : Machine) (fs : List Fields) :
    line (orW d n m :: fs) s = line fs (setW s d (w s n ||| w s m)) := by
  rw [line, run_or]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

theorem line_bic (d n m : R) (s : Machine) (fs : List Fields) :
    line (bic d n m :: fs) s = line fs (setW s d (w s n &&& ~~~ w s m)) := by
  rw [line, run_bic]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

theorem line_rot (d n : R) (k : BitVec 6) (s : Machine) (fs : List Fields)
    (hk : k = 27 ∨ k = 2 ∨ k = 31) :
    line (rot d n k :: fs) s = line fs (setW s d ((w s n).rotateLeft (32-k.toNat))) := by
  rw [line, run_rot _ _ _ _ hk]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (if false || s.pc != s.pc then none else _) = _
  simp [setW]

end rind.aarch64.sha1Nohw
