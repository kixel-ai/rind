module
public import ArmPilot.Forward
public import ArmPilot.Generated.Execute

public section
namespace ArmPilot
open VG.AArch64

private theorem normal (r : Reg) : (r.index == 31) = false := by
  have := reg_lt r
  simp [show r.index ≠ 31 by omega]

private theorem plus {w} (x y : BitVec w) :
    (AddWithCarry x y 0).1 = x + y := by
  simp [AddWithCarry, BitVec.ofNat_add]

theorem add_refines (sz : Size) (d n : Reg) (imm : Nat) (hi : imm < 4096) :
    Refines execute (.addImm sz d n imm) := by
  apply (add_word sz d n imm hi).refines
  intro s a t h ok
  simp only [exec, ite_eq_left hi, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write sz d (s.read sz n + BitVec.ofNat _ imm)⟩
  have ex : extend (BitVec.ofNat 12 imm) sz.bits = BitVec.ofNat sz.bits imm :=
    BitVec.setWidth_ofNat_of_le_of_lt (by cases sz <;> decide) hi
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
  suffices some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth sz.bits)
    (extend (BitVec.ofNat 12 imm) sz.bits) 0).1.setWidth 64)) =
      some (a.writeX d.index ((s.read sz n + BitVec.ofNat _ imm).setWidth 64)) by
    cases sz <;> exact this
  rw [plus, ex, h.gpr]
  rfl

private theorem carry (n w : Nat) :
    (if (BitVec.ofNat w n).toNat == n then 0#1 else 1#1) =
      BitVec.ofBool (decide (2^w ≤ n)) := by
  by_cases h : n < 2^w
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.not_le.mpr h]
  · have hn : n % 2^w ≠ n := by have := Nat.mod_lt n (by exact Nat.two_pow_pos w); omega
    simp [BitVec.toNat_ofNat, hn, Nat.le_of_not_lt h]

private theorem sum {w} (x y : BitVec w) :
    BitVec.ofNat w (x.toNat + y.toNat + 1) = x + y + BitVec.ofNat w 1 := by
  simp [BitVec.ofNat_add]

private theorem subtract {s a} (h : Related s a) (sz : Size) (d : Reg) (x y : BitVec sz.bits) :
    Result (s.addWithCarry sz d x y true) a
      ({ a with nzcv := (AddWithCarry x y 1).2 }.writeX d.index ((AddWithCarry x y 1).1.setWidth 64)) [] := by
  have hv := h.write sz d (x + y + BitVec.ofNat _ 1)
  have hx : (AddWithCarry x y 1).1 = x + y + BitVec.ofNat _ 1 := sum x y
  rw [hx]
  refine ⟨⟨hv.gpr, hv.sp, ?_, hv.dit, hv.low, hv.mem⟩, hv.x18, hv.x29, hv.vl, hv.pc, hv.trace⟩
  change (AddWithCarry x y 1).2 = _
  simp only [AddWithCarry, flags, State.addWithCarry, Bool.toNat_true]
  rw [carry, show (1 : BitVec 1).toNat = 1 by decide, sum x y]
  simp only [beq_iff_eq]
  have z (p : Prop) [Decidable p] : (if p then 1#1 else 0#1) = BitVec.ofBool (decide p) := by
    by_cases hp : p <;> simp [hp]
  have v (p : Prop) [Decidable p] : (if p then 0#1 else 1#1) = BitVec.ofBool (decide (¬p)) := by
    by_cases hp : p <;> simp [hp]
  rw [z, v]
  rfl

theorem subs_refines (sz : Size) (d n m : Reg) :
    Refines execute (.subs sz d n m) := by
  apply (subs_word sz d n m).refines
  intro s a t h ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, subtract h sz d (s.read sz n) (~~~s.read sz m)⟩
  simp only [execute, run, decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  let res := AddWithCarry ((a.x n.index).setWidth sz.bits)
    (~~~(((a.x m.index).setWidth sz.bits) <<< 0)) 1
  let target := AddWithCarry (s.read sz n) (~~~s.read sz m) 1
  suffices some ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) =
      some ({ a with nzcv := target.2 }.writeX d.index (target.1.setWidth 64)) by
    cases sz <;> exact this
  simp [res, target, h.gpr, State.read]

private theorem offset (sz : Size) (off : Nat) (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    extend (BitVec.ofNat 12 (off / sz.bytes)) 64 <<< (if sz == .x then 3 else 2 : Nat) =
      BitVec.ofNat 64 off := by
  have w : extend (BitVec.ofNat 12 (off / sz.bytes)) 64 = BitVec.ofNat 64 (off / sz.bytes) :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) h.2
  rw [w]
  apply BitVec.eq_of_toNat_eq
  cases sz <;> simp [Size.bytes, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at * <;> omega

private theorem load {s a} (h : Related s a) (sz : Size) (t : Reg) (addr : VG.Addr) :
    Result (s.write sz t ((s.mem.read addr sz.bytes).setWidth sz.bits)) a
      ({ a with trace := a.trace ++ [addr] }.writeX t.index
        (((readLE a.mem addr sz.bytes).setWidth sz.bits).setWidth 64)) [addr] := by
  rw [h.mem]
  have hv := h.write sz t ((s.mem.read addr sz.bytes).setWidth sz.bits)
  have same : readLE s.mem addr sz.bytes = s.mem.read addr sz.bytes := by cases sz <;> rfl
  rw [same]
  exact ⟨⟨hv.gpr, hv.sp, hv.nzcv, hv.dit, hv.low, rfl⟩, hv.x18, hv.x29, hv.vl, hv.pc, rfl⟩

theorem ldr_refines (sz : Size) (t n : Reg) (off : Nat)
    (hl : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    Refines execute (.ldr sz t n off) := by
  apply (ldr_word sz t n off hl).refines
  intro s a u h ok
  have enc : off % sz.bytes = 0 ∧ off < 4096 * sz.bytes := by
    cases sz <;> simp [Size.bytes] at * <;> omega
  simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load] at ok
  split at ok <;> simp only [Option.map_some, Option.some.injEq, Option.map_none, reduceCtorEq] at ok
  subst u
  refine ⟨_, ?_, load h sz t (s.gpr n + BitVec.ofNat 64 off)⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, X_set, normal]
  let addr := (a.x n.index).setWidth 64 +
    (extend (BitVec.ofNat 12 (off / sz.bytes)) 64 <<< (if sz == .x then 3 else 2 : Nat))
  suffices some ({ a with trace := a.trace ++ [addr] }.writeX t.index
      (((readLE a.mem addr sz.bytes).setWidth sz.bits).setWidth 64)) = some
      ({ a with trace := a.trace ++ [s.gpr n + BitVec.ofNat 64 off] }.writeX t.index
        (((readLE a.mem (s.gpr n + BitVec.ofNat 64 off) sz.bytes).setWidth sz.bits).setWidth 64)) by
    cases sz <;> exact this
  unfold addr
  rw [h.gpr, offset sz off hl, BitVec.setWidth_eq]

end ArmPilot
