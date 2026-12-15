module
public import ArmPilot.Forward
public import ArmPilot.Generated.Execute

public section
namespace ArmPilot
open VG.AArch64

theorem normal (r : Reg) : (r.index == 31) = false := by
  have := reg_lt r
  simp [show r.index ≠ 31 by omega]

theorem plus {w} (x y : BitVec w) :
    (AddWithCarry x y 0).1 = x + y := by
  simp [AddWithCarry, BitVec.ofNat_add]

theorem add_refines (sz : Size) (d n : Reg) (imm : Nat) (hi : imm < 4096) :
    Refines execute (.addImm sz d n imm) := by
  apply (imm_words sz d n imm hi).1.refines rfl
  intro s a t h _ ok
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

private theorem sum {w} (x y : BitVec w) (n : Nat) :
    BitVec.ofNat w (x.toNat + y.toNat + n) = x + y + BitVec.ofNat w n := by
  simp [BitVec.ofNat_add]

theorem minus {w} (x y : BitVec w) :
    (AddWithCarry x (~~~y) 1).1 = x - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
  exact sum x (~~~y) 1

theorem nzcv_sum {w} (s : State) (x y : BitVec w) (c : Bool) :
    (AddWithCarry x y (BitVec.ofBool c)).2 = flags (s.flagsAdd x y c) := by
  have hc : (BitVec.ofBool c).toNat = c.toNat := by cases c <;> decide
  simp only [AddWithCarry, flags, State.flagsAdd, hc]
  rw [carry, sum x y]
  simp only [beq_iff_eq]
  have z (p : Prop) [Decidable p] : (if p then 1#1 else 0#1) = BitVec.ofBool (decide p) := by
    by_cases hp : p <;> simp [hp]
  have v (p : Prop) [Decidable p] : (if p then 0#1 else 1#1) = BitVec.ofBool (decide (¬p)) := by
    by_cases hp : p <;> simp [hp]
  rw [z, v]
  rfl

theorem carry_sum {w} (x y : BitVec w) (c : Bool) :
    (AddWithCarry x y (BitVec.ofBool c)).1 = x + y + BitVec.ofNat w c.toNat := by
  cases c <;> exact sum x y _

theorem Related.withCarry {s a} (h : Related s a) (sz : Size) (d : Reg)
    (x y : BitVec sz.bits) (c : Bool) :
    let res := AddWithCarry x y (BitVec.ofBool c)
    Result (s.addWithCarry sz d x y c) a
      ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) [] := by
  have hv := h.write sz d (x + y + BitVec.ofNat _ c.toNat)
  dsimp only
  rw [carry_sum]
  exact ⟨⟨hv.gpr, hv.sp, nzcv_sum s x y c, hv.dit, hv.low, hv.mem⟩,
    ⟨hv.x18, hv.vl, hv.pc, hv.trace⟩, hv.x29⟩

theorem subs_refines (sz : Size) (d n m : Reg) :
    Refines execute (.subs sz d n m) := by
  apply (reg_words sz d n m).2.2.2.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.withCarry sz d (s.read sz n) (~~~s.read sz m) true⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  let res := AddWithCarry ((a.x n.index).setWidth sz.bits)
    (~~~(((a.x m.index).setWidth sz.bits) <<< 0)) 1
  let target := AddWithCarry (s.read sz n) (~~~s.read sz m) 1
  suffices some ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) =
      some ({ a with nzcv := target.2 }.writeX d.index (target.1.setWidth 64)) by
    cases sz <;> exact this
  simp [res, target, h.gpr, State.read]

theorem adds_refines (sz : Size) (d n m : Reg) :
    Refines execute (.adds sz d n m) := by
  apply (reg_words sz d n m).2.2.1.refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.withCarry sz d (s.read sz n) (s.read sz m) false⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  let res := AddWithCarry ((a.x n.index).setWidth sz.bits) (((a.x m.index).setWidth sz.bits) <<< 0) 0
  let target := AddWithCarry (s.read sz n) (s.read sz m) 0
  suffices some ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) =
      some ({ a with nzcv := target.2 }.writeX d.index (target.1.setWidth 64)) by
    cases sz <;> exact this
  simp [res, target, h.gpr, State.read]

theorem reg_refines (sz : Size) (d n m : Reg) :
    Refines execute (.add sz d n m) ∧ Refines execute (.sub sz d n m) := by
  constructor
  · apply (reg_words sz d n m).1.refines rfl
    intro s a t h _ ok
    simp only [exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, h.write sz d (s.read sz n + s.read sz m)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
    suffices some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth sz.bits)
        (((a.x m.index).setWidth sz.bits) <<< 0) 0).1.setWidth 64)) =
        some (a.writeX d.index ((s.read sz n + s.read sz m).setWidth 64)) by
      cases sz <;> exact this
    rw [plus]
    simp [h.gpr, State.read]
  · apply (reg_words sz d n m).2.1.refines rfl
    intro s a t h _ ok
    simp only [exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, h.write sz d (s.read sz n - s.read sz m)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
    suffices some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth sz.bits)
        (~~~(((a.x m.index).setWidth sz.bits) <<< 0)) 1).1.setWidth 64)) =
        some (a.writeX d.index ((s.read sz n - s.read sz m).setWidth 64)) by
      cases sz <;> exact this
    rw [minus]
    simp [h.gpr, State.read]

theorem subImm_refines (sz : Size) (d n : Reg) (imm : Nat) (hi : imm < 4096) :
    Refines execute (.subImm sz d n imm) := by
  apply (imm_words sz d n imm hi).2.refines rfl
  intro s a t h _ ok
  simp only [exec, ite_eq_left hi, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write sz d (s.read sz n - BitVec.ofNat _ imm)⟩
  have ex : extend (BitVec.ofNat 12 imm) sz.bits = BitVec.ofNat sz.bits imm :=
    BitVec.setWidth_ofNat_of_le_of_lt (by cases sz <;> decide) hi
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
  suffices some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth sz.bits)
    (~~~(extend (BitVec.ofNat 12 imm) sz.bits)) 1).1.setWidth 64)) =
      some (a.writeX d.index ((s.read sz n - BitVec.ofNat _ imm).setWidth 64)) by
    cases sz <;> exact this
  rw [minus, ex, h.gpr]
  rfl

theorem addSp_refines (d : Reg) (imm : Nat) (hi : imm < 4096) :
    Refines execute (.addSp d imm) := by
  apply (addSp_word d imm hi).refines rfl
  intro s a t h _ ok
  simp only [exec, ite_eq_left hi, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write .x d (s.sp + BitVec.ofNat _ imm)⟩
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_set, normal]
  change some (a.writeX d.index ((AddWithCarry (a.sp.setWidth 64)
    (extend (BitVec.ofNat 12 imm) 64) 0).1.setWidth 64)) = _
  rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, h.sp, show extend (BitVec.ofNat 12 imm) 64 = BitVec.ofNat 64 imm from
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hi]

theorem offset (sz : Size) (off : Nat) (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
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
  exact ⟨⟨hv.gpr, hv.sp, hv.nzcv, hv.dit, hv.low, rfl⟩, ⟨hv.x18, hv.vl, hv.pc, rfl⟩, hv.x29⟩

theorem load_scalar {s a} (h : Related s a) (sz : Size) (t n : Reg) (off : Nat)
    (hl : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    let addr := s.gpr n + BitVec.ofNat 64 off
    ∃ b, execute (.ldr (reg t) (reg n) (.ofNat 12 (off / sz.bytes)) 1 (if sz == .x then 3 else 2)) a =
      some b ∧ Result (s.write sz t ((s.mem.read addr sz.bytes).setWidth sz.bits)) a b [addr] := by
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

theorem ldr_refines (sz : Size) (t n : Reg) (off : Nat)
    (hl : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    Refines execute (.ldr sz t n off) := by
  apply (mem_words sz t n off hl).1.refines rfl
  intro s a u h _ ok
  have enc : off % sz.bytes = 0 ∧ off < 4096 * sz.bytes := by
    cases sz <;> simp [Size.bytes] at * <;> omega
  simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load] at ok
  split at ok <;> simp only [Option.map_some, Option.some.injEq, Option.map_none, reduceCtorEq] at ok
  subst u
  exact load_scalar h sz t n off hl

theorem str_refines (sz : Size) (t n : Reg) (off : Nat)
    (hl : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    Refines execute (.str sz t n off) := by
  apply (mem_words sz t n off hl).2.refines rfl
  intro s a u h _ ok
  have enc : off % sz.bytes = 0 ∧ off < 4096 * sz.bytes := by
    cases sz <;> simp [Size.bytes] at * <;> omega
  simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.store,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, rfl⟩ := ok
  let p := s.gpr n + BitVec.ofNat 64 off
  let v := (s.read sz t).setWidth (8 * sz.bytes)
  refine ⟨{ a with mem := s.mem.write p sz.bytes v, trace := a.trace ++ [p] }, ?_,
    ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal]
  let addr := (a.x n.index).setWidth 64 +
    (extend (BitVec.ofNat 12 (off / sz.bytes)) 64 <<< (if sz == .x then 3 else 2 : Nat))
  let data := ((a.x t.index).setWidth sz.bits).setWidth (8 * sz.bytes)
  suffices some { a with mem := VG.Mem.write a.mem addr sz.bytes data, trace := a.trace ++ [addr] } =
      some { a with mem := s.mem.write p sz.bytes v, trace := a.trace ++ [p] } by
    cases sz <;> exact this
  unfold addr data
  rw [h.gpr, h.gpr, offset sz off hl, BitVec.setWidth_eq, h.mem]
  rfl

end ArmPilot
