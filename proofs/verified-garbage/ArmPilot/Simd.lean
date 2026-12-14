module
public import ArmPilot.Vector
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

private def logicFields (op : VLogicOp) (d n m : VReg) : Fields :=
  match op with
  | .and => .vand (vec d) (vec n) (vec m) 0 1
  | .bic => .vbic (vec d) (vec n) (vec m) 1 1
  | .orr => .vorr (vec d) (vec n) (vec m) 2 1
  | .orn => .vorn (vec d) (vec n) (vec m) 3 1
  | .eor => .veor (vec d) (vec n) (vec m) 0 1

private def selFields (op : VSelOp) (d n m : VReg) : Fields :=
  match op with
  | .bsl => .vbsl (vec d) (vec n) (vec m) 1 1
  | .bit => .vbit (vec d) (vec n) (vec m) 2 1
  | .bif => .vbif (vec d) (vec n) (vec m) 3 1

set_option maxHeartbeats 800000 in
private theorem logical_words (d n m : VReg) :
    Decodes (.vop (.mov d n)) (logicFields .orr d n n) ∧
    (∀ op, Decodes (.vop (.logic op d n m)) (logicFields op d n m)) ∧
    (∀ op, Decodes (.vop (.bsel op d n m)) (selFields op d n m)) ∧
    RindDecodes (.eor8 d n m) (.veor (vec d) (vec n) (vec m) 0 0) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try intro op; cases op
  all_goals
    simp only [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode, VOp.encode,
      Enc.v3, Enc.rdnm, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, logicFields, selFields, vec]
      bv_decide

private theorem sha3_words (d n m v : VReg) :
    Decodes (.vop (.eor3 d n m v)) (.eor3 (vec d) (vec n) (vec v) (vec m)) ∧
    Decodes (.vop (.bcax d n m v)) (.bcax (vec d) (vec n) (vec v) (vec m)) ∧
    Decodes (.vop (.rax1 d n m)) (.rax1 (vec d) (vec n) (vec m)) ∧
    ∀ imm, imm < 64 →
      Decodes (.vop (.xar d n m imm)) (.xarD (vec d) (vec n) (.ofNat 6 imm) (vec m)) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  have := vec_lt v
  refine ⟨?_, ?_, ?_, fun imm hi => ?_⟩
  all_goals
    try rw [Decodes, Instr.encode, VOp.encode, ite_eq_left hi]
    simp only [Decodes, Instr.encode, VOp.encode, Enc.v3, Enc.rdnm, Option.map_some, Option.some.injEq,
      List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      try rw [widen (k := 6) hi]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

/-- An AdvSIMD instruction replaces one register and zeroes the upper bits. -/
private theorem simd_refines {op f d} {value : State → BitVec 128}
    (word : Decodes (.vop op) f) (seq : f.branch = false)
    (eval : ∀ s, op.eval s = some (d, value s))
    (run : ∀ s a, Related s a → execute f a = some (a.writeZ d.index ((value s).setWidth 2048))) :
    Refines execute (.vop op) := by
  apply word.refines seq
  intro s a t h _ ok
  simp only [exec, eval, Option.map_some, Option.some.injEq] at ok
  subst t
  have hv := h.setV d ((value s).setWidth 2048)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hv
  exact ⟨_, run s a h, hv⟩

theorem eor8_word (d n m : VReg) : RindDecodes (.eor8 d n m) (.veor (vec d) (vec n) (vec m) 0 0) :=
  (logical_words d n m).2.2.2

theorem mov_refines (d n : VReg) : Refines execute (.vop (.mov d n)) := by
  apply simd_refines (d := d) (value := fun s => s.v n) (logical_words d n n).1 rfl (fun _ => rfl)
  intro s a h
  simp only [execute, run, logicFields,
    decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, vec_nat]
  rw [← h.low, ← BitVec.or_self (x := (a.z n.index).setWidth 128)]
  rfl

theorem logic_refines (op : VLogicOp) (d n m : VReg) :
    Refines execute (.vop (.logic op d n m)) := by
  let val (s : State) := match op with
    | .and => s.v n &&& s.v m
    | .orr => s.v n ||| s.v m
    | .eor => s.v n ^^^ s.v m
    | .bic => s.v n &&& ~~~s.v m
    | .orn => s.v n ||| ~~~s.v m
  apply simd_refines (d := d) (value := val) ((logical_words d n m).2.1 op)
    (by cases op <;> rfl) (fun _ => rfl)
  intro s a h
  cases op <;>
    simp only [execute, run, logicFields, val, ← h.low,
      decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
      decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, vec_nat]
  all_goals try rfl
  change some (a.writeZ d.index (((a.z m.index).setWidth 128 ^^^
    ((0#128 ^^^ (a.z n.index).setWidth 128) &&& BitVec.allOnes 128)).setWidth 2048)) = _
  rw [BitVec.zero_xor, BitVec.and_allOnes, BitVec.xor_comm]

theorem bsel_refines (op : VSelOp) (d n m : VReg) :
    Refines execute (.vop (.bsel op d n m)) := by
  apply simd_refines (d := d) (value := fun s => op.eval (s.v d) (s.v n) (s.v m))
    ((logical_words d n m).2.2.1 op) (by cases op <;> rfl) (fun _ => rfl)
  intro s a h
  cases op <;>
    simp only [execute, run, selFields, ← h.low,
      decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, vec_nat] <;> rfl

theorem eor3_refines (d n m v : VReg) : Refines execute (.vop (.eor3 d n m v)) := by
  apply simd_refines (d := d) (value := fun s => s.v n ^^^ s.v m ^^^ s.v v)
    (sha3_words d n m v).1 rfl (fun _ => rfl)
  intro s a h
  simp only [execute, run, decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, vec_nat, ← h.low]
  rfl

theorem bcax_refines (d n m v : VReg) : Refines execute (.vop (.bcax d n m v)) := by
  apply simd_refines (d := d) (value := fun s => s.v n ^^^ (s.v m &&& ~~~s.v v))
    (sha3_words d n m v).2.1 rfl (fun _ => rfl)
  intro s a h
  simp only [execute, run, decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, vec_nat, ← h.low]
  rfl

private theorem rax1_lanes (x y : BitVec 128) :
    x ^^^ (ROR (vdword y 1) 63 ++ ROR (vdword y 0) 63) =
      VArr.d2.map2 (fun _ a b => a ^^^ b.rotateLeft 1) x y := by
  simp [VArr.map2, ofVDwords, vdword, rotate]
  bv_decide

theorem rax1_refines (d n m : VReg) : Refines execute (.vop (.rax1 d n m)) := by
  apply simd_refines (d := d)
    (value := fun s => VArr.d2.map2 (fun _ x y => x ^^^ y.rotateLeft 1) (s.v n) (s.v m))
    (sha3_words d n m d).2.2.1 rfl (fun _ => rfl)
  intro s a h
  simp only [execute, run, decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, vec_nat,
    ← rax1_lanes, ← h.low]
  rfl

theorem xarD_refines (d n m : VReg) (imm : Nat) (hi : imm < 64) :
    Refines execute (.vop (.xar d n m imm)) := by
  apply simd_refines (d := d)
    (value := fun s => VArr.d2.map2 (fun _ x y => (x ^^^ y).rotateRight imm) (s.v n) (s.v m))
    ((sha3_words d n m d).2.2.2 imm hi) rfl (fun _ => by simp [VOp.eval, hi])
  intro s a h
  have width : (BitVec.ofNat 6 imm).toNat = imm := Nat.mod_eq_of_lt hi
  simp only [execute, run, decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar,
    execute_aarch64_instrs_vector_crypto_sha3_xar, vec_nat, width, ← h.low]
  let x := (a.z n.index).setWidth 128 ^^^ (a.z m.index).setWidth 128
  change some (a.writeZ d.index ((ROR (vdword x 1) imm ++ ROR (vdword x 0) imm).setWidth 2048)) = _
  simp only [x, rotate, VArr.map2, ofVDwords, vdword, BitVec.extractLsb'_xor]

end ArmPilot
