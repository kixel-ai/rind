module
public import Rind.Aarch64.Sha1HwContract
public import Rind.Aarch64.Sha1NohwMemory
public import ArmPilot.Vector
@[expose] public section

/-!
ArmPilot effects of the crypto-extension SHA-1 routine's vector instructions,
each as a 128-bit value written to one register. The SHA1 rounds keep ArmPilot's
`round1`; `Sha1HwBlock` relates four of them to FIPS 180-4's steps.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot VG
open rind.aarch64.sha1Nohw (line line_cons)

/-- Lanes in ascending order, as LD1 of a `.4s` arrangement fills them. -/
def quad (a b c d : W) : BitVec 128 := d ++ c ++ b ++ a
def lane (x : BitVec 128) (i : Nat) : W := x.extractLsb' (32 * i) 32
/-- The Q view of vector register `i`. -/
def v (s : Machine) (i : Nat) : BitVec 128 := (s.z i).setWidth 128

theorem lane_quad (a b c d : W) :
    lane (quad a b c d) 0 = a ∧ lane (quad a b c d) 1 = b ∧ lane (quad a b c d) 2 = c ∧
      lane (quad a b c d) 3 = d := by
  simp only [lane, quad]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem quad_lanes (x : BitVec 128) : quad (lane x 0) (lane x 1) (lane x 2) (lane x 3) = x := by
  simp only [lane, quad]
  bv_decide

def add4 (x y : BitVec 128) : BitVec 128 :=
  quad (lane x 0 + lane y 0) (lane x 1 + lane y 1) (lane x 2 + lane y 2) (lane x 3 + lane y 3)

/-- SHA1C, SHA1P and SHA1M: four of ArmPilot's rounds, one per lane of `w`. -/
def hashQ (F : W → W → W → W) (x : BitVec 128) (y : W) (w : BitVec 128) : BitVec 128 :=
  (round1 F (w.extractLsb' 96 32) (round1 F (w.extractLsb' 64 32) (round1 F (w.extractLsb' 32 32)
    (round1 F (w.extractLsb' 0 32) (y, x))))).2

def su0 (x y z : BitVec 128) : BitVec 128 := ((y.extractLsb' 0 64 ++ x.extractLsb' 64 64) ^^^ x) ^^^ z

def su1 (x y : BitVec 128) : BitVec 128 :=
  let t := x ^^^ (y >>> 32)
  quad ((lane t 0).rotateLeft 1) ((lane t 1).rotateLeft 1) ((lane t 2).rotateLeft 1)
    ((lane t 3).rotateLeft 1 ^^^ (lane t 0).rotateLeft 2)

/-- REV32 of the 16 bytes: each lane's bytes reversed. -/
def rev32q (x : BitVec 128) : BitVec 128 :=
  lanes (fun i => x.extractLsb' ((i / 4 * 4 + 4 - 1 - i % 4) * 8) 8) 15

def vadd (d n m : BitVec 5) := Fields.vadd d n m 2 0 1
def rev32 (d n : BitVec 5) := Fields.rev32V d n 0 0 1 1
def vmov (d n : BitVec 5) := Fields.vorr d n n 2 1
def vzero (d : BitVec 5) := Fields.veor d d d 0 1

/-- The round function of group `g`, as `hashOp g` computes it. -/
def F (g : Nat) : W → W → W → W :=
  if g / 5 = 0 then SHAchoose else if g / 5 = 2 then SHAmajority else SHAparity

/-- Rounds `4g` to `4g+3`. -/
def hashOp (g : Nat) (d n m : BitVec 5) : Fields :=
  if g / 5 = 0 then .sha1c d n m else if g / 5 = 2 then .sha1m d n m else .sha1p d n m

theorem lane0 (s : Machine) (n : Nat) : (s.z n).setWidth 32 = lane (v s n) 0 := by
  simp only [lane, v, Nat.mul_zero]
  bv_decide

theorem add4_lanes (x y : BitVec 128) :
    (lanes (fun e => x.extractLsb' (e * 32) 32 + y.extractLsb' (e * 32) 32) 3) = add4 x y := by
  simp only [lanes, add4, quad, lane]
  bv_decide

theorem run_vadd (d n m : BitVec 5) (s : Machine) :
    execute (vadd d n m) s = some (s.writeZ d.toNat ((add4 (v s n.toNat) (v s m.toNat)).setWidth 2048)) := by
  simp only [vadd, execute, run,
    decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd]
  change some (s.writeZ d.toNat (((lanes (fun e => (v s n.toNat).extractLsb' (e * 32) 32 +
    (v s m.toNat).extractLsb' (e * 32) 32) 3).setWidth 128).setWidth 2048)) = _
  rw [add4_lanes, BitVec.setWidth_eq]

theorem run_sha1c (d n m : BitVec 5) (s : Machine) :
    execute (.sha1c d n m) s = some (s.writeZ d.toNat
      ((hashQ SHAchoose (v s d.toNat) ((s.z n.toNat).setWidth 32) (v s m.toNat)).setWidth 2048)) := by
  simp only [execute, run, decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose]
  rfl

theorem run_sha1p (d n m : BitVec 5) (s : Machine) :
    execute (.sha1p d n m) s = some (s.writeZ d.toNat
      ((hashQ SHAparity (v s d.toNat) ((s.z n.toNat).setWidth 32) (v s m.toNat)).setWidth 2048)) := by
  simp only [execute, run, decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity]
  rfl

theorem run_sha1m (d n m : BitVec 5) (s : Machine) :
    execute (.sha1m d n m) s = some (s.writeZ d.toNat
      ((hashQ SHAmajority (v s d.toNat) ((s.z n.toNat).setWidth 32) (v s m.toNat)).setWidth 2048)) := by
  simp only [execute, run, decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority]
  rfl

theorem run_sha1h (d n : BitVec 5) (s : Machine) :
    execute (.sha1h d n) s =
      some (s.writeZ d.toNat ((((s.z n.toNat).setWidth 32).rotateLeft 30).setWidth 2048)) := by
  simp only [execute, run, decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash,
    execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash]
  change some (s.writeZ d.toNat ((ROR ((s.z n.toNat).setWidth 32) 2).setWidth 2048)) = _
  have rot (x : W) : ROR x 2 = x.rotateLeft 30 := by rw [rotate]; bv_decide
  rw [rot]

theorem run_su0 (d n m : BitVec 5) (s : Machine) :
    execute (.sha1su0 d n m) s =
      some (s.writeZ d.toNat ((su0 (v s d.toNat) (v s n.toNat) (v s m.toNat)).setWidth 2048)) := by
  simp only [execute, run, decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0,
    execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0]
  rfl

theorem run_su1 (d n : BitVec 5) (s : Machine) :
    execute (.sha1su1 d n) s = some (s.writeZ d.toNat ((su1 (v s d.toNat) (v s n.toNat)).setWidth 2048)) := by
  simp only [execute, run, decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1,
    execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, ROL, Nat.reduceGT, Nat.reduceSub,
    Nat.reduceBEq]
  refine congrArg (fun x : BitVec 128 => some (s.writeZ d.toNat (x.setWidth 2048))) ?_
  simp only [su1, quad, lane, v, rotate, replaceBits]
  bv_decide

theorem run_rev32 (d n : BitVec 5) (s : Machine) :
    execute (rev32 d n) s = some (s.writeZ d.toNat ((rev32q (v s n.toNat)).setWidth 2048)) := by
  simp only [rev32, execute, run, decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
    execute_aarch64_instrs_vector_arithmetic_unary_rev]
  rfl

theorem run_vmov (d n : BitVec 5) (s : Machine) :
    execute (vmov d n) s = some (s.writeZ d.toNat ((v s n.toNat).setWidth 2048)) := by
  simp only [vmov, execute, run,
    decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr]
  change some (s.writeZ d.toNat ((v s n.toNat ||| v s n.toNat).setWidth 2048)) = _
  rw [BitVec.or_self]

theorem run_vzero (d : BitVec 5) (s : Machine) :
    execute (vzero d) s = some (s.writeZ d.toNat ((0 : BitVec 128).setWidth 2048)) := by
  simp only [vzero, execute, run,
    decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor]
  change some (s.writeZ d.toNat ((v s d.toNat ^^^ ((0 ^^^ v s d.toNat) &&& BitVec.allOnes 128)).setWidth 2048)) = _
  congr 3
  bv_decide

/-! ## Straight-line vector code -/

/-- Write a 128-bit value to vector register `d` and step to the next word. -/
def setV (s : Machine) (d : Nat) (x : BitVec 128) : Machine :=
  { s.writeZ d (x.setWidth 2048) with pc := s.pc + 4 }

theorem v_setV (s : Machine) (d j : Nat) (x : BitVec 128) :
    v (setV s d x) j = if j = d then x else v s j := by
  unfold v
  change (if j = d then x.setWidth 2048 else s.z j).setWidth 128 = _
  split
  · rw [BitVec.setWidth_setWidth_of_le x (by decide : 128 ≤ 2048), BitVec.setWidth_eq]
  · rfl

theorem z_setV (s : Machine) (d j : Nat) (x : BitVec 128) (h : j ≠ d) : (setV s d x).z j = s.z j := by
  simp [setV, Machine.writeZ, h]

theorem ext32 (y : W) : (y.setWidth 128).setWidth 2048 = y.setWidth 2048 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [hi, show i < 128 by omega]
  · simp [BitVec.getLsbD_of_ge y i (by omega)]

theorem line_vec {f : Fields} {fs : List Fields} {s : Machine} {d : Nat} {x : BitVec 128}
    (e : execute f s = some (s.writeZ d (x.setWidth 2048))) (br : f.branch = false) :
    line (f :: fs) s = line fs (setV s d x) :=
  line_cons e br rfl

theorem line_vadd (d n m : BitVec 5) (s : Machine) (fs : List Fields) :
    line (vadd d n m :: fs) s = line fs (setV s d.toNat (add4 (v s n.toNat) (v s m.toNat))) :=
  line_vec (run_vadd d n m s) rfl

theorem line_rev32 (d n : BitVec 5) (s : Machine) (fs : List Fields) :
    line (rev32 d n :: fs) s = line fs (setV s d.toNat (rev32q (v s n.toNat))) :=
  line_vec (run_rev32 d n s) rfl

theorem line_vmov (d n : BitVec 5) (s : Machine) (fs : List Fields) :
    line (vmov d n :: fs) s = line fs (setV s d.toNat (v s n.toNat)) :=
  line_vec (run_vmov d n s) rfl

theorem line_vzero (d : BitVec 5) (s : Machine) (fs : List Fields) :
    line (vzero d :: fs) s = line fs (setV s d.toNat 0) :=
  line_vec (run_vzero d s) rfl

theorem line_su0 (d n m : BitVec 5) (s : Machine) (fs : List Fields) :
    line (.sha1su0 d n m :: fs) s = line fs (setV s d.toNat (su0 (v s d.toNat) (v s n.toNat) (v s m.toNat))) :=
  line_vec (run_su0 d n m s) rfl

theorem line_su1 (d n : BitVec 5) (s : Machine) (fs : List Fields) :
    line (.sha1su1 d n :: fs) s = line fs (setV s d.toNat (su1 (v s d.toNat) (v s n.toNat))) :=
  line_vec (run_su1 d n s) rfl

theorem line_sha1h (d n : BitVec 5) (s : Machine) (fs : List Fields) :
    line (.sha1h d n :: fs) s =
      line fs (setV s d.toNat (((lane (v s n.toNat) 0).rotateLeft 30).setWidth 128)) := by
  refine line_vec ?_ rfl
  rw [run_sha1h, ext32, lane0]

theorem line_hash (g : Nat) (d n m : BitVec 5) (s : Machine) (fs : List Fields) :
    line (hashOp g d n m :: fs) s =
      line fs (setV s d.toNat (hashQ (F g) (v s d.toNat) (lane (v s n.toNat) 0) (v s m.toNat))) := by
  unfold hashOp F
  split
  · exact line_vec (by rw [run_sha1c, lane0]) rfl
  · split
    · exact line_vec (by rw [run_sha1m, lane0]) rfl
    · exact line_vec (by rw [run_sha1p, lane0]) rfl

/-! ## Vector transfers -/

theorem run_ld1q (s : Machine) :
    execute (.ld1Post 0 0 2 7 31 1 1) s = some ({ s.writeZ 0 ((readLE s.mem (s.x 0) 16).setWidth 2048) with
      trace := s.trace ++ starts (s.x 0) 4 4 }.writeX 0 (s.x 0 + 16)) := by
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
    execute_aarch64_instrs_memory_vector_multiple_no_wb]
  rfl

theorem run_ld1s (s : Machine) :
    execute (.ld1S 1 0 0 0 4 0 0 1 0) s = some { s.writeZ 1
      ((replaceBits (v s 1) 0 (readLE s.mem (s.x 0) 4)).setWidth 2048) with trace := s.trace ++ [s.x 0] } := by
  simp only [execute, run, decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
    execute_aarch64_instrs_memory_vector_single_no_wb_lane]
  rfl

theorem run_ld1k (s : Machine) :
    execute (.ld1 16 4 2 2 1 1) s = some { ((((s.writeZ 16 ((readLE s.mem (s.x 4) 16).setWidth 2048)).writeZ 17
      ((readLE s.mem (s.x 4 + 16) 16).setWidth 2048)).writeZ 18
      ((readLE s.mem (s.x 4 + 16 + 16) 16).setWidth 2048)).writeZ 19
      ((readLE s.mem (s.x 4 + 16 + 16 + 16) 16).setWidth 2048)) with
      trace := s.trace ++ starts (s.x 4) 4 4 ++ starts (s.x 4 + 16) 4 4 ++ starts (s.x 4 + 16 + 16) 4 4 ++
        starts (s.x 4 + 16 + 16 + 16) 4 4 } := by
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
    execute_aarch64_instrs_memory_vector_multiple_no_wb]
  rfl

theorem run_ld1m (s : Machine) :
    execute (.ld1Post 4 1 0 2 31 1 1) s = some ({ ((((s.writeZ 4 ((readLE s.mem (s.x 1) 16).setWidth 2048)).writeZ 5
      ((readLE s.mem (s.x 1 + 16) 16).setWidth 2048)).writeZ 6
      ((readLE s.mem (s.x 1 + 16 + 16) 16).setWidth 2048)).writeZ 7
      ((readLE s.mem (s.x 1 + 16 + 16 + 16) 16).setWidth 2048)) with
      trace := s.trace ++ starts (s.x 1) 1 16 ++ starts (s.x 1 + 16) 1 16 ++ starts (s.x 1 + 16 + 16) 1 16 ++
        starts (s.x 1 + 16 + 16 + 16) 1 16 }.writeX 1 (s.x 1 + 64)) := by
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
    execute_aarch64_instrs_memory_vector_multiple_no_wb]
  rfl

theorem run_st1q (s : Machine) :
    execute (.st1Post 0 0 2 7 31 0 1) s = some ({ s with
      mem := fun p => let i := (p - s.x 0).toNat; if i < 16 then (v s 0).extractLsb' (8*i) 8 else s.mem p,
      trace := s.trace ++ starts (s.x 0) 4 4 }.writeX 0 (s.x 0 + 16)) := by
  simp only [execute, run, decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
    execute_aarch64_instrs_memory_vector_multiple_no_wb]
  rfl

theorem run_st1s (s : Machine) :
    execute (.st1S 1 0 0 0 4 0 0 0 0) s = some { s with
      mem := fun p => let i := (p - s.x 0).toNat; if i < 4 then ((v s 1).extractLsb' 0 32).extractLsb' (8*i) 8
        else s.mem p,
      trace := s.trace ++ [s.x 0] } := by
  simp only [execute, run, decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
    execute_aarch64_instrs_memory_vector_single_no_wb_lane_store]
  rfl

theorem run_rewind (s : Machine) : execute (.subImm 0 0 16 0 0 1 1) s = some (s.writeX 0 (s.x 0 - 16)) := by
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_read, X_set]
  change some (s.writeX 0 ((AddWithCarry ((s.x 0).setWidth 64) (~~~(extend (16#12) 64)) 1).1.setWidth 64)) = _
  rw [minus]
  simp [extend]

end rind.aarch64.sha1Hw
