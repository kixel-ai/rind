module
public import ArmPilot.Simd
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem words (d n m : VReg) :
    Decodes (.vop (.sha1 .c d n m)) (.sha1c (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha1 .p d n m)) (.sha1p (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha1 .m d n m)) (.sha1m (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha1h d n)) (.sha1h (vec d) (vec n)) ∧
    Decodes (.vop (.sha1su0 d n m)) (.sha1su0 (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha1su1 d n)) (.sha1su1 (vec d) (vec n)) ∧
    Decodes (.vop (.sha256h d n m)) (.sha256h (vec d) (vec n) 0 (vec m)) ∧
    Decodes (.vop (.sha256h2 d n m)) (.sha256h2 (vec d) (vec n) 1 (vec m)) ∧
    Decodes (.vop (.sha256su0 d n)) (.sha256su0 (vec d) (vec n)) ∧
    Decodes (.vop (.sha256su1 d n m)) (.sha256su1 (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha512h d n m)) (.sha512h (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha512h2 d n m)) (.sha512h2 (vec d) (vec n) (vec m)) ∧
    Decodes (.vop (.sha512su0 d n)) (.sha512su0 (vec d) (vec n)) ∧
    Decodes (.vop (.sha512su1 d n m)) (.sha512su1 (vec d) (vec n) (vec m)) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Decodes, Instr.encode, VOp.encode, Enc.v2, Enc.v3, Enc.rdnm, Option.map_some,
      Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

private theorem step1 (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (word : BitVec 32) (state : BitVec 32 × BitVec 128) : round1 f word state = sha1Step f word state := by
  obtain ⟨y, x⟩ := state
  apply Prod.ext <;> simp [round1, sha1Step, vword, ofVWords, replaceBits] <;> bv_decide

private theorem step256 (word : BitVec 32) (state : BitVec 128 × BitVec 128) :
    round256 word state = sha256Step word state := by
  obtain ⟨x, y⟩ := state
  apply Prod.ext <;> simp [round256, sha256Step, vword, ofVWords, replaceBits,
    SHAchoose, SHAmajority, SHAhashSIGMA0, SHAhashSIGMA1, shaChoose, shaMajority,
    shaHashSigma0, shaHashSigma1, rotate] <;> bv_decide

private theorem hash256 (x y w : BitVec 128) (part : Bool) :
    SHA256hash x y w part = pure (sha256Hash x y w part) := by
  simp only [SHA256hash, step256]
  rfl

private theorem lowWord (v : BitVec 2048) : vword (v.setWidth 128) 0 = v.setWidth 32 := by
  change (v.setWidth 128).setWidth 32 = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)]

private theorem readV (a : Machine) (n : Nat) (f : BitVec 128 → SailM Unit) :
    ((V_read n 128 >>= f).run a) = (f ((a.z n).setWidth 128)).run a := rfl

private theorem writeV (a : Machine) (d : Nat) (v : BitVec 128) :
    ((V_set d 128 v).run a).map Prod.snd = some (a.writeZ d (v.setWidth 2048)) := rfl

theorem sha1_ops (d n m : VReg) :
    (∀ op, Refines execute (.vop (.sha1 op d n m))) ∧
    Refines execute (.vop (.sha1h d n)) ∧ Refines execute (.vop (.sha1su0 d n m)) ∧
    Refines execute (.vop (.sha1su1 d n)) := by
  obtain ⟨c, p, maj, h, su0, su1, _⟩ := words d n m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op
    let value := fun s : State => sha1Hash op.f (s.v d) (vword (s.v n) 0) (s.v m)
    cases op
    case' c => apply simd_refines (d := d) (value := value) c rfl (fun _ => rfl)
    case' p => apply simd_refines (d := d) (value := value) p rfl (fun _ => rfl)
    case' m => apply simd_refines (d := d) (value := value) maj rfl (fun _ => rfl)
    all_goals
      intro s a rel
      simp only [value, execute, run, vec_nat, ← rel.low,
        decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
        decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity,
        decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority,
        execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
        execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity,
        execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, step1]
      rw [lowWord]
      rfl
  · apply simd_refines (d := d) (value := fun s =>
      ((vword (s.v n) 0).rotateLeft 30).setWidth 128) h rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash]
    change some (a.writeZ d.index ((ROR ((a.z n.index).setWidth 32) 2).setWidth 2048)) = _
    have rot (v : BitVec 32) : ROR v 2 = v.rotateLeft 30 := by rw [rotate]; bv_decide
    simp [rot, lowWord]
  · apply simd_refines (d := d) (value := fun s => sha1Su0 (s.v d) (s.v n) (s.v m)) su0 rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0]
    rfl
  · apply simd_refines (d := d) (value := fun s => sha1Su1 (s.v d) (s.v n)) su1 rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1,
      execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, readV, ROL,
      Nat.reduceGT, Nat.reduceSub, Nat.reduceBEq, writeV]
    refine congrArg (fun x : BitVec 128 => some (a.writeZ d.index (x.setWidth 2048))) ?_
    simp [rotate, sha1Su1, vword, ofVWords, replaceBits]
    bv_decide

theorem sha256_ops (d n m : VReg) :
    Refines execute (.vop (.sha256h d n m)) ∧ Refines execute (.vop (.sha256h2 d n m)) ∧
    Refines execute (.vop (.sha256su0 d n)) ∧ Refines execute (.vop (.sha256su1 d n m)) := by
  obtain ⟨_, _, _, _, _, _, h, h2, su0, su1, _⟩ := words d n m
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply simd_refines (d := d) (value := fun s => sha256Hash (s.v d) (s.v n) (s.v m) true) h rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash,
      execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, hash256]
    rfl
  · apply simd_refines (d := d) (value := fun s => sha256Hash (s.v n) (s.v d) (s.v m) false) h2 rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash,
      execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, hash256]
    rfl
  · apply simd_refines (d := d) (value := fun s => sha256Su0 (s.v d) (s.v n)) su0 rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0,
      execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, readV, writeV]
    refine congrArg (fun x : BitVec 128 => some (a.writeZ d.index (x.setWidth 2048))) ?_
    simp [sha256Su0, lanes, vword, ofVWords, rotate]
    bv_decide
  · apply simd_refines (d := d) (value := fun s => sha256Su1 (s.v d) (s.v n) (s.v m)) su1 rfl (fun _ => rfl)
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low, decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1,
      execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, readV, writeV]
    refine congrArg (fun x : BitVec 128 => some (a.writeZ d.index (x.setWidth 2048))) ?_
    simp [sha256Su1, lanes, vword, ofVWords, rotate]
    bv_decide

theorem sha512_ops (d n m : VReg) :
    Refines execute (.vop (.sha512h d n m)) ∧ Refines execute (.vop (.sha512h2 d n m)) ∧
    Refines execute (.vop (.sha512su0 d n)) ∧ Refines execute (.vop (.sha512su1 d n m)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, h2, su0, su1⟩ := words d n m
  refine ⟨?_, ?_, ?_, ?_⟩
  case' refine_1 => apply simd_refines (d := d) (value := fun s => sha512H (s.v d) (s.v n) (s.v m)) h rfl (fun _ => rfl)
  case' refine_2 => apply simd_refines (d := d) (value := fun s => sha512H2 (s.v d) (s.v n) (s.v m)) h2 rfl (fun _ => rfl)
  case' refine_3 => apply simd_refines (d := d) (value := fun s => sha512Su0 (s.v d) (s.v n)) su0 rfl (fun _ => rfl)
  case' refine_4 => apply simd_refines (d := d) (value := fun s => sha512Su1 (s.v d) (s.v n) (s.v m)) su1 rfl (fun _ => rfl)
  all_goals
    intro s a rel
    simp only [execute, run, vec_nat, ← rel.low,
      decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h,
      decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2,
      decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0,
      decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1,
      execute_aarch64_instrs_vector_crypto_sha512_sha512h,
      execute_aarch64_instrs_vector_crypto_sha512_sha512h2,
      execute_aarch64_instrs_vector_crypto_sha512_sha512su0,
      execute_aarch64_instrs_vector_crypto_sha512_sha512su1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, readV, writeV]
    refine congrArg (fun x : BitVec 128 => some (a.writeZ d.index (x.setWidth 2048))) ?_
    simp [sha512H, sha512H2, sha512Su0, sha512Su1,
      vdword, ofVDwords, rotate, ror3, replaceBits]
    bv_decide

end ArmPilot
