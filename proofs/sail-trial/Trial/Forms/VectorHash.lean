module
public import Trial.Vector
@[expose] public section

/-! SHA-512 and SHA-1's schedule. -/

namespace Trial
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

/-! ## Parts of a register, written one after another -/

theorem replaced (x : BitVec 128) (lo : Nat) (y : BitVec w) : ArmPilot.replaceBits x lo y = Sail.BitVec.updateSubrange' x lo w y := (replace x lo y).symm
theorem part_same {v : BitVec N} (h : lo + w ≤ N) : (Sail.BitVec.updateSubrange' v lo w x).extractLsb' lo w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', update_getLsbD _ _ _ h]
  simp [hj, show lo ≤ lo + j ∧ lo + j < lo + w by omega]
theorem part_other {v : BitVec N} (h : lo + w ≤ N) (d : lo' + w' ≤ lo ∨ lo + w ≤ lo') :
    (Sail.BitVec.updateSubrange' v lo w x).extractLsb' lo' w' = v.extractLsb' lo' w' := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', update_getLsbD _ _ _ h, BitVec.getLsbD_extractLsb']
  simp [hj, show ¬ (lo ≤ lo' + j ∧ lo' + j < lo + w) by omega]
theorem part_twice {v : BitVec N} (h : lo + w ≤ N) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v lo w x) lo w y = Sail.BitVec.updateSubrange' v lo w y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [update_getLsbD _ _ _ h, update_getLsbD _ _ _ h, update_getLsbD _ _ _ h]; split <;> rfl
/-- Both halves written: the old value is gone. -/
theorem halves (v : BitVec 128) (x y : BitVec 64) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 64 64 x) 0 64 y = x ++ y := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide
theorem halves' (v : BitVec 128) (x y : BitVec 64) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 0 64 y) 64 64 x = x ++ y := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide
theorem words (v : BitVec 128) (a b c d : BitVec 32) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 0 32 a) 32 32 b) 64 32 c) 96 32 d = d ++ c ++ b ++ a := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide

variable [Hooks] [El0]


/-- An equation between registers written in parts. -/
scoped macro "parts" : tactic => `(tactic| (
  simp only [sail, replaced, Sail.BitVec.updateSubrange, ror _ _ (show 0 < 64 by decide)] <;> widths <;>
  (try simp (disch := decide) only [part_same, part_other, part_twice, halves, halves', words])))

macro_rules | `(tactic| go1) => `(tactic| with_reducible exact V_set' (by side) (by vwidth) (by parts))

theorem sha512hExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha512_sha512h d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha512_sha512h d m n) := by
  heads; go

theorem sha512h2Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha512_sha512h2 d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha512_sha512h2 d m n) := by
  heads; go

theorem sha512su0Exec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha512_sha512su0 d n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha512_sha512su0 d n) := by
  heads; go

theorem sha512su1Exec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha512_sha512su1 d m n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha512_sha512su1 d m n) := by
  heads; go

theorem sha1hExec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash d n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash d n) := by
  heads; go

theorem sha1su1Exec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 d n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 d n) := by
  heads; go

/-- Hash instructions without a loop. -/
def isHash : ArmPilot.Fields → Bool
  | .sha512h .. | .sha512h2 .. | .sha512su0 .. | .sha512su1 .. | .sha1h .. | .sha1su1 .. => true
  | _ => false

theorem hash : ∀ f, isHash f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form skip by [sha512hExec, sha512h2Exec, sha512su0Exec, sha512su1Exec, sha1hExec, sha1su1Exec]
