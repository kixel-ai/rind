module
public import Trial.Vector
@[expose] public section

/-! The AES instructions. -/

namespace Trial
open Armv9
set_option maxHeartbeats 200000
set_option autoImplicit true

theorem ff02 (b : BitVec 8) : Functions.FFmul02 b = ArmPilot.FFmul02 b := by simp only [Functions.FFmul02, ArmPilot.FFmul02, sail, Sail.BitVec.slice]
theorem ff03 (b : BitVec 8) : Functions.FFmul03 b = ArmPilot.FFmul03 b := by simp only [Functions.FFmul03, ArmPilot.FFmul03, sail, Sail.BitVec.slice]
theorem ff09 (b : BitVec 8) : Functions.FFmul09 b = ArmPilot.FFmul09 b := by simp only [Functions.FFmul09, ArmPilot.FFmul09, sail, Sail.BitVec.slice]
theorem ff0B (b : BitVec 8) : Functions.FFmul0B b = ArmPilot.FFmul0B b := by simp only [Functions.FFmul0B, ArmPilot.FFmul0B, sail, Sail.BitVec.slice]
theorem ff0D (b : BitVec 8) : Functions.FFmul0D b = ArmPilot.FFmul0D b := by simp only [Functions.FFmul0D, ArmPilot.FFmul0D, sail, Sail.BitVec.slice]
theorem ff0E (b : BitVec 8) : Functions.FFmul0E b = ArmPilot.FFmul0E b := by simp only [Functions.FFmul0E, ArmPilot.FFmul0E, sail, Sail.BitVec.slice]

/-- The sixteen bytes of a register. -/
theorem bytes (g : Nat → BitVec 8) : ArmPilot.lanes g 15 =
    g 15 ++ g 14 ++ g 13 ++ g 12 ++ g 11 ++ g 10 ++ g 9 ++ g 8 ++ g 7 ++ g 6 ++ g 5 ++ g 4 ++ g 3 ++ g 2 ++ g 1 ++ g 0 := by
  show @Eq (BitVec 128) (g 15 ++ (g 14 ++ (g 13 ++ (g 12 ++ (g 11 ++ (g 10 ++ (g 9 ++ (g 8 ++ (g 7 ++ (g 6 ++ (g 5 ++ (g 4 ++ (g 3 ++ (g 2 ++ (g 1 ++ g 0))))))))))))))) _
  bv_decide

theorem shiftRows (x : BitVec 128) : Functions.AESShiftRows x = ArmPilot.AESShiftRows x := rfl
theorem invShiftRows (x : BitVec 128) : Functions.AESInvShiftRows x = ArmPilot.AESInvShiftRows x := rfl

/-- A loop of four steps that do nothing but compute. -/
theorem fourSteps [Monad m] [LawfulMonad m] (f : Int → β → β) (s : β) :
    forIn ({ start := 0, stop := 3, step := 1, step_pos := ne } : Sail.IntRange) s (fun i s => (Pure.pure (.yield (f i s)) : m (ForInStep β))) =
      Pure.pure (f 3 (f 2 (f 1 (f 0 s)))) := by
  show (forIn [(0 : Int), 1, 2, 3] s _ : m β) = _
  simp only [List.forIn_cons, List.forIn_nil, pure_bind]

theorem column (v : BitVec 32) (a b c d : BitVec 8) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v 0 8 a) 8 8 b) 16 8 c) 24 8 d = d ++ c ++ b ++ a := by
  simp only [Sail.BitVec.updateSubrange']; bv_decide
theorem byte0 (a b c d : BitVec 8) : (d ++ c ++ b ++ a).extractLsb' 0 8 = a := by bv_decide
theorem byte1 (a b c d : BitVec 8) : (d ++ c ++ b ++ a).extractLsb' 8 8 = b := by bv_decide
theorem byte2 (a b c d : BitVec 8) : (d ++ c ++ b ++ a).extractLsb' 16 8 = c := by bv_decide
theorem byte3 (a b c d : BitVec 8) : (d ++ c ++ b ++ a).extractLsb' 24 8 = d := by bv_decide

variable [Hooks] [El0]

theorem subBytes (x : BitVec 128) : Refines Eq (Functions.AESSubBytes x) (ArmPilot.AESSubBytes x) := by
  heads; go
  rw [loop _ 16 (by rfl)]
  refine Refines.lanes (D := 128) (fun i => ArmPilot.sbox (x.extractLsb' (i * 8) 8)) (fun s => s) rfl (by decide) ?_ ?_
  · intro i _ s
    exact Puts.pure rfl rfl (by simp only [ArmPilot.sbox, Sail.BitVec.slice]; rfl)
  · intro s e; exact .pure (by rw [e]; exact BitVec.setWidth_eq _)
theorem invSubBytes (x : BitVec 128) : Refines Eq (Functions.AESInvSubBytes x) (ArmPilot.AESInvSubBytes x) := by
  heads; go
  rw [loop _ 16 (by rfl)]
  refine Refines.lanes (D := 128) (fun i => ArmPilot.invSbox (x.extractLsb' (i * 8) 8)) (fun s => s) rfl (by decide) ?_ ?_
  · intro i _ s
    exact Puts.pure rfl rfl (by simp only [ArmPilot.invSbox, Sail.BitVec.slice]; rfl)
  · intro s e; exact .pure (by rw [e]; exact BitVec.setWidth_eq _)

omit [Hooks] [El0] in
theorem join {a a' : BitVec v} {b b' : BitVec w} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := by rw [h, h']
/-- Four columns, one byte of each row at a time. -/
scoped macro "mix" : tactic => `(tactic| (
  heads; go
  rw [fourSteps]
  simp only [pure_bind, Sail.set_slice, Sail.BitVec.slice, bytes, ff02, ff03, ff09, ff0B, ff0D, ff0E]
  closed
  simp only [column, byte0, byte1, byte2, byte3]
  refine .pure ?_
  first | with_reducible rfl | ((repeat' (refine join ?_ ?_)) <;> ac_rfl)))
theorem mixColumns (x : BitVec 128) : Refines Eq (Functions.AESMixColumns x) (ArmPilot.AESMixColumns x) := by mix
theorem invMixColumns (x : BitVec 128) : Refines Eq (Functions.AESInvMixColumns x) (ArmPilot.AESInvMixColumns x) := by mix

theorem aesMixExec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_aes_mix d c n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_aes_mix d c n) := by
  cases c <;> (
    heads; tidy; go1; tidy; go1; tidy
    refine Refines.skip undefinedBits fun _ _ => Refines.bind (by first | with_reducible exact mixColumns _ | with_reducible exact invMixColumns _) ?_
    intro _ _ e; exact V_set' ‹_› (by simp) e)

theorem aesRoundExec (hd : d ≤ 31) (hn : n ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_crypto_aes_round d c n)
    (ArmPilot.execute_aarch64_instrs_vector_crypto_aes_round d c n) := by
  cases c <;> (
    heads; tidy; go1; tidy; go1; tidy; go1; tidy
    simp only [shiftRows, invShiftRows]
    refine Refines.bind (by first | with_reducible exact subBytes _ | with_reducible exact invSubBytes _) ?_
    intro _ _ e; exact V_set' ‹_› (by simp) e)

/-- AES's instructions. -/
def isAes : ArmPilot.Fields → Bool
  | .aese .. | .aesd .. | .aesmc .. | .aesimc .. => true
  | _ => false

theorem aes : ∀ f, isAes f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form skip by [aesMixExec, aesRoundExec]
