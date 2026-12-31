module
public import Rind.Exec.ChaCha
public section

namespace rind.spec

/-! ## ChaCha20 and QUIC header protection -/

/-- ChaCha20 of five zero bytes is the first five of its keystream block. -/
theorem chacha20.headerProtectionMask_eq (key sample : List (BitVec 8)) :
    chacha20.headerProtectionMask key sample =
      (chacha20.block key (chacha20.le32 sample[0]! sample[1]! sample[2]! sample[3]!) (sample.drop 4)).take 5 := by
  simp only [chacha20.headerProtectionMask, chacha20.encrypt]
  generalize chacha20.le32 _ _ _ _ = c
  rw [show List.range ((([0, 0, 0, 0, 0] : List (BitVec 8)).length + 63) / 64) = [0] from rfl]
  simp only [List.flatMap_singleton, Nat.mul_zero, List.drop_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  generalize chacha20.block key c _ = b
  rcases b with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp

end rind.spec
