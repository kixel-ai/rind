module
public import Rind.X86_64.VpaesCipher
@[expose] public section

/-!
# The contract between vpaes key setup and the cipher cores

The schedule in memory is in traversal order. Round zero means the
first load in both directions. The inverse schedule stores the forward
keys in reverse order, applying InvMixColumns to its middle entries.
The equations below use the mask index and the key actually consumed
at each step, so the same forward recurrence applies to both lanes.
-/

namespace Rind.X86_64.Vpaes
open rind.vale

/-- The encryption schedule rotates the layout backward with each store. -/
def encKey (alg : Algorithm) (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  let k := roundKey alg key i
  let j := opposite (i % 4)
  if i = 0 then encode k else if i = nr alg then outputKey j k
  else permute j (forwardKey (encode k))

/-- The last store of the decryption schedule becomes the first load. -/
def decKey (alg : Algorithm) (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  let k := roundKey alg key (nr alg - i)
  if i = 0 then inverseBasis k else if i = nr alg then permute (i % 4) k
  else permute (i % 4) (backwardKey (encode k))

/-- The forward state just before the inversion circuit, after i middle rounds. -/
def encryptState (keys : Nat → Quad32) (v : Quad32) : Nat → Quad32
  | 0 => encode v ^^^ keys 0
  | i + 1 => forwardMix (row (11 + (i + 1) % 4)) (row (15 + (i + 1) % 4))
      (encryptState keys v i) (keys (i + 1))

/-- The corresponding inverse state, with XMM5 rotating in the other direction. -/
def decryptState (keys : Nat → Quad32) (v : Quad32) : Nat → Quad32
  | 0 => lookup (row 38) (v >>> 4) ^^^ (lookup (row 37) v ^^^ keys 0)
  | i + 1 => inverseMix (row (11 + opposite ((i + 1) % 4))) (decryptState keys v i) (keys (i + 1))

private theorem key_at (alg : Algorithm) (key : List (BitVec 32)) {i : Nat} (hi : i ≤ nr alg) :
    (keyToRoundKeys alg key)[i]! = roundKey alg key i := by
  rw [keyToRoundKeys_eq, getElem!_range_map _ (by omega)]

private theorem opp_opp (i : Nat) (hi : i < 4) : opposite (opposite i) = i := by
  interval_cases i <;> decide

private theorem prior (i : Nat) :
    (opposite ((i + 1) % 4) + 1) % 4 = opposite (i % 4) := by
  unfold opposite
  omega

theorem encrypt_state (alg : Algorithm) (key : List (BitVec 32)) (v : Quad32)
    (n : Nat) (hn : n < nr alg) :
    encryptState (encKey alg key) v n =
      permute (opposite (n % 4)) (encode
        (evalRounds (v ^^^ (keyToRoundKeys alg key)[0]!) (keyToRoundKeys alg key) n)) := by
  induction n with
  | zero =>
    rw [encryptState, evalRounds, key_at _ _ (by omega), encode_xor]
    exact (permute_zero _).symm
  | succ n ih =>
    rw [encryptState, ih (by omega), evalRounds, key_at _ _ (i := n + 1) (by omega),
      ← forward_mix (opposite_lt _), opp_opp _ (by omega), prior]
    simp only [encKey, Nat.succ_ne_zero, ite_false, ite_eq_right (show n + 1 ≠ nr alg by omega)]

/-- Last-round lookup and ShiftRows return FIPS 197 ciphertext in byte order. -/
theorem encrypt_result (alg : Algorithm) (key : List (BitVec 32)) (v : Quad32) :
    let keys := encKey alg key
    permute (nr alg % 4) (substitute 9 (encryptState keys v (nr alg - 1)) ^^^ keys (nr alg)) =
      aesEncrypt alg key v := by
  have hn : 0 < nr alg := by cases alg <;> decide
  let n := nr alg - 1
  have h : n + 1 = nr alg := by omega
  have hp : (opposite (nr alg % 4) + 1) % 4 = opposite (n % 4) := by rw [← h, prior]
  dsimp only
  rw [encrypt_state _ _ _ _ (by omega), aesEncrypt, evalCipher, key_at _ _ le_rfl,
    ← forward_last (opposite_lt (nr alg % 4)), opp_opp _ (by omega), hp]
  simp only [n, encKey, ite_eq_right (show nr alg ≠ 0 by omega), ite_true]

/-- Running the remaining inverse rounds from the current state gives
the same result as running every inverse round from the input. -/
theorem decrypt_state (alg : Algorithm) (key : List (BitVec 32)) (v : Quad32)
    (n : Nat) (hn : n < nr alg) :
    let dw := eqInvRoundKeys alg (keyToRoundKeys alg key)
    ∃ w, decryptState (decKey alg key) v n = permute (n % 4) (inverseBasis w) ∧
      eqInvRounds dw w (nr alg - 1 - n) =
        eqInvRounds dw (v ^^^ dw[nr alg]!) (nr alg - 1) := by
  let dw := eqInvRoundKeys alg (keyToRoundKeys alg key)
  induction n with
  | zero =>
    refine ⟨v ^^^ dw[nr alg]!, ?_, rfl⟩
    have e : dw[nr alg]! = roundKey alg key (nr alg) := by
      unfold dw
      rw [eqInvRoundKeys, getElem!_range_map _ (by omega),
        ite_eq_left (Or.inr rfl), key_at _ _ le_rfl]
    rw [decryptState, permute_zero, e]
    exact inverse_initial v _
  | succ n ih =>
    obtain ⟨w, hw, he⟩ := ih (by omega)
    let k := roundKey alg key (nr alg - (n + 1))
    refine ⟨eqInvRound w (invMixColumns k), ?_, ?_⟩
    · rw [decryptState, hw, ← inverse_mix (by omega),
        show ((n + 1) % 4 + 3) % 4 = n % 4 by omega]
      simp only [decKey, Nat.succ_ne_zero, ite_false, ite_eq_right (show n + 1 ≠ nr alg by omega), k]
    · have hd : dw[nr alg - 1 - (n + 1) + 1]! = invMixColumns k := by
        unfold dw
        rw [eqInvRoundKeys, getElem!_range_map _ (by omega), ite_eq_right (by omega),
          key_at _ _ (by omega), show nr alg - 1 - (n + 1) + 1 = nr alg - (n + 1) by omega]
      rw [← he, show nr alg - 1 - n = nr alg - 1 - (n + 1) + 1 by omega, eqInvRounds]
      change _ = eqInvRounds dw (_ ^^^ dw[_]!) _
      rw [hd]
      rfl

/-- The final inverse S-boxes, key and permutation return FIPS 197 plaintext. -/
theorem decrypt_result (alg : Algorithm) (key : List (BitVec 32)) (v : Quad32) :
    let keys := decKey alg key
    permute (opposite (nr alg % 4))
      (substitute 47 (decryptState keys v (nr alg - 1)) ^^^ keys (nr alg)) =
      aesDecrypt alg key v := by
  have hn : 0 < nr alg := by cases alg <;> decide
  obtain ⟨w, hw, he⟩ := decrypt_state alg key v (nr alg - 1) (by omega)
  simp only [Nat.sub_self, eqInvRounds] at he
  have e : (eqInvRoundKeys alg (keyToRoundKeys alg key))[0]! = roundKey alg key 0 := by
    rw [eqInvRoundKeys, getElem!_range_map _ (by omega), ite_eq_left (Or.inl rfl), key_at _ _ (by omega)]
  dsimp only
  rw [aesDecrypt, eqInvCipher, ← he, e, hw, ← inverse_last (by omega : nr alg % 4 < 4),
    show (nr alg % 4 + 3) % 4 = (nr alg - 1) % 4 by omega]
  simp only [decKey, ite_eq_right (show nr alg ≠ 0 by omega), ite_true, Nat.sub_self]

end Rind.X86_64.Vpaes
