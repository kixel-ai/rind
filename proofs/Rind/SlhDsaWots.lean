module
public import Rind.SlhDsa
import Rind.Sha2Lemmas
import all Rind.SlhDsa
public section

/-! WOTS+ reconstruction for SLH-DSA. Signing with TreeHash already has
the public key for the selected leaf. FIPS 205 instead reconstructs the leaf
from its WOTS+ signature when computing the next XMSS root. -/

namespace rind.spec.slhdsa

private theorem length_F (P : Params) (hn : P.n ≤ 32) (pkSeed ADRS M : List Byte) :
    (F P pkSeed ADRS M).length = P.n := by
  cases h : P.family with
  | shake => simp only [F, h, shake256, sponge, squeeze, List.length_map, List.length_range]
  | sha2 => simp only [F, h, List.length_take, sha256_hash_length, Nat.min_eq_left hn]

private theorem length_PRF (P : Params) (hn : P.n ≤ 32) (pkSeed skSeed ADRS : List Byte) :
    (PRF P pkSeed skSeed ADRS).length = P.n := by
  simpa only [PRF, F] using length_F P hn pkSeed ADRS skSeed

private theorem base2b_lt (X : List Byte) (b outLen : Nat) :
    ∀ d ∈ base2b X b outLen, d < 2 ^ b := by
  unfold base2b
  have go : ∀ n i bits total, ∀ d ∈ base2b.go X b n i bits total, d < 2 ^ b := by
    intro n
    induction n with
    | zero => simp [base2b.go]
    | succ n ih =>
      intro i bits total d
      simp only [base2b.go, List.mem_cons]
      rintro (rfl | hd)
      · exact Nat.mod_lt _ (by positivity)
      · exact ih _ _ _ _ hd
  exact go outLen 0 0 0

private theorem wotsMsg_digit_le (P : Params) (M : List Byte) (i : Nat) :
    (wotsMsg P M)[i]! ≤ Params.w - 1 := by
  by_cases hi : i < (wotsMsg P M).length
  · rw [getElem!_pos (wotsMsg P M) i hi]
    have hm := List.getElem_mem (l := wotsMsg P M) hi
    unfold wotsMsg at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Nat.le_sub_one_of_lt (base2b_lt _ _ _ _ hm)
    · exact Nat.le_sub_one_of_lt (base2b_lt _ _ _ _ hm)
  · simp [getElem!_neg (wotsMsg P M) i hi]

private theorem chain_succ (P : Params) (X : List Byte) (i s : Nat) (pkSeed ADRS : List Byte) :
    chain P X i (s + 1) pkSeed ADRS =
      F P pkSeed (setHashAddress ADRS (i + s)) (chain P X i s pkSeed ADRS) := by
  simp [chain, List.range_succ, List.foldl_append]

/-- Continuing a WOTS+ chain at the next hash address is a single longer chain. -/
theorem chain_append (P : Params) (X : List Byte) (i s t : Nat) (pkSeed ADRS : List Byte) :
    chain P (chain P X i s pkSeed ADRS) (i + s) t pkSeed ADRS =
      chain P X i (s + t) pkSeed ADRS := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show s + (t + 1) = s + t + 1 by omega, chain_succ, chain_succ, ih, Nat.add_assoc]

private theorem length_chain (P : Params) (hn : P.n ≤ 32) (X : List Byte)
    (hX : X.length = P.n) (i s : Nat) (pkSeed ADRS : List Byte) :
    (chain P X i s pkSeed ADRS).length = P.n := by
  cases s with
  | zero => exact hX
  | succ s => rw [chain_succ, length_F P hn]

private theorem flatMap_length {α : Type} (f : Nat → List α) (sz : Nat)
    (hf : ∀ j, (f j).length = sz) (n : Nat) :
    ((List.range n).flatMap f).length = n * sz := by
  simp [List.length_flatMap, hf]

private theorem flatMap_slice {α : Type} (f : Nat → List α) (sz : Nat)
    (hf : ∀ j, (f j).length = sz) (n i : Nat) (hi : i < n) :
    (((List.range n).flatMap f).drop (i * sz)).take sz = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := flatMap_length f sz hf n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hid : i < n
    · rw [List.drop_append_of_le_length (hl ▸ Nat.mul_le_mul_right sz (Nat.le_of_lt hid)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hl, ← Nat.sub_mul]
          exact Nat.le_mul_of_pos_left sz (by omega)), ih hid]
    · have : i = n := by omega
      subst i
      rw [List.drop_left' hl, List.take_of_length_le (hf n).le]

/-- A WOTS+ signature reconstructs the public key for the same address. -/
theorem wotsPkFromSig_wotsSign (P : Params) (hn : P.n ≤ 32) (M skSeed pkSeed ADRS : List Byte) :
    wotsPkFromSig P (wotsSign P M skSeed pkSeed ADRS) M pkSeed ADRS =
      wotsPkGen P skSeed pkSeed ADRS := by
  unfold wotsPkFromSig wotsPkGen wotsSign
  dsimp only
  apply congrArg (T P pkSeed _)
  apply List.flatMap_congr
  intro i hi
  let secret (j : Nat) := PRF P pkSeed skSeed
    (setChainAddress (setKeyPairAddress (setTypeAndClear ADRS WOTS_PRF) (getKeyPairAddress ADRS)) j)
  have hlen (j : Nat) :
      (chain P (secret j) 0 (wotsMsg P M)[j]! pkSeed (setChainAddress ADRS j)).length = P.n :=
    length_chain P hn _ (length_PRF P hn _ _ _) _ _ _ _
  rw [flatMap_slice _ P.n hlen P.len i (List.mem_range.mp hi)]
  simpa only [Nat.zero_add, Nat.add_sub_of_le (wotsMsg_digit_le P M i)] using
    chain_append P (secret i) 0 (wotsMsg P M)[i]! (Params.w - 1 - (wotsMsg P M)[i]!) pkSeed
      (setChainAddress ADRS i)

end rind.spec.slhdsa
