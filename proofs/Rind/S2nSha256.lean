module
public import Rind.Exec.Fips256
public import Rind.Exec.S2nSha256
public import Rind.HashSpec
@[expose] public section
open rind.spec

namespace rind.spec.sha256

/-- Cryptol sums the same four schedule terms as FIPS 180-4 in reverse order. -/
theorem schedule_eq_fips (M : List (BitVec 32)) : schedule M = fips256.schedule M := by
  unfold schedule fips256.schedule
  apply congrArg (fun step => (List.range 48).foldl step M)
  funext W t
  unfold smallSigma0 smallSigma1 fips256.smallSigma0 fips256.smallSigma1
  ac_rfl

/-- HashSpec's byte-oriented compression is Cryptol's `processBlock_Common`
on the block's big-endian words. -/
theorem compress_eq_fips (H : List (BitVec 32)) (b : List Byte) :
    compress H b = fips256.compressBlock H (words b) := by
  rw [compress, fips256.compressBlock, schedule_eq_fips]
  rfl

end rind.spec.sha256

namespace rind.spec.s2n

/-! The bridge to `Rind.HashSpec`. -/

theorem constants_eq : constants = sha256.K := rfl

theorem choose_eq (x y z : BitVec 32) : choose x y z = ch x y z := by
  unfold choose ch; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem maj_eq (x y z : BitVec 32) : maj x y z = rind.spec.maj x y z := by
  unfold maj rind.spec.maj; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem msgSigma0_eq (x : BitVec 32) : msgSigma0 x = sha256.smallSigma0 x := by
  simp only [msgSigma0, sha256.smallSigma0, BitVec.xor_assoc]

theorem msgSigma1_eq (x : BitVec 32) : msgSigma1 x = sha256.smallSigma1 x := by
  simp only [msgSigma1, sha256.smallSigma1, BitVec.xor_assoc]

theorem hashSigma0_eq (x : BitVec 32) : hashSigma0 x = sha256.bigSigma0 x := by
  simp only [hashSigma0, sha256.bigSigma0, BitVec.xor_assoc]

theorem hashSigma1_eq (x : BitVec 32) : hashSigma1 x = sha256.bigSigma1 x := by
  simp only [hashSigma1, sha256.bigSigma1, BitVec.xor_assoc]

theorem msgSchedule_lt (m : List (BitVec 32)) {t : Nat} (ht : t < 16) : msgSchedule m t = m[t]! := by
  rw [msgSchedule]; simp [ht]

theorem msgSchedule_add16 (m : List (BitVec 32)) (t : Nat) :
    msgSchedule m (t + 16) = sha256.smallSigma1 (msgSchedule m (t + 14)) + msgSchedule m (t + 9) +
      sha256.smallSigma0 (msgSchedule m (t + 1)) + msgSchedule m t := by
  rw [msgSchedule]
  simp only [show ¬ t + 16 < 16 by omega, ite_false, show t + 16 - 2 = t + 14 by omega,
    show t + 16 - 7 = t + 9 by omega, show t + 16 - 15 = t + 1 by omega,
    show t + 16 - 16 = t by omega, msgSigma0_eq, msgSigma1_eq, BitVec.add_assoc]

theorem W_add16 (M : List (BitVec 32)) (t : Nat) :
    s2n.msgSchedule M (t + 16) = sha256.smallSigma1 (s2n.msgSchedule M (t + 14)) +
      (sha256.smallSigma0 (s2n.msgSchedule M (t + 1)) + s2n.msgSchedule M t) +
      s2n.msgSchedule M (t + 9) := by
  rw [s2n.msgSchedule_add16]; ac_rfl

theorem hashBlocks_congr {m m' : Nat → List (BitVec 32)} (H : List (BitVec 32)) {n : Nat}
    (h : ∀ i < n, m' i = m i) : s2n.hashBlocks m' H n = s2n.hashBlocks m H n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [s2n.hashBlocks, h n (by omega), ih fun i hi => h i (by omega)]

theorem list8 : ∀ l : List (BitVec 32), l.length = 8 →
    [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!] = l
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- The first `16 + k` words of `Rind.HashSpec`'s schedule, after `k` of its
steps, are `msgSchedule`'s. -/
theorem schedule_prefix (M : List (BitVec 32)) (hM : M.length = 16) (k : Nat) (hk : k ≤ 48) :
    let W := (List.range k).foldl
      (fun W t => W ++ [sha256.smallSigma1 W[t + 14]! + W[t + 9]! + sha256.smallSigma0 W[t + 1]! + W[t]!]) M
    W.length = 16 + k ∧ ∀ t < 16 + k, W[t]! = msgSchedule M t := by
  induction k with
  | zero =>
    refine ⟨by simpa using hM, fun t ht => ?_⟩
    simp [msgSchedule_lt M (show t < 16 by omega)]
  | succ k ih =>
    obtain ⟨hl, hW⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hX : (List.range k).foldl _ M = X at hl hW
    refine ⟨by simp [hl]; omega, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (16 + k) with h | h
    · rw [← hW t h]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show t < X.length by omega)]
    · have ht' : t = k + 16 := by omega
      subst ht'
      have last : ∀ v : BitVec 32, (X ++ [v])[k + 16]! = v := fun v => by
        simp [show k + 16 = X.length by omega]
      rw [last, msgSchedule_add16, hW _ (by omega), hW _ (by omega), hW _ (by omega), hW _ (by omega)]

theorem schedule_getElem (M : List (BitVec 32)) (hM : M.length = 16) {t : Nat} (ht : t < 64) :
    (sha256.schedule M)[t]! = msgSchedule M t :=
  (schedule_prefix M hM 48 le_rfl).2 t ht

/-- `Rind.HashSpec`'s round is `round`. -/
theorem round_eq (s : List (BitVec 32)) (k w : BitVec 32) :
    (let T1 := s[7]! + sha256.bigSigma1 s[4]! + ch s[4]! s[5]! s[6]! + k + w
     let T2 := sha256.bigSigma0 s[0]! + rind.spec.maj s[0]! s[1]! s[2]!
     [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]) = round s k w := by
  simp only [round, choose_eq, maj_eq, hashSigma0_eq, hashSigma1_eq, BitVec.add_assoc]

theorem rounds_eq (M H : List (BitVec 32)) (hM : M.length = 16) (n : Nat) (hn : n ≤ 64) :
    (List.range n).foldl (fun (s : List (BitVec 32)) t =>
      let T1 := s[7]! + sha256.bigSigma1 s[4]! + ch s[4]! s[5]! s[6]! + sha256.K[t]! +
        (sha256.schedule M)[t]!
      let T2 := sha256.bigSigma0 s[0]! + rind.spec.maj s[0]! s[1]! s[2]!
      [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]) H =
    compressRounds M H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      compressRounds, schedule_getElem M hM (by omega), ← constants_eq]
    exact round_eq _ _ _

theorem length_round (s : List (BitVec 32)) (k w : BitVec 32) : (round s k w).length = 8 := rfl

theorem length_compressRounds (M H : List (BitVec 32)) (hH : H.length = 8) (n : Nat) :
    (compressRounds M H n).length = 8 := by
  cases n with
  | zero => exact hH
  | succ n => exact length_round _ _ _

/-- s2n-bignum's block function agrees with Cryptol on every eight-word
chaining value and sixteen-word message block. -/
theorem block_eq (H M : List (BitVec 32)) (hH : H.length = 8) (hM : M.length = 16) :
    block M H = fips256.compressBlock H M := by
  have hR := length_compressRounds M H hH 64
  rw [fips256.compressBlock, ← sha256.schedule_eq_fips]
  simp only
  erw [rounds_eq M H hM 64 le_rfl, block]
  generalize compressRounds M H 64 = R at *
  match R, H, hR, hH with
  | [r0, r1, r2, r3, r4, r5, r6, r7], [h0, h1, h2, h3, h4, h5, h6, h7], _, _ => rfl

/-- Both block functions compute the same Cryptol compression. -/
theorem block_words (H : List (BitVec 32)) (b : List Byte) (hH : H.length = 8) (hb : b.length = 64) :
    block (words b) H = sha256.compress H b := by
  rw [sha256.compress_eq_fips, block_eq _ _ hH (by simp [words, hb])]

/-- `Rind.HashSpec`'s blocks of `bytes`, by index. -/
theorem blocks_eq (bytes : List Byte) :
    blocks 64 bytes = (List.range (bytes.length / 64)).map fun i => (bytes.drop (64 * i)).take 64 := by
  induction h : bytes.length using Nat.strong_induction_on generalizing bytes with
  | _ n ih =>
    subst h
    rw [blocks]
    by_cases hl : 64 ≤ bytes.length
    · rw [ite_eq_left ⟨by decide, hl⟩, show bytes.length / 64 = (bytes.length - 64) / 64 + 1 by omega,
        List.range_succ_eq_map, List.map_cons, List.map_map,
        ih (bytes.length - 64) (by omega) (bytes.drop 64) (by simp)]
      simp only [Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]
    · rw [ite_eq_right (fun h => hl h.2), show bytes.length / 64 = 0 by omega]
      rfl

theorem length_hashBlocks (m : Nat → List (BitVec 32)) (H : List (BitVec 32)) (hH : H.length = 8)
    (n : Nat) : (hashBlocks m H n).length = 8 := by
  cases n with
  | zero => exact hH
  | succ n => rfl

/-- s2n-bignum's hash of `n` blocks, the `i`th of which is the `i`th 64 bytes
of `bytes` as big-endian words, is `Rind.HashSpec`'s. -/
theorem hashBlocks_eq (H : List (BitVec 32)) (hH : H.length = 8) (bytes : List Byte) :
    hashBlocks (fun i => words ((bytes.drop (64 * i)).take 64)) H (bytes.length / 64) =
      (blocks 64 bytes).foldl sha256.compress H := by
  rw [blocks_eq]
  suffices ∀ n ≤ bytes.length / 64,
      hashBlocks (fun i => words ((bytes.drop (64 * i)).take 64)) H n =
        ((List.range n).map fun i => (bytes.drop (64 * i)).take 64).foldl sha256.compress H from
    this _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hashBlocks, ih (by omega), List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
    apply block_words _ _ (length_hashBlocks _ _ hH _)
    simp only [List.length_take, List.length_drop]
    omega

end rind.spec.s2n
