module
public import Rind.Exec.S2nSha512
public import Rind.Sha2Lemmas
@[expose] public section
open Aeneas Aeneas.Std

namespace rind.spec.s2n.sha512

theorem length_hashBlocks (m : Nat → List (BitVec 64)) (H : List (BitVec 64)) (hH : H.length = 8)
    (n : Nat) : (hashBlocks m H n).length = 8 := by
  cases n with
  | zero => exact hH
  | succ n => rfl

/-! The bridge to `Rind.Sha2`. -/

theorem constants_eq : constants = fips512.K := rfl

theorem choose_eq (x y z : BitVec 64) : choose x y z = fips512.ch x y z := by
  unfold choose fips512.ch; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem maj_eq (x y z : BitVec 64) : maj x y z = fips512.maj x y z := by
  unfold maj fips512.maj; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem msgSigma0_eq (x : BitVec 64) : msgSigma0 x = fips512.smallSigma0 x := by
  simp only [msgSigma0, fips512.smallSigma0, BitVec.xor_assoc]

theorem msgSigma1_eq (x : BitVec 64) : msgSigma1 x = fips512.smallSigma1 x := by
  simp only [msgSigma1, fips512.smallSigma1, BitVec.xor_assoc]

theorem hashSigma0_eq (x : BitVec 64) : hashSigma0 x = fips512.bigSigma0 x := by
  simp only [hashSigma0, fips512.bigSigma0, BitVec.xor_assoc]

theorem hashSigma1_eq (x : BitVec 64) : hashSigma1 x = fips512.bigSigma1 x := by
  simp only [hashSigma1, fips512.bigSigma1, BitVec.xor_assoc]

theorem msgSchedule_lt (m : List (BitVec 64)) {t : Nat} (ht : t < 16) : msgSchedule m t = m[t]! := by
  rw [msgSchedule]; simp [ht]

theorem msgSchedule_add16 (m : List (BitVec 64)) (t : Nat) :
    msgSchedule m (t + 16) = fips512.smallSigma1 (msgSchedule m (t + 14)) + msgSchedule m (t + 9) +
      fips512.smallSigma0 (msgSchedule m (t + 1)) + msgSchedule m t := by
  rw [msgSchedule]
  simp only [show ¬ t + 16 < 16 by omega, ite_false, show t + 16 - 2 = t + 14 by omega,
    show t + 16 - 7 = t + 9 by omega, show t + 16 - 15 = t + 1 by omega,
    show t + 16 - 16 = t by omega, msgSigma0_eq, msgSigma1_eq, BitVec.add_assoc]

/-- The first `16 + k` words of `Rind.Sha2`'s schedule, after `k` of its
steps, are `msgSchedule`'s. -/
theorem schedule_prefix (M : List (BitVec 64)) (hM : M.length = 16) (k : Nat) (hk : k ≤ 64) :
    let W := (List.range k).foldl
      (fun W t => W ++ [fips512.smallSigma1 W[t + 14]! + W[t + 9]! + fips512.smallSigma0 W[t + 1]! + W[t]!]) M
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
      have last : ∀ v : BitVec 64, (X ++ [v])[k + 16]! = v := fun v => by
        simp [show k + 16 = X.length by omega]
      rw [last, msgSchedule_add16, hW _ (by omega), hW _ (by omega), hW _ (by omega), hW _ (by omega)]

theorem schedule_getElem (M : List (BitVec 64)) (hM : M.length = 16) {t : Nat} (ht : t < 80) :
    (fips512.schedule M)[t]! = msgSchedule M t :=
  (schedule_prefix M hM 64 le_rfl).2 t ht

/-- `Rind.Sha2`'s round is `round`. -/
theorem round_eq (s : List (BitVec 64)) (k w : BitVec 64) :
    (let T1 := s[7]! + fips512.bigSigma1 s[4]! + fips512.ch s[4]! s[5]! s[6]! + k + w
     let T2 := fips512.bigSigma0 s[0]! + fips512.maj s[0]! s[1]! s[2]!
     [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]) = round s k w := by
  simp only [round, choose_eq, maj_eq, hashSigma0_eq, hashSigma1_eq, BitVec.add_assoc]

theorem rounds_eq (M H : List (BitVec 64)) (hM : M.length = 16) (n : Nat) (hn : n ≤ 80) :
    (List.range n).foldl (fun (s : List (BitVec 64)) t =>
      let T1 := s[7]! + fips512.bigSigma1 s[4]! + fips512.ch s[4]! s[5]! s[6]! + fips512.K[t]! +
        (fips512.schedule M)[t]!
      let T2 := fips512.bigSigma0 s[0]! + fips512.maj s[0]! s[1]! s[2]!
      [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]) H =
    compressRounds M H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      compressRounds, schedule_getElem M hM (by omega), ← constants_eq]
    exact round_eq _ _ _

theorem length_round (s : List (BitVec 64)) (k w : BitVec 64) : (round s k w).length = 8 := rfl

theorem length_compressRounds (M H : List (BitVec 64)) (hH : H.length = 8) (n : Nat) :
    (compressRounds M H n).length = 8 := by
  cases n with
  | zero => exact hH
  | succ n => exact length_round _ _ _

/-- s2n-bignum's block function is `Rind.Sha2`'s, on a block's 16 words and
an 8-word hash value. -/
theorem block_eq (H M : List (BitVec 64)) (hH : H.length = 8) (hM : M.length = 16) :
    block M H = fips512.compressBlock H M := by
  have hR := length_compressRounds M H hH 80
  rw [fips512.compressBlock]
  simp only
  rw [rounds_eq M H hM 80 le_rfl, block]
  generalize compressRounds M H 80 = R at *
  match R, H, hR, hH with
  | [r0, r1, r2, r3, r4, r5, r6, r7], [h0, h1, h2, h3, h4, h5, h6, h7], _, _ => rfl

theorem map_bv_injective : Function.Injective (List.map (fun x : U64 => x.bv)) :=
  List.map_injective_iff.2 fun x y h => by cases x; cases y; simp_all

theorem processBlock_eq (h w : List U64) (hh : h.length = 8) (hw : w.length = 16) :
    (processBlock h w).map (·.bv) = block (w.map (·.bv)) (h.map (·.bv)) := by
  rw [block_eq _ _ (by simp [hh]) (by simp [hw]), processBlock, List.map_map]
  exact List.map_id _

theorem length_processBlock (h w : List U64) (hh : h.length = 8) (hw : w.length = 16) :
    (processBlock h w).length = 8 := by
  rw [← List.length_map (f := fun x : U64 => x.bv), processBlock_eq h w hh hw]
  rfl

theorem length_blockWords (b : List U8) : (blockWords b).length = 16 := by
  simp [blockWords]

/-- On whole 128-byte blocks, s2n-bignum's `hashBlocks` equals `Rind.Sha2`'s
`compress`. Each induction step uses `processBlock_eq` to carry `block_eq`
through the conversion between 64-bit words and bit vectors. The shared
block function is Cryptol's `processBlock_Common` in `Rind.Exec.Fips512`. -/
theorem hashBlocks_eq (H : List U64) (hH : H.length = 8) (bytes : List U8)
    (hb : bytes.length % 128 = 0) :
    hashBlocks (fun i => (blockWords ((bytes.drop (128 * i)).take 128)).map (·.bv))
        (H.map (·.bv)) (bytes.length / 128) =
      (compress H bytes).map (·.bv) := by
  suffices ∀ n ≤ bytes.length / 128,
      hashBlocks (fun i => (blockWords ((bytes.drop (128 * i)).take 128)).map (·.bv))
          (H.map (·.bv)) n = (compress H (bytes.take (128 * n))).map (·.bv) ∧
        (compress H (bytes.take (128 * n))).length = 8 by
    rw [(this _ le_rfl).1, List.take_of_length_le (by omega)]
  intro n hn
  induction n with
  | zero => simp [hashBlocks, hH]
  | succ n ih =>
    obtain ⟨ih, hl⟩ := ih (by omega)
    have hA : (bytes.take (128 * n)).length = 128 * n := by simp; omega
    have hB : ((bytes.drop (128 * n)).take 128).length = 128 := by simp; omega
    have hc : ∀ X (B : List U8), B.length = 128 → compress X B = processBlock X (blockWords B) := by
      intro X B hB
      rw [compress_block _ _ (by omega), List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega), compress_nil]
    rw [show 128 * (n + 1) = 128 * n + 128 by omega, List.take_add, compress_append _ _ _ (by omega), hc _ _ hB]
    refine ⟨?_, length_processBlock _ _ hl (length_blockWords _)⟩
    rw [hashBlocks, ih, processBlock_eq _ _ hl (length_blockWords _)]

end rind.spec.s2n.sha512
