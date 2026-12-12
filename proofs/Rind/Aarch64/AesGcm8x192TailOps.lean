module
public import Rind.Aarch64.AesGcm8x192Loop
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# AES-192-GCM tail instructions

The tail backs the counter up once per missing block. Its last step
builds a mask from the low seven bits of the length in bits, all zero for
a whole block. Thus the entire ciphertext contributes to GHASH and the
store replaces the whole last block.
-/

theorem sub_ctr (nonce : BitVec 96) (c : Nat) :
    VArr.s4.map2 (fun _ x y => x - y) (VRevOp.rev32b.eval (ctrLane nonce (c + 1))) ctrInc =
      VRevOp.rev32b.eval (ctrLane nonce c) := by
  rw [← add_ctr]
  apply eq_of_vword_eq; intro i hi
  rw [vword_map2 _ _ _ hi, vword_map2 _ _ _ hi, BitVec.add_sub_cancel]

theorem whole_mask (n : Nat) : BitVec.ofNat 64 (128 * n) &&& bitMask 7 0 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [show bitMask 7 0 = BitVec.ofNat 64 (2 ^ 7 - 1) by decide, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num : 2 ^ 7 - 1 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_zero]
  omega

theorem final_mask (x : BitVec 128) :
    setLane (setLane x 64 1 (~~~0#64)) 64 0 (~~~0#64) = ~~~0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setLane, Nat.reduceMul, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, hi, show 64 ≤ i by omega, show i - 64 < 64 by omega, show i - 64 < 128 by omega]

theorem bif_full (x y : BitVec 128) : VSelOp.bif.eval x y (~~~0#128) = x := by
  simp [VSelOp.eval]

theorem low_lane (x : BitVec 128) (v : BitVec 64) : lo (setLane x 64 0 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo, setLane, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, show i < 128 by omega]

theorem high_lane (x : BitVec 128) (v : BitVec 64) : hi (setLane x 64 1 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, setLane, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi', show i < 128 by omega, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega]

theorem extract_lo (x : BitVec 128) : x.extractLsb' 0 64 = lo x := rfl
theorem extract_hi (x : BitVec 128) : x.extractLsb' 64 64 = hi x := rfl
theorem narrow_lo (x : BitVec 128) : x.setWidth 64 = lo x := by unfold lo; bv_decide

/-- Decrypt's final EOR3 instructions fold in the same terms as the two main loops. -/
theorem tail_reduce (h m l : BitVec 128) :
    l ^^^ swap (m ^^^ (h ^^^ l) ^^^ swap h ^^^ clmul (lo h) 0xc200000000000000#64) ^^^
        clmul (lo (m ^^^ (h ^^^ l) ^^^ swap h ^^^ clmul (lo h) 0xc200000000000000#64)) 0xc200000000000000#64 =
      reduceModel h m l := by
  simp only [reduceModel, c64, clmul_c]
  ac_rfl

/-- Straight-line pieces and their public length tests. Other forms, in
particular loops, are outside the tail. -/
def path : Prog I → S → Option (S × List Leak)
  | .block is, s => execBlock I is s
  | .seq a b, s => (path a s).bind fun p => (path b p.1).map fun q => (q.1, p.2 ++ q.2)
  | .ite c a b, s => (I.eval c s).bind fun v =>
    (if v then path a s else path b s).map fun p => (p.1, .branch v :: p.2)
  | _, _ => none

theorem path_sound {p : Prog I} {s s' : S} {t : List Leak} (h : path p s = some (s', t)) :
    Exec I p s t s' := by
  induction p generalizing s s' t with
  | block is => exact Exec.block h
  | seq a b ia ib =>
    simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, t₁⟩, ha, ⟨s₂, t₂⟩, hb, rfl, rfl⟩ := h
    exact Exec.seq (ia ha) (ib hb)
  | ite c a b ia ib =>
    simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v, hv, ⟨s₁, t₁⟩, he, rfl, rfl⟩ := h
    cases v
    · exact Exec.iteF hv (ib he)
    · exact Exec.iteT hv (ia he)
  | _ => simp [path] at h

end rind.aarch64.gcm8x192
