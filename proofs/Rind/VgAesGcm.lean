module
public import Rind.GcmSpec
public import Rind.AesKw
public import Rind.AesModesBytes
public import Rind.AesSbox
public import Rind.S2nGcmAe
public import VerifiedGarbage.Proof.Gcm.Poly
public import VerifiedGarbage.Spec.Gcm.Contract
@[expose] public section

/-!
# verified-garbage and Vale AES-GCM

VG counts GHASH coefficients from the most significant bit. The s2n-bignum
spec uses reflected blocks to perform the same multiplication, and its
GHASH has already been related to Vale's.
-/

namespace rind.vale.vg

open Polynomial
open VG.Proof.Gcm.Poly (g gp φ)

private theorem gp_eq (v : BitVec 128) : gp v = toPoly (s2n.bitReflect128 v) := by
  ext i
  rw [VG.Proof.Gcm.Poly.coeff_gp, coeff_toPoly]
  by_cases hi : i < 128
  · rw [s2n.getLsbD_bitReflect128 _ hi]
    simp [VG.Proof.Gcm.Poly.bit, BitVec.getMsbD, hi]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [VG.Proof.Gcm.Poly.bit, BitVec.getMsbD, hi]

private theorem reflect_reflect (v : BitVec 128) :
    s2n.bitReflect128 (s2n.bitReflect128 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [s2n.getLsbD_bitReflect128 _ hi, s2n.getLsbD_bitReflect128 _ (by omega)]
  congr 1
  omega

private theorem modulus_eq : g = gf128Modulus := by
  have reorder (a b c d e : Poly) : a + b + c + d + e = a + (e + d + c + b) := by
    ac_rfl
  calc
    g = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := VG.Proof.Gcm.Poly.g_eq
    _ = X ^ 128 + (1 + X + X ^ 2 + X ^ 7) := reorder _ _ _ _ _
    _ = gf128Modulus := by unfold gf128Modulus gf128ModulusLowTerms; rfl

/-- VG's bitwise multiplication is s2n-bignum's reflected polynomial product. -/
theorem mul_eq (a b : BitVec 128) : VG.Spec.Gcm.mul a b = s2n.nistDot a b := by
  apply VG.Proof.Gcm.Poly.φ_inj
  rw [VG.Proof.Gcm.Poly.φ_mul]
  simp only [φ, gp_eq, s2n.nistDot, reflect_reflect, s2n.toPoly_ghashReduce,
    s2n.toPoly_wordPmul_of 256 _ _ (by decide : 128 + 128 ≤ 256 + 1), ← modulus_eq, ← map_mul]
  exact (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)).symm

private theorem ghashFrom_nist (h acc : BitVec 128) (xs : List (BitVec 128)) :
    VG.Spec.Gcm.ghashFrom h acc xs = s2n.nistGhash h acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [VG.Spec.Gcm.ghashFrom, List.foldl_cons, mul_eq, ← VG.Spec.Gcm.ghashFrom, ih, s2n.nistGhash]

/-- VG's continuation from an existing accumulator is Vale's GHASH. -/
theorem ghashFrom_eq (h acc : BitVec 128) (xs : List (BitVec 128)) :
    toPoly (VG.Spec.Gcm.ghashFrom h acc xs) = ghashPoly (toPoly h) (toPoly acc) (xs.map toPoly) := by
  rw [ghashFrom_nist, s2n.toPoly_nistGhash]

private theorem toBytes_eq (q : Quad32) :
    VG.Spec.Gcm.toBytes q = leQuad32ToBytes (reverseBytesQuad32 q) := by
  unfold VG.Spec.Gcm.toBytes leQuad32ToBytes
  apply List.map_congr_left
  intro i hi
  exact (byte_reverseBytes q (List.mem_range.mp hi)).symm

/-- VG's big-endian block and Vale's little-endian block are byte reversals. -/
theorem ofBytes_eq (bs : List (BitVec 8)) (hb : bs.length = 16) :
    VG.Spec.Gcm.ofBytes bs = reverseBytesQuad32 (leBytesToQuad32 bs) := by
  have hr : (leQuad32ToBytes (leBytesToQuad32 bs)).reverse = bs.reverse := by
    apply congrArg List.reverse
    apply List.ext_getElem (by simp [leQuad32ToBytes, hb])
    intro i hi hj
    have h : i < 16 := by omega
    rw [← getElem!_pos (leQuad32ToBytes (leBytesToQuad32 bs)) i hi, ← getElem!_pos bs i hj,
      leQuad32ToBytes_getElem! _ h,
      byte_leBytesToQuad32 _ h]
  apply BitVec.eq_of_toNat_eq
  rw [VG.Spec.Gcm.ofBytes, BitVec.toNat_ofNat, ofBe_foldl, zero_mul, zero_add, reverseBytesQuad32, hr]
  rw [leBytesToQuad32, BitVec.toNat_setWidth, rind.spec.toNat_fromLEBytes]

private theorem blocks_eq (bs : List (BitVec 8)) :
    (VG.Spec.Gcm.blocks bs).map reverseBytesQuad32 = leBytesToSeqQuad32 bs := by
  have hg : VG.Spec.Gcm.blocks bs = (chunksOf 16 bs).map VG.Spec.Gcm.ofBytes := by
    simp only [VG.Spec.Gcm.blocks, chunksOf, List.map_map, Function.comp_def]
  rw [leBytesToSeqQuad32_eq, hg]
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  simp [ofBytes_eq b (chunksOf_length_mem hb), reverseBytesQuad32_involutive]

private theorem j0_eq (h : Quad32) (iv : List (BitVec 8)) (hiv : iv.length = 12) :
    VG.Spec.Gcm.j0 h iv = computeIvBE (reverseBytesQuad32 h) iv := by
  rw [VG.Spec.Gcm.j0, ite_eq_left hiv, computeIvBE_96 _ _ hiv, ← ofBytes_eq _ (by simp [hiv])]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 128 (ofBe (iv ++ [0, 0, 0, 1]))).toNat =
    (((BitVec.ofNat 128 (ofBe (iv ++ List.replicate 4 0))).extractLsb' 32 96) ++ 1#32).toNat
  rw [rind.modes.ofBe_append, rind.modes.ofBe_append, VG.Proof.Gcm.toNat_append,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hi := rind.modes.ofBe_lt iv
  rw [hiv] at hi
  change ofBe iv < 2 ^ 96 at hi
  change (ofBe iv * 2 ^ 32 + 1) % 2 ^ 128 =
    ((ofBe iv * 2 ^ 32 + 0) % 2 ^ 128 / 2 ^ 32 % 2 ^ 96) * 2 ^ 32 + 1
  omega

private theorem be64_pair (a c : Nat) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    VG.Spec.Gcm.be64 a ++ VG.Spec.Gcm.be64 c = VG.Spec.Gcm.toBytes (BitVec.ofNat 64 a ++ BitVec.ofNat 64 c) := by
  have at64 (n j : Nat) (hn : n < 2 ^ 64) :
      (BitVec.ofNat 64 n).extractLsb' (8 * j) 8 = BitVec.ofNat 8 (n / 256 ^ j) := by
    have hp : 256 ^ j = 2 ^ (8 * j) := by rw [pow_mul]; rfl
    rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, hp]
  apply List.ext_getElem (by simp [VG.Spec.Gcm.be64, VG.Spec.Gcm.toBytes])
  intro i hi hj
  have h : i < 16 := by simpa [VG.Spec.Gcm.toBytes] using hj
  by_cases h₈ : i < 8
  · rw [List.getElem_append_left (by simpa [VG.Spec.Gcm.be64] using h₈)]
    simp only [VG.Spec.Gcm.be64, VG.Spec.Gcm.toBytes, List.getElem_map, List.getElem_range]
    rw [s2n.gcm.extractLsb'_append_hi _ _ (by omega), show 8 * (15 - i) - 64 = 8 * (7 - i) by omega,
      at64 a _ ha]
  · rw [List.getElem_append_right (by simpa [VG.Spec.Gcm.be64] using Nat.le_of_not_gt h₈)]
    simp only [VG.Spec.Gcm.be64, VG.Spec.Gcm.toBytes, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [s2n.gcm.extractLsb'_append_lo _ _ (by omega), at64 c _ hc, show 7 - (i - 8) = 15 - i by omega]

private theorem padding (b : List (BitVec 8)) :
    b ++ VG.Spec.Gcm.zeros (VG.Spec.Gcm.padLen b.length) = padTo128Bits b := by
  have h := Nat.mod_lt b.length (by decide : 0 < 16)
  by_cases hz : b.length % 16 = 0
  · simp [VG.Spec.Gcm.padLen, VG.Spec.Gcm.zeros, padTo128Bits, hz]
  · rw [padTo128Bits, ite_eq_right hz, VG.Spec.Gcm.padLen, Nat.mod_eq_of_lt (by omega)]
    rfl

private theorem padded_length (b : List (BitVec 8)) : (padTo128Bits b).length % 16 = 0 := by
  rw [← padding]
  simp only [List.length_append, VG.Spec.Gcm.zeros, List.length_replicate, VG.Spec.Gcm.padLen]
  omega

private theorem authBlocks_eq (a c : List (BitVec 8))
    (ha : 8 * a.length < 2 ^ 64) (hc : 8 * c.length < 2 ^ 64) :
    (VG.Spec.Gcm.authBlocks a c).map reverseBytesQuad32 =
      leBytesToSeqQuad32 (padTo128Bits a) ++ leBytesToSeqQuad32 (padTo128Bits c) ++
        [reverseBytesQuad32 (BitVec.ofNat 64 (8 * a.length) ++ BitVec.ofNat 64 (8 * c.length))] := by
  have hparts : a ++ VG.Spec.Gcm.zeros (VG.Spec.Gcm.padLen a.length) ++ c ++ VG.Spec.Gcm.zeros (VG.Spec.Gcm.padLen c.length) ++
      VG.Spec.Gcm.be64 (8 * a.length) ++ VG.Spec.Gcm.be64 (8 * c.length) =
        padTo128Bits a ++ (padTo128Bits c ++ (VG.Spec.Gcm.be64 (8 * a.length) ++ VG.Spec.Gcm.be64 (8 * c.length))) := by
    rw [← padding a, ← padding c]
    simp only [List.append_assoc]
  rw [VG.Spec.Gcm.authBlocks, hparts, blocks_eq, leBytesToSeqQuad32_eq,
    chunksOf_append (by decide) ((padTo128Bits a).length / 16) _ _ (by have := padded_length a; omega),
    chunksOf_append (by decide) ((padTo128Bits c).length / 16) _ _ (by have := padded_length c; omega),
    List.map_append, List.map_append, ← leBytesToSeqQuad32_eq, ← leBytesToSeqQuad32_eq,
    chunksOf_16 _ (by simp [VG.Spec.Gcm.be64]), be64_pair _ _ ha hc, toBytes_eq,
    List.map_singleton, leBytesToQuad32_leQuad32ToBytes, List.append_assoc]

private theorem repeat_inc32 (q : Quad32) (i : Nat) :
    Nat.repeat VG.Spec.Gcm.inc32 i q = inc32 q i := by
  induction i with
  | zero => exact (inc32_zero q).symm
  | succ i ih =>
    change inc32 (Nat.repeat VG.Spec.Gcm.inc32 i q) 1 = inc32 q (i + 1)
    rw [ih, inc32_inc32]

/-- VG's counter mode gives Vale's bytewise keystream, including a partial block. -/
theorem gctr_eq (alg : Algorithm) (kw : List (BitVec 32))
    (ciph : Quad32 → Quad32)
    (hc : ∀ q, reverseBytesQuad32 (ciph q) = aesEncrypt alg kw (reverseBytesQuad32 q))
    (icb : Quad32) (input : List (BitVec 8)) :
    VG.Spec.Gcm.gctr ciph icb input = gctrEncrypt icb input alg kw := by
  let n := (input.length + 15) / 16
  let keys := (List.range n).map fun i => aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb i))
  have hkeys : (VG.Spec.Gcm.keystream ciph icb n).flatMap VG.Spec.Gcm.toBytes =
      leSeqQuad32ToBytes keys := by
    simp only [VG.Spec.Gcm.keystream, toBytes_eq, repeat_inc32, leSeqQuad32ToBytes, keys,
      List.flatMap_map, hc]
  have hn : input.length ≤ 16 * n := by dsimp [n]; omega
  have hl : keys.length = n := by simp [keys]
  have hlen : (leSeqQuad32ToBytes keys).length = 16 * n := by rw [length_leSeqQuad32ToBytes, hl]
  unfold VG.Spec.Gcm.gctr
  change List.zipWith (· ^^^ ·) input ((VG.Spec.Gcm.keystream ciph icb n).flatMap
    VG.Spec.Gcm.toBytes) = _
  rw [hkeys]
  apply eq_gctr _ _ _ _
  · rw [List.length_zipWith, hlen, min_eq_left hn]
  · intro j hj
    have hk : j < (leSeqQuad32ToBytes keys).length := by rw [hlen]; omega
    rw [getElem!_pos _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
      ← getElem!_pos input j hj, ← getElem!_pos _ j hk, getElem!_leSeq _ (by rw [hl]; omega)]
    rw [show keys[j / 16]! = aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j / 16))) from
      getElem!_range_map _ (by omega)]
    rfl

private theorem hashKey_eq (alg : Algorithm) (kw : List (BitVec 32)) (ciph : Quad32 → Quad32)
    (hciph : ∀ q, reverseBytesQuad32 (ciph q) = aesEncrypt alg kw (reverseBytesQuad32 q)) :
    reverseBytesQuad32 (ciph 0) = aesEncrypt alg kw (mkfour 0 0 0 0) := by
  rw [hciph, s2n.rev_zero, s2n.gcm.mkfour_zero]

private theorem fullTag_eq (alg : Algorithm) (kw : List (BitVec 32))
    (ciph : Quad32 → Quad32)
    (hciph : ∀ q, reverseBytesQuad32 (ciph q) = aesEncrypt alg kw (reverseBytesQuad32 q))
    (iv a c : List (BitVec 8)) (hiv : iv.length = 12)
    (ha : 8 * a.length < 2 ^ 64) (hc : 8 * c.length < 2 ^ 64) :
    VG.Spec.Gcm.fullTag ciph (ciph 0) iv a c =
      let h := aesEncrypt alg kw (mkfour 0 0 0 0)
      gctrEncrypt (computeIvBE h iv) (leQuad32ToBytes (gcmHash h a c)) alg kw := by
  dsimp only
  rw [VG.Spec.Gcm.fullTag, gctr_eq _ _ _ hciph, j0_eq _ _ hiv, toBytes_eq, VG.Spec.Gcm.ghash,
    ghashFrom_nist, s2n.gcm.nistGhash_zero, reverseBytesQuad32_involutive, hashKey_eq _ _ _ hciph,
    gcmHash, s2n.gcm.lengths_block, authBlocks_eq a c ha hc, List.append_assoc]

/-- With the same cipher, VG and Vale seal the same ciphertext and tag for a 96-bit IV. -/
theorem encrypt_eq (alg : Algorithm) (key : List (BitVec 8)) (ciph : Quad32 → Quad32)
    (hciph : ∀ q, reverseBytesQuad32 (ciph q) =
      aesEncrypt alg (seqNat8ToSeqNat32LE key) (reverseBytesQuad32 q))
    (iv p a : List (BitVec 8)) (hiv : iv.length = 12)
    (ha : 8 * a.length < 2 ^ 64) (hp : 8 * p.length < 2 ^ 64) :
    VG.Spec.Gcm.encrypt ciph 16 iv p a = gcmEncrypt alg key iv p a := by
  rw [VG.Spec.Gcm.encrypt_eq, VG.Spec.Gcm.encryptWith, gcmEncrypt]
  rw [gctr_eq _ _ _ hciph, j0_eq _ _ hiv, hashKey_eq _ _ _ hciph]
  rw [fullTag_eq _ _ _ hciph _ _ _ hiv ha (by rwa [length_gctrEncrypt])]
  rw [List.take_of_length_le (by rw [length_gctrEncrypt]; simp [leQuad32ToBytes])]
  rfl

/-- With the same cipher, both specs authenticate a full tag before releasing plaintext. -/
theorem openResult_eq (alg : Algorithm) (key : List (BitVec 8)) (ciph : Quad32 → Quad32)
    (hciph : ∀ q, reverseBytesQuad32 (ciph q) =
      aesEncrypt alg (seqNat8ToSeqNat32LE key) (reverseBytesQuad32 q))
    (iv c a tag : List (BitVec 8)) (hiv : iv.length = 12)
    (ha : 8 * a.length < 2 ^ 64) (hc : 8 * c.length < 2 ^ 64) :
    VG.Spec.Gcm.openResult ciph (ciph 0) 16 iv c a tag =
      let o := gcmDecrypt alg key iv c a tag
      if o.2 then some o.1 else none := by
  rw [VG.Spec.Gcm.openResult, ite_eq_left (by decide), VG.Spec.Gcm.decryptWith, gcmDecrypt]
  dsimp only
  rw [fullTag_eq _ _ _ hciph _ _ _ hiv ha hc, gctr_eq _ _ _ hciph, j0_eq _ _ hiv, hashKey_eq _ _ _ hciph]
  rw [List.take_of_length_le (by rw [length_gctrEncrypt]; simp [leQuad32ToBytes])]
  simp only [beq_iff_eq]
  rfl

/-! ## The AES cipher with a given schedule -/

set_option maxRecDepth 10000 in
private theorem sboxes_agree :
    (List.range 256).all (fun n => VG.Spec.Aes.sbox (BitVec.ofNat 8 n) == sboxTree (BitVec.ofNat 8 n)) = true := by
  decide +kernel

private theorem sbox_eq (b : BitVec 8) : VG.Spec.Aes.sbox b = sbox b := by
  have he := List.all_eq_true.mp sboxes_agree b.toNat (List.mem_range.mpr b.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq, sbox_eq_tree] using he

def state (x : Quad32) : VG.Spec.Aes.State := Vector.ofFn fun i => byte x i

private theorem state_get (x : Quad32) {i : Nat} (hi : i < 16) : (state x).getD i 0 = byte x i := by
  simp [state, Vector.getD, hi]

private theorem state_at (x : Quad32) {i : Nat} (hi : i < 16) : (state x)[i] = byte x i := by
  simp [state]

private theorem state_addRoundKey (x k : Quad32) :
    VG.Spec.Aes.addRoundKey (state x) (leQuad32ToBytes k) = state (x ^^^ k) := by
  apply Vector.ext
  intro i hi
  simp only [VG.Spec.Aes.addRoundKey, Vector.getElem_ofFn, state_at, state_get _ hi, byte_xor,
    ← leQuad32ToBytes_getElem! k hi]
  have hk : i < (leQuad32ToBytes k).length := by simpa [leQuad32ToBytes] using hi
  simp [List.getD, hk]

private theorem state_subBytes (x : Quad32) : VG.Spec.Aes.subBytes (state x) = state (subBytes x) := by
  apply Vector.ext
  intro i hi
  simp only [VG.Spec.Aes.subBytes, Vector.getElem_map, state, Vector.getElem_ofFn, sbox_eq,
    byte_subBytes _ hi]

private theorem state_shiftRows (x : Quad32) : VG.Spec.Aes.shiftRows (state x) = state (shiftRows x) := by
  apply Vector.ext
  intro i hi
  simp (disch := omega) only [VG.Spec.Aes.shiftRows, Vector.getElem_ofFn, state_get, state_at, byte_shiftRows]

private theorem state_mixColumns (x : Quad32) : VG.Spec.Aes.mixColumns (state x) = state (mixColumns x) := by
  have two (b : BitVec 8) : VG.Spec.Aes.mul 2 b = xtime b := by
    change 0#8 ^^^ xtime b = xtime b
    exact BitVec.zero_xor
  have three (b : BitVec 8) : VG.Spec.Aes.mul 3 b = xtime b ^^^ b := by
    change (0#8 ^^^ b) ^^^ xtime b = _
    rw [BitVec.zero_xor, BitVec.xor_comm]
  apply Vector.ext
  intro i hi
  simp (disch := omega) only [VG.Spec.Aes.mixColumns, Vector.getElem_ofFn, state_at, mixColumns_eq,
    state_get, fips197MixColumns, byte_ofBytes _ hi, two, three, Nat.mul_comm 4 (i / 4),
    Nat.add_comm (i / 4 * 4), Nat.add_zero, BitVec.xor_assoc]

private theorem roundKey_eq (ks : List Quad32) (j : Nat) (hj : j < ks.length) :
    VG.Spec.Aes.roundKey (leSeqQuad32ToBytes ks) j = leQuad32ToBytes ks[j]! := by
  have hlen := length_leSeqQuad32ToBytes ks
  apply List.ext_getElem
  · simp [VG.Spec.Aes.roundKey, hlen, leQuad32ToBytes]
    omega
  · intro i hi hi'
    have hn : i < 16 := by simpa [leQuad32ToBytes] using hi'
    have hij : 16 * j + i < (leSeqQuad32ToBytes ks).length := by rw [hlen]; omega
    simp only [VG.Spec.Aes.roundKey, List.getElem_take, List.getElem_drop]
    rw [← getElem!_pos (leSeqQuad32ToBytes ks) _ hij, getElem!_leSeq _ (by omega),
      ← getElem!_pos (leQuad32ToBytes ks[j]!) i hi', leQuad32ToBytes_getElem! _ hn,
      show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega]

/-- VG's AES cipher with an expanded key is Vale's cipher on the same round keys. -/
theorem aesWith_eq (alg : Algorithm) (ks : List Quad32) (x : Quad32) (hk : ks.length = nr alg + 1) :
    reverseBytesQuad32 (VG.Spec.Gcm.aesWith (nr alg) (leSeqQuad32ToBytes ks) x) =
      evalCipher alg (reverseBytesQuad32 x) ks := by
  let init := reverseBytesQuad32 x ^^^ ks[0]!
  have rounds (n : Nat) (hn : n ≤ nr alg - 1) :
      (List.range n).foldl (fun s j => VG.Spec.Aes.addRoundKey
        (VG.Spec.Aes.mixColumns (VG.Spec.Aes.shiftRows (VG.Spec.Aes.subBytes s)))
        (VG.Spec.Aes.roundKey (leSeqQuad32ToBytes ks) (j + 1))) (state init) =
        state (evalRounds init ks n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        state_subBytes, state_shiftRows, state_mixColumns, roundKey_eq _ _ (by omega), state_addRoundKey]
      rfl
  have hin : (Vector.ofFn fun i : Fin 16 => (VG.Spec.Gcm.toBytes x).getD i 0) = state (reverseBytesQuad32 x) := by
    apply Vector.ext
    intro i hi
    have hl : i < (leQuad32ToBytes (reverseBytesQuad32 x)).length := by simpa [leQuad32ToBytes] using hi
    simp only [toBytes_eq, Vector.getElem_ofFn, state]
    rw [← leQuad32ToBytes_getElem! _ hi]
    simp [List.getD, hl]
  rw [VG.Spec.Gcm.aesWith, ofBytes_eq _ (by simp), reverseBytesQuad32_involutive, hin,
    VG.Spec.Aes.cipher, roundKey_eq _ _ (by omega), state_addRoundKey]
  change leBytesToQuad32 ((VG.Spec.Aes.addRoundKey (VG.Spec.Aes.shiftRows (VG.Spec.Aes.subBytes _)) _).toList) = _
  rw [rounds (nr alg - 1) (by omega), state_subBytes, state_shiftRows, roundKey_eq _ _ (by omega), state_addRoundKey]
  let q := evalCipher alg (reverseBytesQuad32 x) ks
  change leBytesToQuad32 (state q).toList = q
  apply eq_of_byte_eq
  intro i hi
  rw [byte_leBytesToQuad32 _ hi, getElem!_pos (state q).toList i (by simp [hi])]
  simp [state]

/-! ## FIPS 197 key expansion -/

def wordBytes (w : BitVec 32) : List (BitVec 8) :=
  [wbyte w 0, wbyte w 1, wbyte w 2, wbyte w 3]

private theorem wordBytes_xor (a b : BitVec 32) :
    wordBytes (a ^^^ b) = VG.Spec.Aes.xorWord (wordBytes a) (wordBytes b) := by
  simp only [wordBytes, VG.Spec.Aes.xorWord, List.zipWith_cons_cons, List.zipWith_nil_left, wbyte_xor]

private theorem wordBytes_sub (w : BitVec 32) : wordBytes (subWord w) = VG.Spec.Aes.subWord (wordBytes w) := by
  simp (disch := decide) only [wordBytes, VG.Spec.Aes.subWord, List.map_cons, List.map_nil, sbox_eq, wbyte_subWord]

private theorem wordBytes_rot (w : BitVec 32) : wordBytes (rotWord w) = VG.Spec.Aes.rotWord (wordBytes w) := by
  simp (disch := decide) only [wordBytes, VG.Spec.Aes.rotWord, wbyte_rotWord]
  rfl

private theorem wordBytes_rcon (j : Nat) (hj : 0 < j) (hmax : j ≤ 10) :
    wordBytes (aesRcon (j - 1)) = VG.Spec.Aes.rcon j := by
  interval_cases j <;> decide +kernel

private theorem wordBytes_initial (raw : List (BitVec 8)) {j : Nat} (hj : j < raw.length / 4) :
    wordBytes (seqNat8ToSeqNat32LE raw)[j]! = (raw.drop (4 * j)).take 4 := by
  rw [seqNat8ToSeqNat32LE, getElem!_range_map _ hj]
  apply List.ext_getElem
  · simp [wordBytes]; omega
  · intro i hi hi'
    have h : i < 4 := by simpa [wordBytes] using hi
    rw [← getElem!_pos ((raw.drop (4 * j)).take 4) i hi']
    interval_cases i <;> exact byte_word _ (by decide)

private theorem expandWords_eq (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg) (n : Nat) (hn : n ≤ 4 * (nr alg + 1)) :
    VG.Spec.Aes.expandWords raw (nk alg) n = (expandKey alg (seqNat8ToSeqNat32LE raw) n).map wordBytes := by
  have hnz : 0 < nk alg := by cases alg <;> decide
  have hnk : raw.length / 4 = nk alg := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    let words := expandKey alg (seqNat8ToSeqNat32LE raw) n
    have hw : words.length = n := expandKey_length _ _ _
    have elem (j : Nat) (hj : j < n) : (words.map wordBytes).getD j [] = wordBytes words[j]! := by
      have hj' : j < words.length := by omega
      simp [List.getD, hj']
    rw [VG.Spec.Aes.expandWords, ih (by omega), expandKey]
    by_cases h : n < nk alg
    · rw [ite_eq_left h, ite_eq_left h, List.map_append, List.map_singleton,
        wordBytes_initial raw (j := n) (by omega)]
    · have hprev : n - 1 < n := by omega
      have hback : n - nk alg < n := by omega
      simp only [h, ite_false, List.map_append, List.map_singleton]
      dsimp only [words] at elem
      rw [elem _ hprev, elem _ hback]
      congr 2
      by_cases hm : n % nk alg = 0
      · have hr0 : 0 < n / nk alg := Nat.div_pos (by omega) hnz
        have hrmax : n / nk alg ≤ 10 := by cases alg <;> simp [nr, nk] at * <;> omega
        simp only [hm, ite_true, wordBytes_xor, wordBytes_sub, wordBytes_rot, wordBytes_rcon _ hr0 hrmax]
      · simp only [ite_eq_right hm, wordBytes_xor]
        by_cases hs : nk alg > 6 ∧ n % nk alg = 4
        · simp only [ite_eq_left hs, wordBytes_sub]
        · simp only [ite_eq_right hs]

private theorem mkfour_bytes (a b c d : BitVec 32) :
    leQuad32ToBytes (mkfour a b c d) = wordBytes a ++ wordBytes b ++ wordBytes c ++ wordBytes d := by
  apply List.ext_getElem (by simp [leQuad32ToBytes, wordBytes])
  intro i hi _
  have h : i < 16 := by simpa [leQuad32ToBytes] using hi
  rw [← getElem!_pos (leQuad32ToBytes (mkfour a b c d)) i hi, leQuad32ToBytes_getElem! _ h, byte_mkfour _ _ _ _ h]
  interval_cases i <;> rfl

private theorem schedule_bytes (words : List (BitVec 32)) (n : Nat) (h : 4 * n ≤ words.length) :
    leSeqQuad32ToBytes (keyScheduleToRoundKeys n words) = ((words.take (4 * n)).map wordBytes).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htake : words.take (4 * (n + 1)) = words.take (4 * n) ++
        [words[4 * n]!, words[4 * n + 1]!, words[4 * n + 2]!, words[4 * n + 3]!] := by
      simp only [getElem!_pos words (4 * n) (by omega), getElem!_pos words (4 * n + 1) (by omega),
        getElem!_pos words (4 * n + 2) (by omega), getElem!_pos words (4 * n + 3) (by omega)]
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
      rw [← List.take_append_getElem (l := words) (i := 4 * n + 1 + 1 + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n + 1 + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n + 1) (by omega),
        ← List.take_append_getElem (l := words) (i := 4 * n) (by omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [keyScheduleToRoundKeys, leSeqQuad32ToBytes, List.flatMap_append, ← leSeqQuad32ToBytes,
      ih (by omega), htake, List.map_append, List.flatten_append]
    simp [mkfour_bytes, List.append_assoc]

/-- VG and Vale expand each supported AES key to the same schedule bytes. -/
theorem expandKey_eq (alg : Algorithm) (raw : List (BitVec 8)) (hlen : raw.length = 4 * nk alg) :
    VG.Spec.Aes.expandKey raw = leSeqQuad32ToBytes (keyToRoundKeys alg (seqNat8ToSeqNat32LE raw)) := by
  have hnk : raw.length / 4 = nk alg := by omega
  have hr : VG.Spec.Aes.rounds (nk alg) = nr alg := by cases alg <;> rfl
  rw [VG.Spec.Aes.expandKey, hnk, hr, expandWords_eq alg raw hlen _ (by rfl), keyToRoundKeys, nb,
    schedule_bytes _ _ (by rw [expandKey_length]), List.take_of_length_le (by rw [expandKey_length])]

/-- VG's AES and Vale's AES use the same key schedule and rounds, with opposite block byte order. -/
theorem aes_eq (alg : Algorithm) (raw : List (BitVec 8)) (hlen : raw.length = 4 * nk alg) (x : Quad32) :
    reverseBytesQuad32 (VG.Spec.Gcm.aes raw x) = aesEncrypt alg (seqNat8ToSeqNat32LE raw) (reverseBytesQuad32 x) := by
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by rw [hlen]; cases alg <;> rfl
  rw [VG.Spec.Gcm.aes, hr, expandKey_eq alg raw hlen, aesWith_eq _ _ _ (by simp [keyToRoundKeys_eq]), aesEncrypt]

end rind.vale.vg
